import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s40144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 7969930263337716285448) (lf 57349)) (node (lf 1026915284114751620) (lf 1117012563684425818) (lf 8560226107782356140102) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 7896071249239915102252) (lf 44535388921925) (lf 44535388921925)) (node (lf 13134550210374361710628) (lf 9150666036628746534988) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 79174032212100) (lf 3375473) (lf 7305658332095684329492) (lf 79174032212100)) (node (lf 4228259887) (lf 16107044918) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 1144016568389681204) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 1103472077786349576) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 15435874315) (lf 7674593220167616217120) (lf 1204243)) (node (lf 434221) (lf 139653412798566) (lf 434221) (lf 434221)) (node (lf 9076798002144061571270) (lf 1035933474257109046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 1103473179177041956) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 105557411676171) (lf 8191264187117543702566) (lf 2214846487)) (node (lf 117111747289283) (lf 1080976068271767592) (lf 117111747289283) (lf 117111747289283)) (node (lf 105785658228184424664121374) (lf 8412697184591615311930) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 1103500669249847366) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204357) (lf 3178833) (lf 7305577262904345001996) (lf 1204357)) (node (lf 1035923583015338118) (lf 442408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 7896161321232462676012) (lf 130306155323589) (lf 130306155323589)) (node (lf 65427854647335) (lf 8855473099850629562452) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11611021453) (lf 3506553) (lf 6272631657866327261206) (lf 11611021453)) (node (lf 62126769446953) (lf 119859653066816) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 1035940071326974004) (lf 14430134419) (lf 14430134419)) (node (lf 17114734799) (lf 134699570036748) (lf 17114734799) (lf 17114734799))) (node (node (lf 46732801122323) (lf 112155286634507) (lf 7674593222366639472676) (lf 46732801122323)) (node (lf 140200686117051) (lf 1116987273641295912) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564384981) (lf 1026938369496236086) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 1103489671985922086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095703) (lf 918836583665713163) (lf 7969903260431649685546) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 1008926169741606952) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140202699579599) (lf 9372026955618059157562) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 7453115184498247565320) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 8560027917512914272268) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8855419034664868462636) (lf 6375989319) (lf 6375989319)) (node (lf 62129454243941) (lf 9150611998930776129622) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 11543830572) (lf 972878684648833046) (lf 1187975)) (node (lf 1387137825643986964) (lf 117661971955796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 1008926169741606964) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177937) (lf 1103469879702585366) (lf 16175177937) (lf 16175177937))) (node (node (lf 117658348609670) (lf 918828887084204043) (lf 8560172045895129923620) (lf 117658348609670)) (node (lf 12953567416) (lf 105557411676200) (lf 12953567416) (lf 12953567416)) (node (lf 122610379350219) (lf 1144046255204073526) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783967) (lf 16443179056) (lf 17114783967) (lf 17114783967))) (node (node (lf 1008911880453079184) (lf 981890277923356679) (lf 999913472794427440) (lf 1008911880453079184)) (node (lf 14564253833) (lf 864785690750517292) (lf 14564253833) (lf 14564253833)) (node (lf 1585320401054597152) (lf 8412679173491640680512) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 828752500516749320) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 909828289194442764) (lf 13221666949)) (node (lf 24741897609229) (lf 14630469684) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 105557411676212) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905372803303) (lf 9371972933313251541088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 13691347020) (lf 8191327228716233981974) (lf 2214731789)) (node (lf 3959775259) (lf 125358956118106) (lf 3959775259) (lf 3959775259)) (node (lf 122610110882003) (lf 1117024657037197364) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 1103489671180615706) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 102258474123275) (lf 855785095410728998) (lf 10805797013)) (node (lf 14161633475) (lf 1116994970222805032) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 8486421110491804434490) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 134705745166440) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1026937269984591883) (lf 1044953873154637912) (lf 8338730055520019054755)) (node (lf 1044953874766020744) (lf 1026915279751790636) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 6913024067) (lf 9372026958916594040896) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 999873890375565320) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 8560262102494514708488) (lf 548869)) (node (lf 56628540153895) (lf 1080987063388209163) (lf 8191327257303536304202) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 8486367059599694495788) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307766132901) (lf 9371909876321398472788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 352267) (lf 3482023) (lf 972858889278455828) (lf 352267)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 981890277923356724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177957) (lf 1103486371437723656) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 16107266160) (lf 972878685319921696) (lf 5570224147)) (node (lf 69823350956091) (lf 94561490010152) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798002144061472918) (lf 981896874993221686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 1103486373316771876) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 117653515976715) (lf 8191327237512327004198) (lf 4228112411)) (node (lf 13758931077) (lf 1008922871206674472) (lf 13758931077) (lf 13758931077)) (node (lf 123710025195727) (lf 8412724206189379584058) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 1103500669518282826) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3293521) (lf 8191020978444014092300) (lf 1204359)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 8486457131592242069548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257891) (lf 9372026969911710318676) (lf 15638257891) (lf 15638257891))) (node (node (lf 13758472325) (lf 3416479) (lf 7969732112650693017622) (lf 13758472325)) (node (lf 91882494649641645491159056) (lf 131954281152576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1744981) (lf 963886874261880884) (lf 1744981) (lf 1744981)) (node (lf 1892527) (lf 1103500665357533196) (lf 1892527) (lf 1892527))) (node (node (lf 14295408787) (lf 117656804573224) (lf 7010528450110397169700) (lf 14295408787)) (node (lf 140200551866527) (lf 105557411659816) (lf 140200551866527) (lf 140200551866527)) (node (lf 16711885015) (lf 1026940568519524406) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933496) (lf 1103500667102363686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297071879269629968) (lf 1008908577555300363) (lf 108863999754288) (lf 1297071879269629968)) (node (lf 14430101703) (lf 1144037459110920232) (lf 14430101703) (lf 14430101703)) (node (lf 9371954918371161194654) (lf 8043699256020504772672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3178785) (lf 828743704423596040) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 8191102043237306908684) (lf 2483134469)) (node (lf 11745468587) (lf 119858310889516) (lf 11745468587) (lf 11745468587)) (node (lf 1712335) (lf 8486511174787770613804) (lf 1712335) (lf 1712335)) (node (lf 62129454243881) (lf 9372062999808240975958) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1302667) (lf 425995) (lf 7969849206241004863510) (lf 1302667)) (node (lf 11437512784544503578662) (lf 126458065109076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 1026943867054456884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974931) (lf 134702523662358) (lf 974931) (lf 974931))) (node (node (lf 10404224882845061103626) (lf 981879282806915083) (lf 7969903257133114802212) (lf 10404224882845061103626)) (node (lf 1597507) (lf 125351036895272) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 7896071256936496496698) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243140798) (lf 134703730999344) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2886000675) (lf 1080969471201902603) (lf 891817192172601406) (lf 2886000675)) (node (lf 14027366537) (lf 981879282806980652) (lf 14027366537) (lf 14027366537)) (node (lf 123710025179297) (lf 8486484164185122619456) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 7969732104954111623176) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3391845) (lf 7969849200743446724620) (lf 319495)) (node (lf 11068262641749675245580) (lf 16107044916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396716473473078755344) (lf 126450682740788) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175145189) (lf 8855473108646722584676) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288473609) (lf 14362402902) (lf 738675004505620506) (lf 3288473609)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653084887) (lf 918836583665713206) (lf 135804653084887) (lf 135804653084887)) (node (lf 1108019663920054450) (lf 1103509462390210586) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14832328845) (lf 112159514787892) (lf 936849888703545382) (lf 14832328845)) (node (lf 46734412128323) (lf 981890277923356712) (lf 46734412128323) (lf 46734412128323)) (node (lf 1810637) (lf 8043735281518988918842) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 1103496270666399806) (lf 3260681) (lf 3260681))) (node (node (lf 55528357437477) (lf 1117009265149542484) (lf 7969885257028256448574) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1144008871808253996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369789635) (lf 8265096220299510841420) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 936849886690279432) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 5903624713299868942348) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1080989262411497483) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 7822338316140471222316) (lf 114912724082885) (lf 114912724082885)) (node (lf 9003074085041039229092) (lf 8486511196778003169364) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1400971) (lf 3424627) (lf 7674755343157132083220) (lf 1400971)) (node (lf 1433767) (lf 123157785346106) (lf 1433767) (lf 1433767)) (node (lf 6107619411) (lf 1080969471201902644) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 1103496267042521096) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 16644137080) (lf 7969903254934091546656) (lf 14161191059)) (node (lf 69823216672815) (lf 918828887084204072) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882133) (lf 1144026463994478646) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 1103496268921569316) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 126452897726518) (lf 972870983906361386) (lf 6375858207)) (node (lf 125908377247941) (lf 1117009263874179112) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202833862871) (lf 9371954898024021098554) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 1103509466014089296) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3424597) (lf 7969669056758351577100) (lf 1335435)) (node (lf 57727649128485) (lf 15301640232) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 8043744281021662281772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608413863) (lf 8855419057754612645974) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385041) (lf 3441023) (lf 7969741119849947774998) (lf 385041)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 1035944469373550644) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114652847) (lf 1103473178103300116) (lf 17114652847) (lf 17114652847))) (node (node (lf 10256632915856606773254) (lf 126453166161960) (lf 855774093315014692) (lf 10256632915856606773254)) (node (lf 9371810785588751483038) (lf 119852807651368) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711950553) (lf 1035951066443415606) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 134702523826218) (lf 2007277) (lf 2007277))) (node (node (lf 1297089473536073744) (lf 1080966172666970119) (lf 936853181466918960) (lf 1297089473536073744)) (node (lf 14027382981) (lf 1144039658134208552) (lf 14027382981) (lf 14027382981)) (node (lf 1843297) (lf 9371864829330008408128) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7969669054559328321544) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 8560054939110678544396) (lf 9463472261)) (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 14966972615) (lf 8855464070661142249516) (lf 14966972615) (lf 14966972615)) (node (lf 66527500738601) (lf 8486529214475047567450) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 12482723847) (lf 7674737329858134196246) (lf 1433735)) (node (lf 1573049) (lf 119861129461846) (lf 1573049) (lf 1573049)) (node (lf 52232775720983) (lf 1144037459110920244) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 1103492969447112726) (lf 679987) (lf 679987))) (node (node (lf 12550660251) (lf 1026915282369413164) (lf 8560262117887677497380) (lf 12550660251)) (node (lf 6644359235) (lf 864793387331960872) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253801626) (lf 8486367067296275890234) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 134705744511024) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 1008918473160097803) (lf 936856486981271620) (lf 11476967587)) (node (lf 15638143185) (lf 1080958476085526572) (lf 15638143185) (lf 15638143185)) (node (lf 1013431976714764448) (lf 8486511185782886891584) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391789) (lf 7305658325498614562824) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3359079) (lf 7969903243938975268876) (lf 1368199)) (node (lf 95119165653132) (lf 12885426230) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 864793387331960884) (lf 15101206735) (lf 15101206735)) (node (lf 1941731) (lf 9372026978707803340900) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 15033171975) (lf 8191120065332397817882) (lf 5436219409)) (node (lf 104466155389082) (lf 136354475212896) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804250415255) (lf 1026922976333217846) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 134702523744288) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 125351036878859) (lf 7674728331454972461094) (lf 14832279693)) (node (lf 11953940565911115702338) (lf 1080969471201902632) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 69825498701911) (lf 9150539925943575281722) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 1103490773510832196) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1026938371845161046) (lf 7969930296323065118788) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 8043618180232095678508) (lf 13893214411) (lf 13893214411)) (node (lf 15504007331) (lf 8855446073854818779212) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7674728314962298044424) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 666609713886167052) (lf 548899)) (node (lf 95668720124038) (lf 1117024658312331376) (lf 95668720124038) (lf 95668720124038)) (node (lf 121509793849541) (lf 8412634126500250615852) (lf 121509793849541) (lf 121509793849541)) (node (lf 1892455) (lf 8486529211176512684116) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 7010456384819777716246) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 963882476215304244) (lf 14295916739) (lf 14295916739)) (node (lf 1974479) (lf 1103463281961631756) (lf 1974479) (lf 1974479))) (node (node (lf 12013756563) (lf 9328558120) (lf 747687701318516772) (lf 12013756563)) (node (lf 96114251527134608588390430) (lf 1008900880973791272) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1549304248486510676) (lf 1080980466318344246) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 206716307161192) (lf 1103475378334548006) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966595743) (lf 136348502523958) (lf 7969876238833885413418) (lf 14966595743)) (node (lf 56630687883331) (lf 1026938369496236072) (lf 56630687883331) (lf 56630687883331)) (node (lf 122610245099727) (lf 9371972912422530613306) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 5460866824533992112136) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7969687071156861091852) (lf 1597603)) (node (lf 10920940888539839889416) (lf 17046683688) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465223) (lf 9150548925446248644652) (lf 5436465223) (lf 5436465223)) (node (lf 16577781927) (lf 8855446079352376918102) (lf 16577781927) (lf 16577781927))) (node (node (lf 647199) (lf 327687) (lf 7674611229068567592982) (lf 647199)) (node (lf 102266595197074) (lf 126457528238156) (lf 102266595197074) (lf 102266595197074)) (node (lf 119311307530437) (lf 981902372551442484) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317723664464) (lf 1103489670777962516) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 84023517546408279781031942) (lf 837764092583575563) (lf 891813892295540772) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 131948911951912) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275530) (lf 1117018059967332406) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 1103496269324222506) (lf 2089087) (lf 2089087))) (node (node (lf 12953329809) (lf 1116994970222805003) (lf 1044943972181000240) (lf 12953329809)) (node (lf 14564335815) (lf 1117024657037197352) (lf 14564335815) (lf 14564335815)) (node (lf 53332287299617) (lf 8486457142587358347328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 720650710391455752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 999876089398820876) (lf 10000375941)) (node (lf 26941055131685) (lf 12885426228) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 9371981911925203976236) (lf 53331750412365) (lf 53331750412365)) (node (lf 13282196226605860044840) (lf 9372063002007264231514) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1695919) (lf 12885426183) (lf 7969903249436533407766) (lf 1695919)) (node (lf 16644571321) (lf 131955757547606) (lf 16644571321) (lf 16644571321)) (node (lf 47834326425623) (lf 1144039658134208564) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 1103509462121775126) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 1116987274648551468) (lf 936839987327270950) (lf 14698373275)) (node (lf 15235326147) (lf 1008908577555300392) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 7822338323837052616762) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 134703731900490) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 963886877818667092) (lf 972891881070067792) (lf 12013854883)) (node (lf 1044953874766020804) (lf 864785690750533676) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1859683) (lf 9371972915721065496640) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 8560036922513145774088) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188959098322862084) (lf 3228009) (lf 8191029990041315360788) (lf 1188959098322862084)) (node (lf 129753983254668) (lf 14630469686) (lf 129753983254668) (lf 129753983254668)) (node (lf 14027432081) (lf 1008908577555300404) (lf 14027432081) (lf 14027432081)) (node (lf 1859787) (lf 1103463281693196296) (lf 1859787) (lf 1859787))) (node (node (lf 10805715081) (lf 15301927012) (lf 7674737332057157451802) (lf 10805715081)) (node (lf 483381) (lf 136354743648356) (lf 483381) (lf 483381)) (node (lf 135804653068487) (lf 918839882200645686) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 1103492970118201376) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956615032972) (lf 136347495333899) (lf 7969885243834116915238) (lf 120956615032972)) (node (lf 11953940565911115702276) (lf 963882476215304232) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 69825364451415) (lf 8486466146488078221370) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 1103503967650562116) (lf 3326221) (lf 3326221))) (node (node (lf 94569074278532) (lf 1008926169741606923) (lf 7969903275824812474438) (lf 94569074278532)) (node (lf 14698537163) (lf 9150422824656682041388) (lf 14698537163) (lf 14698537163)) (node (lf 55531981545509) (lf 9150611993433217990732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 8191291192222633558024) (lf 90117)) (node (lf 125355869642884) (lf 1144034161180262490) (lf 8191327255104513048646) (lf 125355869642884)) (node (lf 44535388921869) (lf 8043645201829859950636) (lf 44535388921869) (lf 44535388921869)) (node (lf 1603336999258325028) (lf 8412679184486756958292) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1138699) (lf 3408241) (lf 7674593213570546450452) (lf 1138699)) (node (lf 3154468903) (lf 16643981366) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 918839882200645684) (lf 15101206673) (lf 15101206673)) (node (lf 1941733) (lf 1103473177297993736) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 16107044871) (lf 8560036935707285307424) (lf 1543675923)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 8191327264458147414166) (lf 1116998268757737526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1103475378200330276) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 112155286749195) (lf 7969930279830390702118) (lf 4228128799)) (node (lf 125908377182403) (lf 1117004865827602472) (lf 125908377182403) (lf 125908377182403)) (node (lf 105785658228184424395685918) (lf 8486484160886587736122) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 1103503967784779846) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3211601) (lf 7453151215494289850380) (lf 1335429)) (node (lf 26940786663461) (lf 12482723880) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 8043735273822407524396) (lf 114912724033677) (lf 114912724033677)) (node (lf 13208400238713586335814) (lf 9150621005030519259220) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 13758505101) (lf 3539321) (lf 738672805482364950) (lf 13758505101)) (node (lf 91880723694654925561987088) (lf 123158187999296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1080976068271767604) (lf 14698569923) (lf 14698569923)) (node (lf 17114734767) (lf 1103490769752735756) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801122309) (lf 116557292929064) (lf 7969741127546529169444) (lf 46732801122309)) (node (lf 140200686117039) (lf 1144008871808172072) (lf 140200686117039) (lf 140200686117039)) (node (lf 136903762043093) (lf 1080981565829988406) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775325369) (lf 1103490771497566246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966579351) (lf 954865384644313146) (lf 7969930282029413957674) (lf 14966579351)) (node (lf 13893165251) (lf 1026943867054456872) (lf 13893165251) (lf 13893165251)) (node (lf 140202699579551) (lf 9372062984415078187066) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 7674476113383164837896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 747674507178983436) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 112161729380396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 9150566939844758159404) (lf 14027448523) (lf 14027448523)) (node (lf 66527500755045) (lf 9371972927815693402198) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 11543085067) (lf 999900282413105174) (lf 1302673)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1026940568519524404) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175145169) (lf 1103472078725873686) (lf 16175145169) (lf 16175145169))) (node (node (lf 963857191810515078) (lf 918828891312324652) (lf 7453376408669798318116) (lf 963857191810515078)) (node (lf 106115624272032) (lf 116553870131240) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610379350171) (lf 1144050653250650166) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783935) (lf 134702925594672) (lf 17114783935) (lf 17114783935))) (node (node (lf 1335331) (lf 981890277923356683) (lf 1044949469739221040) (lf 1335331)) (node (lf 15637995657) (lf 918828887084269612) (lf 15637995657) (lf 15637995657)) (node (lf 123710025212121) (lf 8855401031261475225664) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 7010501413119470108680) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 936849886958714892) (lf 13221798021)) (node (lf 3288703013) (lf 15033172020) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502292496) (lf 116553870131252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175145191) (lf 9371981940512506298464) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473613) (lf 14228185172) (lf 8560289131788860375062) (lf 3288473613)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 1144046255204073524) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 1103492969715548186) (lf 1859795) (lf 1859795))) (node (node (lf 10805797005) (lf 102263909990452) (lf 882806693175001126) (lf 10805797005)) (node (lf 15235375299) (lf 1144016568389681192) (lf 15235375299) (lf 15235375299)) (node (lf 1843421) (lf 8855355991966666555450) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 1103489673596534846) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1026937272601968724) (lf 1044957171689521246) (lf 1351717)) (node (lf 1044953874766004360) (lf 1035922479140749356) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 6913024035) (lf 9372062987713613070400) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 1044909887320358920) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 8560289124092278980616) (lf 155655)) (node (lf 56628540137507) (lf 1117015860944044043) (lf 8560262142076933308496) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 8855301941074556616748) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 128108474179749) (lf 8855419056655101018196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 3506545) (lf 7453376399873705295892) (lf 614411)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1008911876090232884) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 1103489669972656136) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 16643981319) (lf 1044936279357980704) (lf 10134659219)) (node (lf 69823350956087) (lf 94561624227880) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798001593970114710) (lf 1008918473160097846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 1103489671851704356) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 119855827861558) (lf 8560262118987189125158) (lf 6375596059)) (node (lf 15369674949) (lf 1026937269984591912) (lf 15369674949) (lf 15369674949)) (node (lf 140202833862875) (lf 8486511182484352008250) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 1103509465611436106) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3342673) (lf 8559955859918876213260) (lf 1335431)) (node (lf 57727649128487) (lf 14362001448) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 8855392013067104190508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 8265123247394833252438) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734477) (lf 3359103) (lf 747680004737122326) (lf 13758734477)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 981901273039798324) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089167) (lf 1103509461450686476) (lf 2089167) (lf 2089167))) (node (node (lf 14295408773) (lf 123151745089547) (lf 7969759141945038684196) (lf 14295408773)) (node (lf 864796144299262110) (lf 112155286732840) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101272277) (lf 1035947767908483126) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521802424) (lf 1103503965637296166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455674384) (lf 1026922978682372154) (lf 114361557975088) (lf 1297089471455674384)) (node (lf 15503843527) (lf 1035953265466703912) (lf 15503843527) (lf 15503843527)) (node (lf 9371954918371161129118) (lf 8265060184905422045248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 6051207670890045292552) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 8560036924712169029644) (lf 4630618117)) (node (lf 11611234467) (lf 123156845821996) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 9150593961442522431532) (lf 13893198023) (lf 13893198023)) (node (lf 66527500754985) (lf 8412724223781565628506) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433739) (lf 1138740) (lf 8191210135125922136086) (lf 1433739)) (node (lf 11437512784544503578646) (lf 131955623329876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834291348) (lf 1035951066443415604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974899) (lf 1103486372377247766) (lf 974899) (lf 974899))) (node (node (lf 10404368998033136959498) (lf 1008900880973791243) (lf 7969930278730879074340) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 131948911968296) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 8043645209526441345082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 134704133701680) (lf 3162371) (lf 3162371))) (node (node (lf 3422871587) (lf 1116998268757737483) (lf 936853188446388286) (lf 3422871587)) (node (lf 15638143173) (lf 1008900880973856812) (lf 15638143173) (lf 15638143173)) (node (lf 123710025113761) (lf 8855419045659984740416) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 8560027915313891016712) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3424613) (lf 7969876222341210996748) (lf 581639)) (node (lf 95119232770189) (lf 16643981364) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 131948911968308) (lf 14027448525) (lf 14027448525)) (node (lf 16712016101) (lf 9150621013826612281444) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957257) (lf 14362001419) (lf 828753601236353050) (lf 5435957257)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881943) (lf 954865381221548086) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 1103472079396962336) (lf 2040053) (lf 2040053))) (node (node (lf 10805747853) (lf 116557292929076) (lf 972878685722574886) (lf 10805747853)) (node (lf 55531042021443) (lf 1008911876090232872) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 8265096210403906191418) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1103500668712976446) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 981902375571374166) (lf 8191246185913173721150) (lf 55528894308389)) (node (lf 12175202411205714526218) (lf 7084387488397454164012) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15369789603) (lf 9150539935839179931724) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 972878683709308936) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 6051198665889813790732) (lf 548875)) (node (lf 88859811120682653817520134) (lf 1117018061242564708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301387) (lf 7896125292435443646508) (lf 121510062301387) (lf 121510062301387)) (node (lf 9003056068993060733092) (lf 8855446078252865290324) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1663115) (lf 3506547) (lf 7969903248337021779988) (lf 1663115)) (node (lf 1564847) (lf 125356808634426) (lf 1564847) (lf 1564847)) (node (lf 5839151123) (lf 1116998268757737524) (lf 5839151123) (lf 5839151123)) (node (lf 15906480301) (lf 1103500665089097736) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 17046757502) (lf 8191264183819008819232) (lf 10403111059)) (node (lf 69823216672799) (lf 954857684640038952) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526963769431) (lf 963886874261880886) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144050661371723990) (lf 1103500666968145956) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805829787) (lf 126453166161974) (lf 1044928579018031146) (lf 10805829787)) (node (lf 125908377182341) (lf 1144030862041055272) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025162911) (lf 8486529196882861523002) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 1103503968992739416) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3473749) (lf 6051225687487578062860) (lf 1597579)) (node (lf 57727112224777) (lf 15435874344) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 8265105209906579554348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15504007367) (lf 9150566962934502342742) (lf 15504007367) (lf 15504007367))) (node (node (lf 647185) (lf 3473791) (lf 8191102048734865047574) (lf 647185)) (node (lf 3691405347) (lf 119860458373196) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 1080980466318344244) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1144046262184165550) (lf 134700106907668) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10256777031044682629126) (lf 136348770959400) (lf 891802890870849572) (lf 10256777031044682629126)) (node (lf 1144019871287591070) (lf 123151745187880) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1117015867454570708) (lf 1080987063388209206) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007261) (lf 1103489672254357546) (lf 2007261) (lf 2007261))) (node (node (lf 12953329823) (lf 1080966174210916410) (lf 999906875724562480) (lf 12953329823)) (node (lf 14564253893) (lf 1080990361923141672) (lf 14564253893) (lf 14564253893)) (node (lf 53332690018385) (lf 7896161332227578953792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 8191029983444245594120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 101164465389580) (lf 10000343173)) (node (lf 12550758563) (lf 136350985551916) (lf 12550758563) (lf 12550758563)) (node (lf 1695943) (lf 9150611975841031946284) (lf 1695943) (lf 1695943)) (node (lf 66528037642281) (lf 8855464095949909688410) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695879) (lf 12483354682) (lf 7969885235038023893014) (lf 1695879)) (node (lf 16644571321) (lf 123159664394326) (lf 16644571321) (lf 16644571321)) (node (lf 65426915254343) (lf 1035953265466703924) (lf 65426915254343) (lf 65426915254343)) (node (lf 1666396739890462770) (lf 1103496267982045206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698143899) (lf 1035922481355735084) (lf 828755801064947750) (lf 14698143899)) (node (lf 13356277955) (lf 918836583665713192) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 8855301948771138011194) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 134702926594110) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 1026932871938015243) (lf 909835988728627270) (lf 12013838499)) (node (lf 14564335753) (lf 1116987273641361452) (lf 14564335753) (lf 14564335753)) (node (lf 1013431976714698912) (lf 8855446067257749012544) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 7674593206973476683784) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3408231) (lf 8191327223218675843084) (lf 1630343)) (node (lf 129753983303844) (lf 13690830902) (lf 129753983303844) (lf 129753983303844)) (node (lf 16174948559) (lf 918836583665713204) (lf 16174948559) (lf 16174948559)) (node (lf 1941707) (lf 9150666050922397696102) (lf 1941707) (lf 1941707))) (node (node (lf 9731940489) (lf 15033491552) (lf 7674701303260138422298) (lf 9731940489)) (node (lf 102816283967642) (lf 139653010145376) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976631495) (lf 1035930175722176566) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 1103486373048336416) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971266199692) (lf 125353654517812) (lf 8191237165519779430438) (lf 87971266199692)) (node (lf 11953868503918561476612) (lf 1116998268757737512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690001951) (lf 9371900854828492554298) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 1103492972534120516) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 8191327254005001420868) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 8264979109117012951084) (lf 13758980291) (lf 13758980291)) (node (lf 1859779) (lf 9150593979034708475980) (lf 1859779) (lf 1859779)) (node (lf 3211583) (lf 8191237149027105013768) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 828743704692031500) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1144046255204073483) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 8486421102795223040044) (lf 112713566560397) (lf 112713566560397)) (node (lf 57731273482311) (lf 8855464092651374805076) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8191048005539336503318) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 981896874993221684) (lf 14295916691) (lf 14295916691)) (node (lf 1974447) (lf 1103472078054785036) (lf 1974447) (lf 1974447))) (node (node (lf 14161240211) (lf 3624206347) (lf 828753601907441700) (lf 14161240211)) (node (lf 96114251522628260181950494) (lf 1026915279751708712) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1549304248956297302) (lf 1117009263874179126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 206716307161176) (lf 134701314867238) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671579287) (lf 139647037456438) (lf 7453376411968333201450) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 1080981565829988392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140202699612375) (lf 8855473085556978401338) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 6124949611188743929864) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7969714092754625363980) (lf 7158066364012550996100)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 9371909854331165917228) (lf 6376005711) (lf 6376005711)) (node (lf 15503777959) (lf 9150593984532266614870) (lf 15503777959) (lf 15503777959))) (node (node (lf 647215) (lf 1105960) (lf 7969759134248457289750) (lf 647215)) (node (lf 3557187605) (lf 131955086458956) (lf 3557187605) (lf 3557187605)) (node (lf 119311307530389) (lf 1008923970718318644) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723664432) (lf 1103490770289606676) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 86871553228934) (lf 837764098019508268) (lf 972878685588357156) (lf 86871553228934)) (node (lf 4362477601) (lf 136347495333928) (lf 4362477601) (lf 4362477601)) (node (lf 1558297154224275482) (lf 1144039658134208566) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210015244697694) (lf 1103500667370799146) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 15100813457) (lf 918839882200645639) (lf 972888576092618800) (lf 15100813457)) (node (lf 15638077639) (lf 1144046255204073512) (lf 15638077639) (lf 15638077639)) (node (lf 1585320401457315920) (lf 8855392024062220468288) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 8560009900915381501960) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 1044912086343614476) (lf 11074117765)) (node (lf 3288703019) (lf 13690830900) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192783) (lf 9150666019036560490540) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282196226605860028456) (lf 8486529217773582450784) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7600842271574581133446) (lf 12886007872) (lf 8191264178321450680342) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 136353804124246) (lf 16644571321) (lf 16644571321)) (node (lf 52232641372183) (lf 1080990361923141684) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 1103472078994309146) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1116987273641295883) (lf 972868784883105830) (lf 120409073901723)) (node (lf 13624729795) (lf 1026922976333217832) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 8043699252721969889338) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 134704134553680) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 1008922873824018516) (lf 999913478834339920) (lf 15235080355)) (node (lf 972891882010476680) (lf 918828887084285996) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6913040483) (lf 8855473088855513284672) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 101164196954120) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 8560027921910960783380) (lf 9740061023700435124228)) (node (lf 1433647) (lf 15033172022) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1026922976333217844) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 1103464381204840456) (lf 1859755) (lf 1859755))) (node (node (lf 14026940553) (lf 15301640203) (lf 7969903251635556663322) (lf 14026940553)) (node (lf 483373) (lf 139653278580836) (lf 483373) (lf 483373)) (node (lf 122609976533143) (lf 963875879145439286) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 1103500666699710496) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017686156) (lf 139646432870411) (lf 8191246172719034187814) (lf 120957017686156)) (node (lf 13758931139) (lf 981896874993221672) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451359) (lf 8855401027962940342330) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 1103509465208782916) (lf 3162383) (lf 3162383))) (node (node (lf 125355869642914) (lf 1026940568519524363) (lf 8191264204709729747014) (lf 125355869642914)) (node (lf 14698504387) (lf 9371783753541599313964) (lf 14698504387) (lf 14698504387)) (node (lf 57731139018789) (lf 9371972922318135263308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 8560181037701221892104) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8560226073697495678984) (lf 155653)) (node (lf 1368103) (lf 1026943867054456843) (lf 7969930299621600002122) (lf 1368103)) (node (lf 42336231399437) (lf 8265006130714777223212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1603338648727093284) (lf 8855401042256591503444) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 106507) (lf 3441009) (lf 7969759133148945661972) (lf 106507)) (node (lf 4228243499) (lf 17046683702) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 954868679756480564) (lf 16174948497) (lf 16174948497)) (node (lf 1941709) (lf 134699301601288) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 16107233392) (lf 972865486348222496) (lf 1812111379)) (node (lf 35738356244535) (lf 139654083887216) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061571222) (lf 954875276826345526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 134701180649508) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 116557292929078) (lf 8191291208715307974694) (lf 6375612447)) (node (lf 14295867589) (lf 1144026463994478632) (lf 14295867589) (lf 14295867589)) (node (lf 105785658223678075989245982) (lf 8855419042361449857082) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326223) (lf 1103509465343000646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3244369) (lf 7674512144379207122956) (lf 1597573)) (node (lf 22542605918217) (lf 12885426216) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 8265096202707324796972) (lf 130306155323533) (lf 130306155323533)) (node (lf 13208400238713586335782) (lf 9371981933915436531796) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 112711552868493) (lf 3187075) (lf 7305649325995941199894) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 125357211287616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 1117004865827602484) (lf 14698569875) (lf 14698569875)) (node (lf 2089191) (lf 1103492968776024076) (lf 2089191) (lf 2089191))) (node (node (lf 1243022085866012676) (lf 116553870016523) (lf 8560036937906308562980) (lf 1243022085866012676)) (node (lf 140200686117023) (lf 3624304680) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272279) (lf 1117010363385823286) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 1103492970520854566) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966841503) (lf 954865381221548043) (lf 8560262121186212380714) (lf 14966841503)) (node (lf 14430036163) (lf 1080987063388209192) (lf 14430036163) (lf 14430036163)) (node (lf 9371954918371161194702) (lf 7822338327135587500096) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293467) (lf 8190984947447971807240) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 828753600296828940) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 116559775957036) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 9371927868729675431980) (lf 14027448519) (lf 14027448519)) (node (lf 57731273498665) (lf 9371981935014948159574) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433745) (lf 425991) (lf 1044936278686892054) (lf 1433745)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 1080983764853276724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990739664) (lf 1103473178237517846) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1269787) (lf 954857684640038919) (lf 7969885242734605287460) (lf 1269787)) (node (lf 12953567392) (lf 117653515976744) (lf 12953567392) (lf 12953567392)) (node (lf 121510733373595) (lf 7527136375461634375738) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 134703328297008) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 1008911876090232843) (lf 1044953867785797680) (lf 2617548835)) (node (lf 14564335813) (lf 954857684640104492) (lf 14564335813) (lf 14564335813)) (node (lf 123710025212113) (lf 8265123235300205346880) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 7305649318299359805448) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3514795) (lf 972878683977744396) (lf 73735)) (node (lf 26941055082509) (lf 15301640244) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 123151745204276) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712016103) (lf 9150666047623862812768) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 14227767307) (lf 6272613645666841002010) (lf 5435957261)) (node (lf 11584834533905444192282) (lf 131956025983066) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311441748119) (lf 1144050653250650164) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 1103496268250480666) (lf 1859763) (lf 1859763))) (node (node (lf 14832378011) (lf 105557411659787) (lf 891813892429758502) (lf 14832378011)) (node (lf 8338874188302428700867) (lf 918839882200645672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 9371864826031473524794) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1103490773108179006) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 1080980468130512980) (lf 7453376422963449479230) (lf 55528894275619)) (node (lf 1663051) (lf 1080958476085542956) (lf 1663051) (lf 1663051)) (node (lf 15504023779) (lf 7896161338824648720460) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 855785093397463048) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 5534689831825006821388) (lf 548871)) (node (lf 56628540203047) (lf 1117015862219309152) (lf 8560289163674697580624) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 9150449846254446313516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130307497435301) (lf 9150566961834990714964) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 3359091) (lf 7674737328758622568468) (lf 1155211)) (node (lf 1433771) (lf 117660227125306) (lf 1433771) (lf 1433771)) (node (lf 5839167571) (lf 1026926274868150324) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 1103490769484300296) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 16644104312) (lf 7453376406470775062560) (lf 10403094675)) (node (lf 34638576148527) (lf 837764092583575592) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777753) (lf 1026932871938015286) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1103490771363348516) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 125351036895243) (lf 8560289140584953397286) (lf 4228112407)) (node (lf 14295801989) (lf 1035944469373550632) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195679) (lf 8855446063959214129210) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 1103500669920936016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3375445) (lf 7305586270103599759372) (lf 1597575)) (node (lf 57727112241161) (lf 14630469672) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 9150539918246993887276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257863) (lf 8412697199984778100822) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 828753600967917590) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 139650862661696) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1008922871206674484) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089135) (lf 1103464382010146836) (lf 2089135) (lf 2089135))) (node (node (lf 116558232961156) (lf 125351036780555) (lf 8560054952304818077732) (lf 116558232961156)) (node (lf 1144019871287689390) (lf 116553870114856) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 136904298930389) (lf 1080983764853276726) (lf 136904298930389) (lf 136904298930389)) (node (lf 9187586568371679461560) (lf 1103509463195516966) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756967207516225552) (lf 1026922976333217803) (lf 118759604551728) (lf 10625756967207516225552)) (node (lf 15503909063) (lf 1080989262411497512) (lf 15503909063) (lf 15503909063)) (node (lf 9371954918370892693662) (lf 8412634137495366893632) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244321) (lf 6124994647185017716744) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 828755799320117260) (lf 4630683653)) (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 9371954890327439704108) (lf 14966972619) (lf 14966972619)) (node (lf 66528037642341) (lf 8486511200076538052698) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695883) (lf 1105974) (lf 7674728322658879438870) (lf 1695883)) (node (lf 11437512780695877238806) (lf 136353669906516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 1080987063388209204) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1103489670912180246) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148682) (lf 1026915282100977708) (lf 8560226089090658467876) (lf 10404369013426501148682)) (node (lf 5033730115) (lf 136347495350312) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 8265006138411358617658) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 134704670638128) (lf 3187075) (lf 3187075))) (node (node (lf 6644097059) (lf 1144019866924613643) (lf 972881985465417790) (lf 6644097059)) (node (lf 14564237449) (lf 1026915279751774252) (lf 14564237449) (lf 14564237449)) (node (lf 123709622460577) (lf 9150566950839874437184) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 747672308155727880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3457381) (lf 7453376395475658784780) (lf 1122439)) (node (lf 130303739125901) (lf 17046683700) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 136347495350324) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712081641) (lf 9371981942711529554020) (lf 16712081641) (lf 16712081641))) (node (node (lf 3288604689) (lf 14630838362) (lf 7674611231267590848538) (lf 3288604689)) (node (lf 104466155454634) (lf 126458870415456) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804250415303) (lf 981886979388424246) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 1103473178908606496) (lf 2007269) (lf 2007269))) (node (node (lf 14832378005) (lf 116553870114827) (lf 999900283486847014) (lf 14832378005)) (node (lf 55531042086981) (lf 1026926274868150312) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 8486457139288823463994) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1103503967247908926) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 1008923973335646294) (lf 8191327250706466537534) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 7527109346167288709164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892579) (lf 8265105227498765598796) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 1044936277747367944) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 6124985642184786214924) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1144039658134208523) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323595) (lf 8043699245025388494892) (lf 130306155323595) (lf 130306155323595)) (node (lf 9003074083391570215076) (lf 9150593983432754987092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3252619) (lf 7969930269934786052116) (lf 1155085)) (node (lf 26941189365801) (lf 126456320278586) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 1144019866924613684) (lf 14430150867) (lf 14430150867)) (node (lf 1974503) (lf 1103503963624030216) (lf 1974503) (lf 1974503))) (node (node (lf 12013723795) (lf 94567328481320) (lf 7969930276531855818784) (lf 12013723795)) (node (lf 96111964126363120197550110) (lf 963864884028997672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 1008922871206674486) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1103503965503078436) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 131950455947318) (lf 891813892698193962) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 981902372551442472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202833862863) (lf 8855464078357723643962) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 1103509466550960216) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3490133) (lf 6272586616372495335436) (lf 1335443)) (node (lf 57727649128457) (lf 16107044904) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 8412679162496524402732) (lf 1695823) (lf 1695823)) (node (lf 15504007335) (lf 8412724221582542372950) (lf 15504007335) (lf 15504007335))) (node (node (lf 385035) (lf 3506559) (lf 8560036930209727168534) (lf 385035)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1117009263874179124) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1974385) (lf 134702523645972) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 94561490010123) (lf 972867685371478052) (lf 10256777044238822162438)) (node (lf 1144019321196232862) (lf 125351036878888) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794139) (lf 1144037459110920246) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 1103490771766001706) (lf 1941725) (lf 1941725))) (node (node (lf 15100813471) (lf 1080966172666970123) (lf 909835981346619440) (lf 15100813471)) (node (lf 15637995717) (lf 1117019159478976552) (lf 15637995717) (lf 15637995717)) (node (lf 53332690018337) (lf 8043735284817523802176) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 8559964864919107715080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 936825693676109836) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 442420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 9371972904725949218860) (lf 1827023) (lf 1827023)) (node (lf 13282160193960349040680) (lf 9371972930014716657754) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1433759) (lf 12482723851) (lf 8191246163922941165590) (lf 1433759)) (node (lf 16644571321) (lf 125358687682646) (lf 16644571321) (lf 16644571321)) (node (lf 48934106488855) (lf 1080989262411497524) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1103500666028621846) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 1080958476085461003) (lf 101166210220070) (lf 12550627475)) (node (lf 13624713411) (lf 963872580610506792) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 9150449853951027707962) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 134703329247300) (lf 3260675) (lf 3260675))) (node (node (lf 15235063971) (lf 1144026463994478603) (lf 936857586492899398) (lf 15235063971)) (node (lf 15638077577) (lf 1144008871808237612) (lf 15638077577) (lf 15638077577)) (node (lf 1013431976446263456) (lf 9371954901322555981888) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3424615) (lf 8560262104693537964044) (lf 1122313)) (node (lf 129753983303820) (lf 14227767350) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206733) (lf 954865381221548084) (lf 15101206733) (lf 15101206733)) (node (lf 1941675) (lf 9372063008604333998182) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 15033171979) (lf 8191210137324945391642) (lf 10805715085)) (node (lf 855786745484361882) (lf 126459138850916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609976631447) (lf 1080966172666970166) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 1103489671583268896) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735316) (lf 131948911951883) (lf 7453376409769309945894) (lf 120957017735316)) (node (lf 11953940561512599404548) (lf 1144019866924613672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825498701903) (lf 8265105217603160948794) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 1103496271069052996) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565667) (lf 1117010364661170262) (lf 8560262135479863541828) (lf 125905692565667)) (node (lf 14698520779) (lf 8412553061706957799468) (lf 14698520779) (lf 14698520779)) (node (lf 1859747) (lf 8486529206778466173004) (lf 1859747) (lf 1859747)) (node (lf 3277119) (lf 7674737322161552801800) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 7010429357724455305228) (lf 1106053)) (node (lf 126455045701766) (lf 11543085096) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793849485) (lf 9150503889449974857772) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273252903) (lf 9150611997831264501844) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483274) (lf 3449251) (lf 7305631311597431685142) (lf 9887797121270329483274)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 1008918473160097844) (lf 14698602707) (lf 14698602707)) (node (lf 17114734823) (lf 1103473177566429196) (lf 17114734823) (lf 17114734823))) (node (node (lf 7748434236364146507923) (lf 9328574504) (lf 7010510435711887654948) (lf 7748434236364146507923)) (node (lf 106115691405487) (lf 1035922479140667432) (lf 106115691405487) (lf 106115691405487)) (node (lf 1549304248956297300) (lf 1144030862041055286) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 206716307046488) (lf 134702523793446) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12819095707) (lf 139646432886795) (lf 7674737340853250474026) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1117010363385823272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 122610245099679) (lf 9371981919621785370682) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162395) (lf 630578717843881992) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3178841) (lf 828752500785184780) (lf 1089541)) (node (lf 1400875) (lf 11543167020) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8265123224305089069100) (lf 5302214727) (lf 5302214727)) (node (lf 9076843046387410583718) (lf 9371954913417183887446) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 327691) (lf 891795194289455126) (lf 81605370723245044590002182)) (node (lf 29140480991253) (lf 136353133035596) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 1026938369496236084) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792259289136) (lf 1103496267847827476) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 963857191810515078) (lf 864785690750451723) (lf 999900283352629284) (lf 963857191810515078)) (node (lf 106115691389089) (lf 139646432870440) (lf 106115691389089) (lf 106115691389089)) (node (lf 1558297154224209946) (lf 1144040757645852726) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 210015244697662) (lf 1103503965905731626) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15101075617) (lf 918839882200645643) (lf 999910174259494960) (lf 15101075617)) (node (lf 14027382921) (lf 94561624293420) (lf 14027382921) (lf 14027382921)) (node (lf 1585320401457315872) (lf 9371900858127027437632) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 6125057697579801018376) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 855785093665898508) (lf 13221601413)) (node (lf 26941055131661) (lf 14227767348) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 9372026947921477763116) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835916005) (lf 8855464099248444571744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 13691314252) (lf 7969930271034297679894) (lf 1187857)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 1117019159478976564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1103475377529241626) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 3624304651) (lf 999890383049981990) (lf 120409073868947)) (node (lf 14161600707) (lf 1035930175722176552) (lf 14161600707) (lf 14161600707)) (node (lf 1810651) (lf 8265060181606887161914) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 134704671424600) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 1008922874092453972) (lf 1044949475108126800) (lf 12013887651)) (node (lf 1044949476048404616) (lf 954857684640120876) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 6778806339) (lf 9371981922920320254016) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 891787497708060680) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972292462395396) (lf 3342697) (lf 828753600833699860) (lf 1188972292462395396)) (node (lf 3288719403) (lf 15301640246) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 1080966172666970164) (lf 123709085556881) (lf 123709085556881)) (node (lf 1663147) (lf 1103466580228128776) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 15301959780) (lf 747685502295261216) (lf 14027071633)) (node (lf 532533) (lf 131956831289446) (lf 532533) (lf 532533)) (node (lf 135804653068439) (lf 981890277923356726) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 1103503965234642976) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 102258474139659) (lf 8560181054193896308774) (lf 1302559)) (node (lf 14295802051) (lf 1008918473160097832) (lf 14295802051) (lf 14295802051)) (node (lf 105785658228184424664186958) (lf 9150548933142830039098) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211535) (lf 1103492972668338246) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 1026940571136852058) (lf 8560199086184591867974) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 7527136367765052981292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1603338648727339076) (lf 8855473095452583051340) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 7674755336560062316552) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 8191327221019652587528) (lf 286725)) (node (lf 56628003282983) (lf 1035951068926492768) (lf 8191291228506517274698) (lf 56628003282983)) (node (lf 44535388872717) (lf 8412580083304722071596) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474425509) (lf 9150548947436481200212) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 221195) (lf 3457393) (lf 101165002260500) (lf 221195)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 963875879145439284) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941677) (lf 134702523547656) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 16107044875) (lf 1044923081459892256) (lf 1812127763)) (node (lf 35738356244527) (lf 139654620758136) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076770979996205891734) (lf 963882476215304246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 134702523777060) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595991) (lf 116553870131211) (lf 8560226090190170095654) (lf 2080595991)) (node (lf 15369609413) (lf 963886874261880872) (lf 15369609413) (lf 15369609413)) (node (lf 123710025195735) (lf 9150566947541339553850) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178773) (lf 1103496271471706186) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3260753) (lf 7969660049559096819724) (lf 1138823)) (node (lf 57727112241189) (lf 13690830888) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 8412670155297269645356) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214755541699262988326) (lf 9150666041026793046100) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11610988677) (lf 3219847) (lf 7674584207470803320854) (lf 11610988677)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8043744303020015894674) (lf 1144026463994478644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1892559) (lf 1103496267310956556) (lf 1892559) (lf 1892559))) (node (node (lf 1243039678052057092) (lf 116557561364520) (lf 828755800930730020) (lf 1243039678052057092)) (node (lf 140200551866543) (lf 102258474123304) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904298930391) (lf 1144031961552699446) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 1103496269055787046) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 981886979388424203) (lf 104465953177648) (lf 1318945)) (node (lf 15503777987) (lf 1117015860944044072) (lf 15503777987) (lf 15503777987)) (node (lf 8265145767599913156766) (lf 7896125303430559924288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326235) (lf 8559919828922833928200) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 7674593209172499939340) (lf 1409392645)) (node (lf 102816082665643) (lf 117659287601196) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 8412724198492798189612) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642343) (lf 9150666042126304673878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 1105972) (lf 7305766419586253045782) (lf 1695889)) (node (lf 11437260579116744491030) (lf 125358553464916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 1117012562409111604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 134700241125398) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 954857684640038923) (lf 8191246171619522560036) (lf 50031738740763)) (node (lf 12953518240) (lf 123151745204264) (lf 12953518240) (lf 12953518240)) (node (lf 122610245066955) (lf 7822284280641524072506) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114587327) (lf 134703462531120) (lf 17114587327) (lf 17114587327))) (node (node (lf 2885984291) (lf 1026926274868150283) (lf 882809992917844030) (lf 2885984291)) (node (lf 15638077637) (lf 963864884029063212) (lf 15638077637) (lf 15638077637)) (node (lf 123710025179345) (lf 8412697187890150195264) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457321) (lf 7674584199774221926408) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3375461) (lf 1044936278015803404) (lf 188423)) (node (lf 3288702989) (lf 15435874356) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 125351036895284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905372803301) (lf 9372063005305799114848) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731785) (lf 14228217940) (lf 6272631660065350516762) (lf 2214731785)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 864793387331960886) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 1103500666297057306) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 112155286732811) (lf 909828290939273254) (lf 10403094669)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 7896161328929044070458) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 1103492972131467326) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 1117009264881107028) (lf 7674737351848366751806) (lf 29140078370853)) (node (lf 50033081294923) (lf 1116987273641377836) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876195) (lf 8043735291414593568844) (lf 1876195) (lf 1876195)) (node (lf 3506485) (lf 891813890416492552) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 5682263784414951669772) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1144037459715145824) (lf 8560289168072744091736) (lf 88858040197222780681601030)) (node (lf 1495239061920055308) (lf 9371810775139363586092) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9003074085041039229124) (lf 8412724220483030745172) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1269899) (lf 3391859) (lf 8191246162823429537812) (lf 1269899)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1035933474257109044) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 1103492968507588616) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 16643981323) (lf 7674737335355692335136) (lf 12013707411)) (node (lf 69823216705591) (lf 864785690750451752) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287348821) (lf 1117004865827602486) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 1103492970386636836) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375596055) (lf 125353654517814) (lf 101166478655530) (lf 6375596055)) (node (lf 15369543813) (lf 1080980466318344232) (lf 15369543813) (lf 15369543813)) (node (lf 123710025162959) (lf 9150593969139103825978) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326229) (lf 1103503968455868496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3391829) (lf 7674521151578461880332) (lf 1204363)) (node (lf 26940786647049) (lf 15033172008) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 9371900847131911159852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257831) (lf 8486484176279750525014) (lf 15638257831) (lf 15638257831))) (node (node (lf 253969) (lf 3408255) (lf 7674593214670058078230) (lf 253969)) (node (lf 3557187619) (lf 116561923440716) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 1026937269984591924) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114652879) (lf 1103472078591655956) (lf 17114652879) (lf 17114652879))) (node (node (lf 1237015) (lf 126452897726504) (lf 101166076002340) (lf 1237015)) (node (lf 1144019871287689374) (lf 117653515960360) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16711885013) (lf 1026943867054456886) (lf 16711885013) (lf 16711885013)) (node (lf 1121530463204868280) (lf 134701583302698) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10625756967207516225552) (lf 1035930177937129530) (lf 127555697705008) (lf 10625756967207516225552)) (node (lf 8486466157489704943750) (lf 1117018059967332392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9371950412022486253726) (lf 8486421113790339317824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277089) (lf 675614714117668872) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 7969759128750899150860) (lf 4630814725)) (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 1695947) (lf 8486529189186280128556) (lf 1695947) (lf 1695947)) (node (lf 62129454227497) (lf 9150593986731289870426) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302663) (lf 442379) (lf 7453376400973216923670) (lf 1302663)) (node (lf 11437512784544503480342) (lf 139652204838996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775721031) (lf 1117015860944044084) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 1103490770423824406) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708683) (lf 8191327236412815376420) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 139646432886824) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 8412580091001303466042) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 134705073340464) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 981896874993221643) (lf 1044939579503476798) (lf 11208532131)) (node (lf 15637979273) (lf 1035922479140732972) (lf 15637979273) (lf 15637979273)) (node (lf 1013431976714764496) (lf 8412724209487914467392) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309867) (lf 828753600028393480) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3506533) (lf 7969885229540465754124) (lf 1237127)) (node (lf 130303739076749) (lf 12482723894) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 139646432886836) (lf 132505178595533) (lf 132505178595533)) (node (lf 1117024664621465828) (lf 9150666049822886068324) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5436088337) (lf 14630469643) (lf 7969759136447480545306) (lf 5436088337)) (node (lf 104466155454618) (lf 131956428636256) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441649815) (lf 1008908577555300406) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 134700912214048) (lf 2007253) (lf 2007253))) (node (node (lf 14832377997) (lf 119852807651339) (lf 1044936279760633894) (lf 14832377997)) (node (lf 55531042021381) (lf 1035933474257109032) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825498701915) (lf 8855392020763685584954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 1103509464806129726) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275589) (lf 1008923973604081750) (lf 7453376426261984362564) (lf 55528894275589)) (node (lf 120410416455883) (lf 7822257251347178405932) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007363) (lf 9150548943038434689100) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7453367386077380771848) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 6272559594774731063308) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1117019160754192486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8265060173910305767468) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074085041038983332) (lf 9371954912317672259668) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 8191327227616722354196) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 131953878499386) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 954875276826345524) (lf 14698586323) (lf 14698586323)) (node (lf 2089201) (lf 1103509461182251016) (lf 2089201) (lf 2089201))) (node (node (lf 14161207443) (lf 3489988619) (lf 6272640672762163413028) (lf 14161207443)) (node (lf 96114251527134608856825886) (lf 981879282806915112) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1549291054346977364) (lf 1026937269984591926) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1693419988264484952) (lf 1103509463061299236) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12819112095) (lf 131948911968267) (lf 972878685991010346) (lf 12819112095)) (node (lf 1630279) (lf 1008923970718318632) (lf 1630279) (lf 1630279)) (node (lf 140202833862815) (lf 9150611983537613340730) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 1103509466953613406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7453178237092054122508) (lf 1597587)) (node (lf 10920940892388331929636) (lf 16643981352) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 8486466138791496826924) (lf 5436465227) (lf 5436465227)) (node (lf 16577781959) (lf 8486511197877514797142) (lf 16577781959) (lf 16577781959))) (node (node (lf 385055) (lf 9060024331) (lf 7305676347593705472022) (lf 385055)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 1144030862041055284) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129454063665) (lf 1103486372243030036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044239291965446) (lf 94567328546860) (lf 1044925280483147812) (lf 10256777044239291965446)) (node (lf 1581121) (lf 126450682724392) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 1080989262411497526) (lf 52232909840411) (lf 52232909840411)) (node (lf 16376496348) (lf 1103492970789290026) (lf 16376496348) (lf 16376496348))) (node (node (lf 123708011454623) (lf 1116994971229945914) (lf 972886377069330480) (lf 123708011454623)) (node (lf 13356277897) (lf 1144040757645852712) (lf 13356277897) (lf 13356277897)) (node (lf 53332689952801) (lf 8265096213702441074752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 6125039683181291503624) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 972854491231944716) (lf 13221568645)) (node (lf 1417261) (lf 12482723892) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8855473077860397006892) (lf 1712209) (lf 1712209)) (node (lf 13282196222757368004648) (lf 9371981937213971415130) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1695903) (lf 12483387450) (lf 7674755344256643710998) (lf 1695903)) (node (lf 2031801) (lf 126458199326806) (lf 2031801) (lf 2031801)) (node (lf 52232641470535) (lf 1117018059967332404) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 1103503964563554326) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 1080958477897957420) (lf 891803990382477350) (lf 14698111123)) (node (lf 14161584323) (lf 981886979388424232) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 9371810782835944980538) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 134703463465030) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 963886877550231636) (lf 999907981276201030) (lf 11476983971)) (node (lf 15638143113) (lf 837764092583657516) (lf 15638143113) (lf 15638143113)) (node (lf 1013430876934635680) (lf 8855464081656258527296) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211569) (lf 8191102041038283653128) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 7674521155976508391444) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 14362001462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948557) (lf 981886979388424244) (lf 16174948557) (lf 16174948557)) (node (lf 15906463915) (lf 1103458883646619656) (lf 15906463915) (lf 15906463915))) (node (node (lf 14026940557) (lf 15301640199) (lf 7453376403172240179226) (lf 14026940557)) (node (lf 532539) (lf 131956697071716) (lf 532539) (lf 532539)) (node (lf 118211661586583) (lf 1116994970222805046) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1103490771094913056) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017735308) (lf 136348502523956) (lf 7674737338654227218470) (lf 120957017735308)) (node (lf 11953940565910645915652) (lf 954875276826345512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69825498701855) (lf 8412679170193105797178) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 1103500669115629636) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565637) (lf 1144031962157006934) (lf 7674755370644922777670) (lf 125905692565637)) (node (lf 13893198019) (lf 8855274919476792344620) (lf 13893198019) (lf 13893198019)) (node (lf 1876069) (lf 8855464088253328293964) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7969885227341442498568) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7231790286609372577804) (lf 1138821)) (node (lf 126455515504774) (lf 426024) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886871693) (lf 9371864818334892130348) (lf 130305886871693) (lf 130305886871693)) (node (lf 56631493189671) (lf 9371972926716181774420) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112709673787525) (lf 3473785) (lf 6125057705276382412822) (lf 112709673787525)) (node (lf 62125695672361) (lf 117660629778496) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1026932871938015284) (lf 14430134467) (lf 14430134467)) (node (lf 16175128751) (lf 1103475376589717516) (lf 16175128751) (lf 16175128751))) (node (node (lf 1220629) (lf 102258474024971) (lf 7305658340891777351716) (lf 1220629)) (node (lf 106115691405471) (lf 1080958476085461032) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622509781) (lf 1008923970718318646) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456473) (lf 1103486373450989606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966579355) (lf 864793387331960843) (lf 7969885246033140170794) (lf 14966579355)) (node (lf 12027736550504384708614) (lf 1144031961552699432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140202699612319) (lf 9150666026733141884986) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 7231754255613330292744) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3227993) (lf 7969732107153134878732) (lf 872488965)) (node (lf 32438613270563) (lf 102266124582956) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 8412697176895033917484) (lf 6375989323) (lf 6375989323)) (node (lf 1908841) (lf 8855464093750886432854) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 1138728) (lf 972859988790083606) (lf 1187979)) (node (lf 3557072917) (lf 139651667968076) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237781) (lf 1117010363385823284) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177961) (lf 1103509461987557396) (lf 16175177961) (lf 16175177961))) (node (node (lf 117657878806662) (lf 918828887084204039) (lf 1044936279626416164) (lf 117657878806662)) (node (lf 106115624272032) (lf 102258474139688) (lf 106115624272032) (lf 106115624272032)) (node (lf 1558295504352788506) (lf 1117024657037197366) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563509310) (lf 1103509463463952426) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 123708011454609) (lf 954868679756480523) (lf 972891874627551280) (lf 123708011454609)) (node (lf 15638143175) (lf 837764092583641132) (lf 15638143175) (lf 15638143175)) (node (lf 1585320401457250336) (lf 8265105220901695832128) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 738665108900970504) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 891813890684928012) (lf 11074183301)) (node (lf 3020251173) (lf 14362001460) (lf 3020251173) (lf 3020251173)) (node (lf 62127843418129) (lf 102258474139700) (lf 62127843418129) (lf 62127843418129)) (node (lf 15638257893) (lf 9150612004428334268512) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140957193) (lf 13690830859) (lf 8560226081394077073430) (lf 1140957193)) (node (lf 4228341787) (lf 123159932829786) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215151126) (lf 1144040757645852724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 134700509560858) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 9328574516) (lf 1044926379994775590) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 1080966172666970152) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 8412634134196832010298) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 134705074077790) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1026937272333533268) (lf 999917876880851032) (lf 15235113123)) (node (lf 1044953874094915720) (lf 1008900880973873196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 6778806307) (lf 9150666030031676768320) (lf 6778806307) (lf 6778806307)) (node (lf 3326257) (lf 972852292208689160) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188972292932182022) (lf 3285391) (lf 7231871355800711905300) (lf 1188972292932182022)) (node (lf 3288719399) (lf 15435874358) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 1116994970222805044) (lf 132505178579089) (lf 132505178579089)) (node (lf 129757540335786) (lf 1103469878763061256) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 936836693155217544) (lf 15436144742) (lf 828753601639006240) (lf 936836693155217544)) (node (lf 532525) (lf 136354877866086) (lf 532525) (lf 532525)) (node (lf 135804116066455) (lf 1026926274868150326) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 1103509462792863776) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846491) (lf 102263909990454) (lf 7969903258232626429990) (lf 2214846491)) (node (lf 15369543875) (lf 1035940071326973992) (lf 15369543875) (lf 15369543875)) (node (lf 105784551419033653416149022) (lf 8265123232001670463546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 1103496271203270726) (lf 3244303) (lf 3244303))) (node (node (lf 125355399856260) (lf 1080983764853276683) (lf 7969930297422576746566) (lf 125355399856260)) (node (lf 1679437) (lf 7822284272944942678060) (lf 1679437) (lf 1679437)) (node (lf 1603338648727339044) (lf 9150621000632472748108) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227973) (lf 7969903241739952013320) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p40144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c9534809900e1dee453881280f7019405e877b114a1d8c03d800704051dfe05e92dd026501e605e877b0efe229444a8763101201e4004839a80ff01fc9b7d305035d4db635a8466a6d306240439368a6d7111c2d747c1858a1f029b4c107058a4c0a9b3c47901b54d9601f809a8ea703a421e8752a6c708a41549259254d4d8621b8065069e0e729afc06507394d76032800900f11e163c280bca6b70194099533d8b6e4cf29acc76710491d4e11a80650ea51d5e3ab83a0a6af1dec05e420384060842447c8a9111e1b4a9aac309167d4d4e073935180ca01fa9a7c7670fb14d36968807ea697039c114827f0f814d260328078a68f01940228078a5d30ce415452b98b6e119a3e0c06525d2215c3e0820f002a001c95c52e980ca1dac3cc92e88feb21fc3fa52bf817a4afc0d752c38f2a1e823a7c01b017a4b0c3a747cf90ae1f3a9a2c06f034613ac09e47ff912a1ffa9a1c1d104e9203e3fc880e8f731ee405e534180b609ac99fc1d103f11df63be80bca58b0b8c05e92c5029148de05e923708c54cf605e8467246f48dc3bd533b8082019407380790f12049299cd30503514cde38a82d6a66b042c987533380ca037c04b807926631d9c3b9532f820e04c2120c2e304814cb6248856d0a754cae2b68e60a653123c25853278112090211bc2370f8e227a3f8c8a90fe14c963ca87aca64701b4029929aa64320ac3fc87788f8f22243e352a1817a4a8403c475d8eba20d292ed25d0b794c7e29482d6a63b1bcc38c48479152211a92bc5bd24ba1c6a44dc89d11351e0e3c180bc907720ec43288b4905f22a441747c98f92495c151531b837a0d1298cc6fd0ae21cfa98bc19d06694c56321922a915722b4455928c8f131e244538764a627112406d531188aa16aa987c06f034204ea986c0bd25861f2a985c8a50f914c2617c8bd4a60f171c28347bd912a1ef2982c7ad0ecf22543b3530380ce02f496e8138a60303f42e681c0a5ff035c19a52fd8f964b941524771914e1dc2951d2a305494bee71c8866a5f317fc956c6d3255a219a976c08900d2072497682430f764bde45387caa5eb06f41a352f380d24bb296bc17f017a02643dcc77b114a1dba3acc05100a605e23abc80f017a1d643c2474d8f721f043a687570ec6203496b52f18efe02f23a9c0bd0ef61dfc3a687530ec6202496bd2d700f54bbe44a8808a5db072410852eb820e4b6a974c077000a04c296cd2d901794b9e04b82a30ee24b9645387d6a5c7014c04052e181264b7e22180daa5b74b6c05e4795912a1e5296ec795112a1dfa96dc781249e04c296cc783054e1f763ab87dca5af00241ce52d580b607e23c8c8a50f214b4e03b92d1817a4a869508762a59f0a3c10cc07104311e8e43f87a2a59b0cdc0d452b5a56a1ee2965c18702614b2645287b88f3f229c3cf4805914a2012963c0bd258b1e7c961c8a70ef94b063d481aaa57f4a843d452bd81e6020295dc10b02751e5e3cb887f0f7d4ae60988077256f1e4495ac8a50ec54ace0d4812525631eac957c8a70f114ab6456888ca5571d5c3e052a981de06a2101c7c1017a1d5c3c141fb83f6008c101415f811e057a953c1c9041d057e089815ea54b0a8c951c0bd0faa4a86452877aa53f030c0628334910f01c414781cf04311d6e3ad8886a433486438b529d804a00e40fc529b81f2020294cc08f02bd487622885ae865f1bcc90e432d865e035419647ef8dde0e142b284c48ebf1d7c3f7529783b2076c374526d8ad249b294ac6eb0a5e19943935293906a1c6c3aec75d11414a4694087618ec222aa947c0a308654a36379873ea51722643f1c8a90fc51d863b088970e354a2606c85aca4e71bac93952878de61c6a942d24d00754a0e0e8805b03f94a0637f873e8fd322b43f4527f85fa2f3293ec48f096549ee1558209059120c644e8830a4f303f41a35277905a21164568844a4eb21144568896a4e7198439352718dd619b4393526f837a175a448c6d3109222744484837915a20da936c1b9014605da935c6d7245d49a61458254a4cf0dcc00d87fb114a1d2a932c6850ab60fd421452638e761ae445588ad1101498638b925f8b76497644d889d10bd3806376860f0e6a13126ffc6ff06160b226fec48d096137e60e981d105e537de19082ee8a130d6c2844df59bea37dc320864d1bfd37de70086431bf937d66fc8df70c8e37d292dcd9b0c962d7a92cc7b924af22943ea525588a2068c27d85a6a4a700240028001087213541cd813324a3202c927c87f0f2d050e0d184fd028549360e981d50dd1492e383870b0b49492603987270e121c2c1d7524788aa036a84bc111094d423e2239244a0f3425c83c84d5211d49160cc85a6a4871c24396524181f248fe0368080909f2294427523d8ac210ca397c5310e5d48ee375872ea4731bac383872aa46f229441045098126112c1fe45038a121b7c28145c58b8a1cda91ac3b10a0516a60498355246916962d480d70b4948d6208844307f948ce34992318db248be2b48736a45b075c12a522b8e3217fc914c89910d322a443452278d2648962b08736a44718ec110522188e2120c06d521f8de618f431f921d8e32486e39e9219912e38e645688aa9c0b381470985111c71381628985151c09485e37c871aa42b126424d803a8443075c1448220a42715b4908c4910a71) (ReplayFast.packedGroup 6 0x50063419400a8bb09640e392fca40f134409c51fb808601da2f9c5f50be547de8fd843b088247da8fdd207087247eaa2dc037021e0444a2cc3af28af18cc31b86e8a8ab1594a29c6ef0e6d51460468178a89f159c39b544d8b22173aa25c53105b50d7e1af835d0dd15126044828525891e06044828505c61e02a23c5610851511695a8210a65f0b149978797041d510e2478538a88315b40d5543f86020492a1ec451075d50ee21d8864a87301bc0d080daa86f172c0e054358e1e16443a45433807e101ca18d349285f4cc404c542d834604eaa15c6850cfd50a6010923ea84f179c307538580de4e12a12c2e3050a1e749859421002a0912a11c68b0e6d508617181890291507e3cf87ab0351507618f80daa837069492354198d66505e2f6867ea82b148424a87eea82716e4231541186960e6aa07c69901b55036266813ca8171a1c13b5409821604f29d2c1a100de4e92a03c7710f555016108940380320e729fac45527e9491e1499246a803179c33f53ff8f161dca9fec5ed0c794fee340867ea7f34d6423153f7a60a06aa9fac74727b14fce3ce814aa7e3181c37453ef8ece4d229f5c78b0ee24faa9f6c40701314fae0928301012d4fa62dc81aaa7cf18b41d753e58f2e085a9f1c13327c3493c00d53df8c1a1cda9eec8650f0a1d8c407807700120e6a992c6eb0e6d1fe62da84d103564c94099465784221eec3e187fd101e1fe41bb839f0a22195a960c86525814f6e2fd81f2a7b30a4c35953d7895e049a9eacdf903f14f4e09992c302954f462dc8aeea79f0d4c1d753cd83924c2c12282dd06554f2e1378736a793493410053c780ee4ad440953c58ece01da9e1c6eb05a94f0602a923ea77f18749dec34b07394eee22283aea7731a1c13953b78bb648aa9dac4810d894ece23b86c4a5fb09f497e8242a76307e40ea867ea75f1a1439b53ad8e8e0a4c19953ab806a08029cdc3870d1e49ac30752cd808205fc9a487690f5e4b34168538f85ba0cdc195536982fe010499c536581ee108c0565363811209640e387c8a6bf05bc39b435986b20d5c374535b80b609bc21380aca6af062c432534b80a648fa99dc8630b754cce096856702ed4b9e071804904ca4b9a3f9d2f70fe54bb601b813c80ff019403f47c984fa1f22973c08525cd1ee604287b8840701a410152d781c24b5a3a9c08b0ea54ba613f93628e9b01ac3a6424181120902971c0eb08c54ae621d92b8a54f0a04974524981164a9a456c28726d122a6082933a914f021499948a58dd6492244ec181271d22560c0935a912706049a5488d88724d7a444c08526c921fe14192ec828701bc0a1472f8dd61cba03bc06500ed01f6032807c8293021c0a4420f80d2083a04dc0850135090e04482428297021c0a5414f810e053a1cfc06b073d0e76035839c812f021404b43eb81160faa1cdc06b07350e8603583a0829b021c0a6421380d2084a10bc069042d08460348210842b01a410a413980ce04e2099c067026504d60338134826f019c09b413180ce04c21f4c08b07d102660428098813b021404e440988ba1022122c08904890fb604583ec90fb1bac9cd487b80de4b8a43ac89d10e920e644e88388fdb22743f6486b913a21aa40dc8a910351f4645487d08ea322543a84879912a21e241fc895107d1ed644a87b48f1722543c54865914a4d5a3a5c8a50e952046452881090c72194431484d90ca213241ac8651069207e432881e90ef222443b481d91122072436c88910d91d56456875490e322b443847f98ff221f242cc7f910b1210e3fc884290571fe441548038ff2200a42bc85710f51ede42b87b690ab21fc42a484190fe21023d7c87f0f5d1ff645387fc8f67229c3d946d391261b4a3aac88d0da5006e3aa801a8ea31d4400d474b8e96006a99cc0e700ca4ce218ac2e303120a1418a53a980ca05fc074822900824ce2409c06910254b2e083806725954e9e0bf93a0a52b1c2494a5269812249a2921c6eb24850ff604983fc815b023405646118dda1842911c07124450876038821c843701c410d421f80e2087a12ac09104a948b6048922c8e4f1bac39344c78dde131a09dc06f027505060378140827f01bc09f413d80de04f2307c6ed0c1d185e37686168c271bb430946158dda1852265c6ef0995131637784c489931bbc26447298dd61ca2396c6eb0e591cae375872aa4e71c24939422180e208829d2c29326254e8e3d681a88f931f24121529b80de014494d5339a67201da95dc19500de4aea9d0c087020a052203fc5b900fd17ce2f9803aa73f1a04362538780de4e1a9cdc52927354e762578a74a7371c2c3935379850203b419c82a2a5cb01bc0ca93788f974b943e5532f831201a4162932ea11f172c84743af80e60eba9ccc1990b5d4e5e2d585ad272b12742a953938d0e09d23fbc8570fed30c62b88c30902f1fe440b479d914a1e729c8c08501c609940248096a71f040c098538d806e0e529c5c1eb24554e260389387832a04ea9c2c19501b54e0e01c8394a703073c0ff530d875a141a3c0d30d048902f63c080bca57b014403692bca6ff0154920537d888e036a040c02b004602023dcc7b901354dee24085d6a6f304ec010929a8f1b21fc3c65377867206a29bac5c90a0d4dce0449302a6e320143b1536380ca4d8a96ed325035d4a9e1a783ec9027)) (q (ReplayFast.packedGroup 6 0x13dc09e55b785fa31f2adac6790dd156ce29285cf2a6e4882ad8c17728ee043494c55afa9521f92ad6c071043600c406d55ab913221a42fe55a98dea1c5a9ddc3df27760f8aad3c52f0fdd4a2e36782c08fcb158c2e946cb8c9a1b2c43685ff0d8e1b3c38c928b05811b2e3f2889f05821b2c38c55a5832e5492ad1c1eb05821f943f3886d106a17fc36684b2ab431bcc38b46038d9a12b4301559f8e6a56760bb817500b202b2acdc3f5086156362f2958cab33207c43755978ade14e2acac693015609d2ac9c37f071e00ea9c6c0212719505e0498091282d55de4358884a6674ccca22c093003e0244018940103fd4cceabb893a92c7511403b493ba666258c49d5591906e137aac7c0cd0196024c04886dd0e121c1cab6558d8cbe183a826c2652099562e3848728ab1300c410c533385f64cca9f0d3e11139561e23a85d6ab0b38e439e5509812602343429508ab070db4ac0c6d32aff20d4258557d811a00bc00f808f025a05e2abdc6890e6d55e62b4842eaadb19fc34086b292ff155c4bf5061880e1004830491992320b5aa84c475085d4cce17c8936a61b023400f8091006207fc13b5131811a024413a82710d2255aa894c52b0989447604680912ad9445e39a827492bf0234047895e92c70c044b150a18e224c32819c30f065d3f0e37c86f5132525fe049808f0b1615424b9c6530e31257e2b181bd02ed2466ab180cb017e024c00f809100621bac91f821921ce0cf44af897f12c6246481981f9126e3f0c0f4940112e53f0e0488fc2a0670244819950892ff1bac4bf85670e6e0c0481982f9127540ce00f80312aee1a440ff4fc3a0664284171911d1f8608a489850a1a25242841629116a1d3193c2ff497f811a00bc00f8091011e04b40bc873504ea0be4180893a92bf257c4bf50e7811a00bc00f808f266605ca819c08d0122023c81990e704ba43a2abbc08d012209c2abac73502ed55ce00f803103f118a631486e8aae3023400f809100621cdcab7d47d04ed55b63468274a90b10f4a42556b803e00c40ff48a38e321d7e3af88a2aad316442e855678ade14eaab2c03f26924cc4444495f85f2257aab1c02f019204eaab0c70b0e55557e02e80acaabb07740ef86e8aab7073c10d55598b5a030c244480990120fb2aabc357092a197c1ca55558b9216b2aa9c1070efd5546045843f10c9553e11a916eaa9b0a1c0c892f0aa9708940e281f086bb13dc1ae83aea41316cc2c15113a22648242db9110a22716cc2dc9112aa931bec39e5547832e036aaa2c19901b5550e0e88254915722ac44b55418c9a1814914d2290e3154de0379536a9731274a5c553f8806100480f553d8d7654ee3ad889ea8e751cc1cd553985a21caaa9bc0730a0554d607e80f520490b3e21c948107410b1e16386cb059d54ce01f8403013154c629b83e8aa5f017c096552d8c76086aa95c187020e0522a94d35908c9549e9988096a7af01349eb552581220a2c06d5523895e145a3c4c4af0f124d22a90c11905ce4a642cd832caa3f040c083900e8f131e240934425884a02b43468488aa3b046494c477f80ce1dfaa8dc18702924b0c099551980c6545e30581feaa2b1a4c05282748f9709f415187cb264d544e13e81c704b2090aa88c4ef2a1f066ca86c1130279542e0ce82e905160caa934c2e924d15426139827502de4f2a948c30f2521541e2b480ab02f55416a8295071676193c66b55078ca6193459a550599c22ce43288cd4aa07143c8c4550199020c045fd54f3a9e6143c2b894fd060620bc1a1885d034e16f2a7fc5db0bfd53f6246850f096553ee31294f990e2219aa79c48d29e54be62ed92f8a9ef16f4a7ac863116953ce2879319096620c445854f18abe1cdaa77c55f098953b624e854ea9d7158c99254e98dc6183aa73c4970fdd539624b84c4a9c71a0439b54e181ee1222a6fc6890d8953763438736a9b703dc05654d98e4e1b7430854d7903a1032a6ac56f0b79534e2ac8497098d534641788690bfa1b3425854cf891a20bc25854cb8d06532aa66c4970991532e3768736a99319a430754c78ab602ac0ac8178a98b125426354c387221852a60c24d05e552fe36d8736a94f156ca5354bd8aba52e2a5dc85d0b7552e60ac854e9c030e2c70054b78ade14f2a5ac7fd104552ce44c871aa963217442f882f113612cc364871aa95f17ac2f4803aa95b125c2a654ab8d46036aa54c1bb036a036aa53c3f50a99529629585cea94719cc39b54a1849a0bb2a4fc81d109552762979270a937022c042840b88ba102a3a2c74505dd526699694979092525644d871aa927111c24380da85cb0ac418782e4a923123c29f531785160ba498b548f80d2203497792ab25e20044108548d811a03d406d5407804207e287ac55b0aa5426e0d49407012d0c6e171831aa13342640c3948ca133426c84c818f21e9426e0c681890322426aa46c18b0312432aa45c771100d522607580df01d24152a43c235290b0d3ca41c39d29034dc403b547f833203f49be547d8dda07faa3dc04501d208d403b547981c61014025809aa8ef158c0bd5475808a0e74a39d371269151c60899386a8df166424e854ca8db1a4c218546b818e17b49ec5469812e501c0d55467833604eaa32c33903064ce2a31c18d058a04c2a30c60b072a0f2c2ac84c6a8bf039402584070135) (q (ReplayFast.packedGroup 6 0x153c37382f2ad231154b47c28d01b5230e22e85ba84d309a4343830111855a3617c899ead170bf4180893c8cef1b9c33b82f2ad131b8417656878d0e1a0c4a747e5837a1f92874c1592cbd259e0e7821892ab0c044aa486b83d643a2134c68112ea09a43438935053e245a3e9c52109891f46295968684d309a4340897484d3245c3e889790d0e1a0c3428269126a25c44b387d303d2193c43594ff0c0a24041b6929512d91f4648b895d0df225cc44c87d104d302140448268ad0f125ca7742698d0e1a0c49a897103d209a2b42c64503d253fa3e2c23929fe21a43e25683806a00840ff407980f2000c0099472ad03073c10e567f87fa5002b3ec6e50c7959ee2f386830c2159e635e953b0e3959de074874caceb1d8c9a45673a56e4d22b38c34b073d3ee612c93788e9b3ee43a6566f88aa06943a385aaacdb1c3c24e859b0a0159ae17c82f714b1364e32686471b2559a62af84c69ceb1c0437b86fd1ce9599e57b8abb06da2b2ab19c03f2c654876279921ca48f01b40799246accb16e42335663838a0a1c107566183a207f2b2fc4970a9d17c62f8803a9b2f0be46cb52198de6486439d565d869a10041f4565b85e60cd2b19c0df2a4e01daaf5d5eb045258cab2cc04f0bf60dd2b2bc44d0a9216aab2ac5632c29594e1268272aca31cf445887ed10ea0b243678624ab57176ca7d94fea5874b0c0a7474f810e041c0c3874e93db1bd42ed95ab0e31276e4f689db0a26275a4f6c5150a2227b2b06c5db0c86583438c564f91e601cc037850f0a2a23a448685030ad6122ab26c56902f5592e2b284c8ac931b6436a850a8ec31d8439d55d5838a5752b23d2ab0421591629a85a6ac870604076877ea137038484d475d8e3a123c3ae564189162432b1fc18f2c7b136c099563b84ca025ab1cc2ff054958de0c69608ac6b156c2175633844a44cab18c0e1013158be0238126ac5b101404c4fd3808e03847e9562b80e601c4388863cac530b144495627a7ee01dab12c7110a15588e132809aac431794307561f913e1c72b0ec30b2a91586e37b871a8ebb1d7425856198392080a979c28325e5585e455931cac2b1a3439b55d584465752b09c7070e4d58460c081aeac1f00a400e86ef02593ff67fe84051f4507360e681cb0ea958363aa8896ac17202c977924f25e2003c0994fe38bca18427eccfe31fb14b5e04392d6ac130a1c3e0560783024032b02c09920bd580e8ca825d23515806379873aabff1a4c0558432abef0cf40e055f1a4ba1c72aa9c34f07d1520e0c39552a7ff156439b4fd381324ffc09348db9fa6236a8ebc52f02593ee600c80072905230638387288f2f15a4a11448b891614347dc845700e601b4016801d0f2e1c9447985290a5e0f7447488e306ce1234258882f10ba230446e839508ba537c48248c18052007409688c7060216f446081a72a0d1e5eafb87290e121e5c47f91d700e257c48b655fd8d12183aafdc3750ffa1d92afcc5db0bf957de2458fb908ae034c067807111e614a433686650796241422e88dd1f8e45b493285a6abeb1d8c402839aabe7522c04c55f18c3a478aaf0c1ff0d221cda245cfb908ae01cc03683e1091619ac3328fc72bd1122e7dc845700e601b4245870b0e120f847e395e089171c9c907848aabdf0bf446d55e78556579aaf6c4d5213d51d61a59474abd7447c1179156abcb0aac0f592f89fbf088c1128fde9ff34d3c1524fb99ff21e5c7dc87272bca122c33595e9918e22ec038801d005607fc47c81eb2245122e31f807300de5784283848b0cca19ac45d88cd118e23e447f82ab03d6579e2ed94ff0e064ab2af0c07300e201bc00e802b0cd607fc47488bb118e23e40f5909f09aa447aaeec07300de1254283479781a6033c3858796a41f19947e34ff99f7201c400e802b2bc23ecc7fc9189117608b4112920f2bba453a859c7fd06e53fe6038806f1ff242ccaf2cfb91f8e578e384917b8cca1c9a7e3c8bb1f8e23327fcd5e100e601c426a917b11e622ec466850f0412238c94a88fe9f6701cc037806d200e3ecc26a8ff8abc33ee403780730a0623a2aeec66b03fd1e5e38385ac8273085c3cb8138a3af01cc8eb55d9a6761cfa7dccfb912261434aec533ba67622d2aecc8f3119a1bfc2dd885b1c721cea7f1c2231fc5470e2ae815902e93f1e10488fe9f735784392852f1f8d3ede7db822b1f7143f6116823521f93f1e7e3887d0e0e1bac06980cf0052007409682d1200a0c843a485a701a6030400e855d02b21cdc2128178a2b30c841a2512185f2234a4d1c2f91345401646982f9118d3fd62ae87369fa70bf44634fc7917601c40368fc71fa640148c3822923853f4e38395dd00e601c403691211fea3f4c30e88fea24301c411a822d22b13f1eaec807100da578caf29121045a3f1aaf2c07100da089c1198fd2abc701c40369005230e08948a655e18e0e01c4036872907a245a47f488bb045246aaaefc229044a44baaeec07300e2576e2f2863cabb3007401581feabaf15141fe535d8ed2202c9ae839aabab09fc101474d8e9a0842ae9c12d2ba3159c26255cf873a02ec10855cd88c64f169e28824a20f1ffc40a5103a20e08a488155cb81ae031c0e055c98836571e1aa83fcab8b04140a555c3a52e0862ae0c537029d56fe033818f0f0556f619e82ecab77152428455b9822e) (ReplayFast.packedGroup 6 0x535c42557e982ea05dcbf3c0590259570e14895c2afcb183cbf1c06303f15f8606385acafbf19acb09521ba4361c6aa4cc6f729315f7622a85a6afb719ac43e57d9822e04fabebc0d709115f56457972cafa70a7c35d567988ba194c14f9678aeeb194cbba57d1a55e201ab96c6fd2e595f3e2b896da9117218c44557abaf565f3602e8178af975dc4a9d95a8af93227c43b8624a9931a24a6457bf8e225efabe3c29104315f161d683e0af871d2c3fd8374af83179430957bf875a18f2bdbc1052f6d5ef62b597bb8e1e5e02bdcc81d10655ede0a487a30035497e92f871aaf5705d40bc80f50159559e2479566ae8b166ca5c4c0d981a5d12b8dd71b2f555ed637f873c985b30b465a57b3853e5dd2bd8c56f24c5594637f9650af5f0aac37c82c8af5b1bd466f57ab978a0bfc64243ef888e0fbc21457a9889a16b2bd3c08f004e5e52bd2d78d05d95e8e37986f90dea34f2a5dd32d0ada52eabd0c2ff17795cbeb978bc2990f2f1c17f8c86997315c42b78cb8af3f2ca417f8b08af375e6c531579d97a20bfc648579b8a26297abc3d78705de5e660cb8174af2f194c3258cdaaf2b0bbc17880912f195e4e047809105e15e4605f80c90382439abc7c0c70b4d5e3615a82b7007551460479450af171c6c37c86f719f55e261908342af0f05d40bc80f503815e1633d86e8af07049c95881aaaf030c843a4557b8dda55eabbfc30118b51f4e24a85670fa55df62b694bb24254bae03392eaaef712543e9577983720d1225cc6df09721c9abbbc5792c015dd6a9e931caee7125429184c4aee3191c35c576f852218f2b71c68f2dc548662b8851324315db618082fd180914fe0a2853eaed702540bc57698dda1a3c917484990722122365c11f0d9538b62b78e2caecf07b40f58b18ae8b5d146494e3b8af215bc71d4fe9a2d208a47f457658602302271ac5791c695d8e37282ecaec307a459e575f83ce2e8ab6ed6dd25195d761808c28985b0c04616575b86022f72ad0d25f2b4155feabf886eaeb31234719575783da07ac587528f8ad24a3abaac36d2da95d4e17e8bfcaea30bf46014c4f8602313aba7cc8f05fe2f3a606c2fd18195d0eba18c8aae9b0c0462154b38556223ca59574b86da5342ba4c301187d30361808c0cae8f0bf41808c02ae8b0bfc5e9574385fe2f2aba0cc8905fe2f22b9fd73f05fa0c04607573f97aa0bfc64a573d85fa2a8ab9dc66d24755ce6012923eae6f136c81457358276142ab99c85710195cc60f58b22ae5f0bfc641572d8ae21cea98ac5db0dea4c52b95c2ab0e061d52634c6f518d15ca628a8ccaae4f17640f18610ae4b152c3744c078602301ab91c47b0ba55c8624e8500ae3f14c493857138dea5c4ab8ec5110a2a38d2b8dc2fd06022ffab8cc6690c215c5eac9860eae2b07aca7f46038c0612c2b89c6430e315c4672f850f1c815c3e1b68dfcae1b1b9c177570b87b2015c1f05689ad121d2229ec1450a795bf6b7e897aae131c3c37457078126485426284c706aa04a401d4e2d8ae238b2a4ac6f329295c1617c8d52ae07067419854bb908e52eab67c2f92d9d5c0617c8d70adff0bf417c8d4cadfb0bf417c8d56adf70bf4b7cc2f91a955bde17e8dc6adeb05140bb56f385560b02b78c2fd1bc5373617e8dccaddf00dc012812caddb0f2c2e756eb88ae1ae2b74c56126495b9e41a886e86c70d8c1aa860e83bf077c0e88610a92f1bcc28a94972b2d5b9632396db2d7b5af445855a98c8e56a2b71c3872b195b8636884b2a4ef484c93b94fcadbf226438c56dd8606051417756218cba5882b6dc6fb0e755b66b4c86bb04461892acbc48f2b2d49d624795970de649d2b6bc03b056e128437456d5891e524493b84b09c6f15e471b56d3a9a222629c5c65127155b4601281fea4eb49d438c44b7a52612dab67c2fd1aa95b3628a84b6ad975b2c17c82fd1a8d5b2e63a82f719095b2606a81c0915722ac38d56c78db21cdab62c66d27655b0e23a85310b9d5b060318432ad7f07dc30a56bd91364c72b5dc19301b55ae630e9218ad6f1bcc91556b591321c5ab59c2d706855ac617c8d7cad5f1c1c3a456ad8a262b02b55c4792d530e242194c6f8de61be46374cbf8a2a143c65f56a785a63d72b52c51514d5589e0739626ab9b03acae655b18ac656c2948c6ff2521521e21e9486a8c3018ca30546981c251a23fcc1850ff151260c494488f0306243c0407f81d601fa3e4c0890f915a8e0759664ab571904ad549ed8c8627b2b1dc0ed2c7555be398956ea6bb1bec311510381d64d7287ed0fd22055536034954cad43039c0d55559888e5562904c43b24110b3e07582ceaa430694a90431b850a0c6a997c287265d516e229945aa5d303a49745247811a491ab29c6872ca558be082962eac470124b1155c183165702acdc55b2b35481e0c79206884b03dc212554b8086552a9f6c0e527d955560cc9554aa37041ca8d569f808e025a9d9c68b276550ce072943284830a1412052b981de4ae2953c0ed254d229e01f88a6a253157c89456958aba5a52874c55921d15a760ec821cacbb10dcb2e5657833e595ab18c0472c6157fe2b495feaa131584a84569b832a04f2b4cc64129fd54b6148952cad2f0c2c94053ad834a4eb2a5cc55d2971519e0899466913b019c44e488981be2222916c28924595a560ac8550ad27)))) (q (q (ReplayFast.packedGroup 6 0xd9624f8364a0cb3fac89d9065044a45aa73ace7530c5625e65693291981622e2b796dcae330bdc5df4d6585f235929b2c19726ca07028c7c08f01220bca893c6892e3141368c7904d224d4646049988aa2570694177503fa07e464482b8261226940fe81f825904ca413a81fd03f04ba44aac4ac30b06122f5a9cad3950aa2624e22385acb0cb055cc325891a72e1542bd0c2fd2f4145762f3861122ba623e031860ea7db012c9f657e58dca074cbf2588d833a4a62a03c035280d45fe8bf8fff045246eac45c3550075622617d8bc897e70c045f9530985f64c22c43ccc7310b0be46c358838266003c4325881820604cac30c515151547de21f91f6b0570b5c1a3436186c20ff2bc3cfeb235a08a48b55759818660aaaefc28f0435368ebd485529a87368c1828d429c1b0b8c511447d88fa5d64706535582a6153a7e0c12902aa5e1a681d8611a052d8e020934896a32d3c5b1830516e92d065a893551681283e5078fc12bbe446ac3fc2f91ad561f608b86e8a6cb03140618330a32f46b489d8259232d45762f3867f267e18427f0d32918793f6e02e9364988b13c427286e897e70be45f94c3b989a31142b68c3a941f283c7ed4fd79fc2457411a8fd69fc308ac1168fe096a30c2c1878b50a4371bcc90d587b8de61d826aac6c90961340e6aa830f1a0538ce2b88e32941f08bc1118fce94070b4491d49f7941e280c2b689f69fdb3fb48d7822922dd61e68858fed218a473c8d7962922dd61de2b39215007604a42635859b0b20bdc17e8b26b0b361645944b7385fa2dcac3ac56b2d7955e60559578a0cb3facb199064b0e729842bc8a5eb0e347348d68339221161be1828a9aafef5fdc56f857915a561b6574856d15b92e562b8856f17293f6e8aa95df1fb501e60358078b0d70184096586186160c2467b58578fda22c26a4cd4b0af23522bd6c10f02221ba2b78c687264951b60cc85aca4eb615c8aa822d1fb547462b4946ca363402445390749bff15742a64c8b8bce1bb4343867f089e322c307835530aa3fd41fe4d57841237fa645c68704e61a1c305958d0c16179c343867f089e322ca6486b2991761742f386870cfe113c37680c50d360a4c7fa8c8a99cb04542834c8bab2a12242f386870cfe565413a863f07ca5a4c376866b1915325639291d08f0307243c04c8ba796159c64a8c8b19ca31fcb788c93194a3384667830908ba46c2645d8612f5a322ca9e88990542211c5998b31167a565c5964c95ad9e0be417e8d4d1a96351c93a8d569917322c64a8c8924ea3212c34c6ed3099619e0508176ab6352a406d80a12b616196252854eb0c71bd472257ad8e324c74bd6586198fa338c6488309065d367e17c8d9e96c30be45b0585985f22d42c2bc22b046a3f3ab49c24d30ae61640ac855d2d264eb41785859aed26162c2fc6ed29b96176376984eade3324c67082a116753396b788ce4ad7b5af4b00585ba6161ea2c2cc6870bce093433f844f07fa0d54a6486870bce093433f844f07fa0d54307802d3096179c343824d0cfe113c04998590d5a036c1949850b0b31bb439b985905e2197c9ec585982d209d2c2bc68730a6615c12685e70d0e19fc227984b01260ff4016941d05e209d40b48163264a5acac2bc6ed30ab1a1c91758538dda3fd2a0ec31d283961460a882f0b09f1a1cc26c5630e6d612e0508274b093194451a584788a20f82c22c64d06160cbac21c651163d61065228511148d105620a8736b07f141ca168500b07b0f84b85923e99b7190c3268cdab07705642a9583984ca58cac1bd32307b55e7606280c3066538c6247848d1c61302ebce8c0ab06b19445b855878a4a561ac19c2d10e5160c6292937a90770c04653473b8dfa20ec39d517b8e1245eac17c301163d45ee298917ab05b14c4ac3582b818e16bac14c5310e4d609e9569698b04b0ca40a882eeab071234ac1447d891e12447034327864e0a34176446d88fa11b406d58238ace131ac10c51315a917c62898e028bdf17bc2f84e3d8a2238f2c0fc15905dd60762bc96dc907720ec26f581b85fa2902c0cc513148d60562b79814961f0bf41808b0e98030bf460056dd9132225c4238e392dba14eac0bc71b302b225c4508e3910c64a342de8303034e5aca455c6f31155587eb0f85feb0131234a595495a63252544585591ab22225a621d809188537366e68cc6a933144ca4c54c58a425312591cb3d06022c8ac09cc2f30230c0465b580f875a0f62c06c68b0865602e9908462b0130c04663561f90da587aa59c6f9296530e61808c38b00f144456958058a2a2a0a330c7090cc21ca2369c70505561b4ac01d77901b5212624888490a7556161808cc8910356144405801817a21542bf57ff86023342bb6d6af2fe2169aba1d76d2e855cc60f69730a83f4e9c0bf80ef283d568e32795a2affb199443e5749ae92330abfdcc5506023362a7bd4f70e7d4eae02f93aaaec35cc41809760ae635cc45ea4cb98a1e5c3a618cc31060232e2bfcc70b0a5249c2bb9c5672ee55e7617e979c9817302c6484c318ade30c2bfbc56f0ae22b42bfac1e9143d302e1808c0aafe7082431257f188aa5aba424c84909bd5fbe22685a6a6cf11ac9b3527f8072129a603d27f180e3232ba3d7472e8149fe17f927e86bf0d7c1d757ed86da4ca4b738604afd730fc17f8dc6a9af) (q (ReplayFast.packedGroup 6 0x862c6ec96700aa031491f58db832a05d2c6cc0530259396e72d8e190a2a39aac6bc44b06b60ebaa47d48f073a004c00c8202b1ab1a3413958d387ea43d2c68c5570b16153ac67c10b027d6336148821eb19706840a053b78dea4edac60c0e91ff201dac4dc43708c9605e0318200a92b144ca4a58158abe1204a5257b9a8ce142ab86c55d26495ae622683fcacef292c28a8a44acbf15fc0a5879f10a140ce3239032acb31a149925641ab224cdaafbc6b92aee17f26c4cd89061e34baaf7c32f2b230c0c1a054e1a42a1312a18c87711654f961fd854ca6fb064418892dea66f552497d9698a60b18ec1ef52eb8fca2f2a96fc0f108764a9292bc4770d165654aff80ab071209e40e8803aa45f018c8c8520f882e5382204c50f08125ee46fe52038a2263028ebc53721d5473613f9676896b21a44178605057e12d28bcc685245d44860c9808f01fa4b7a870c06525a52456048808d04e22452869c0f1054a119441587dea163010408280e70296626c9a4509d8802596283cc3af200b00e410e4fb3831e1344c4049f3888250424f5c43909aa50424dbc0fb00da06949be492f81220a2406d4929887a0d3c1cd47eb820a05fc0a54789880a50c230fc5b5030a5a8226cc0410f11135e0c38132859712bc1b940d18ab2597a060c8e909b21d84479807300de233406888c7055624a42459613247215ac3a480c113d6122c03980710596136c907917885970c0c245870500e601c4037806d21a63ec485882cb09ae1fac4478665217e187c114892e8183033c06095f69253236c47988cd136e24a406884d900e2401419082d713e345ac16291cc936f144c486492981a201bc16b90c081a313644db8761091615ac3a488c712520344bc0912081a323cc2b688ed01a2033c06081c123860caa4dbc8c72bde14cc4f88559136d27c626c876101a6033c2d39781200926de24b88c70dde0be446987370ce660ea4bbc0e900ed25363b4934889b313644f888e9129a4cdc4f8494d8a1a23ccb0d88971c72034c06785ad12ee253448949778a1a23cc4cd857130f525360388571136e4c62494c029003a475a26cc97701a6033c2d688f300e601c4037891313e21bcc4a69287112e38e447485712632480c8c490e120f224a414384d92d72040c0c68131039a4f924a6c94d13e3244c47488f30ae259024bbc977122527ae26884cf0b6a42724edc1592e1925de014801d025a25dc47449b7936e45b24bbc9f112ee034c06785ad2c821bf4479851300e2462403790e100e6480c26c89eb1f6627cc073818111da144c37e88ab050e276a4f9c8f30a261bf492b49f181a6033c2d688c7092e4c123a2c6e10dbe05643a294bc93b71c6c4508863112e20dc44c88470922526490985bb09be021c21b92ea9357040c24984de8ec31d8446d494db02a23ca3b0c8f313562534c0a8760925301c40379189058a43823b0c92913b626ac48986f10ec124a64d588f3118e253449489db0e861bc44f849298e1a23cc289892913e527c638d88a110c616f40d3834493b7231c479894d2b2104260848103096524a637886dd0dbe034c060807300da14344ed87ef302e0f6c1ef84890c7e532449489f103d64edac0bc367071627b44f858158a2623a2ac8c56b2b2223a42b688ecab231b7c982d4bd2241430e15882c893ef123426e49eb91560b14ac8961a936f01bc16290c2935726ac48649b381ce06a44d7d305269126ae4a688f309161c1c4ac497791e627dc2b8856f13d52566489857111d1254e1c594c8929b1c2c4d9894d12ee1c2c38786e101a6033c29095370b560c044ac82f9302a26da4a6c9b30e1e1c4437080d3019e231c4a685212a6e16ac180895305f260544d7494d9366231c38780d3019e1484a9b85ab29ca0d9c1c589ed0dc20be418089ab129a60560ac94c0936726cc47998152a6e15ac387870b0de2238c4898515302d632628a9256b02b1c2c48649b38e16243446386f10a1a23cc38d870b0e1e63244d988ed302a244a4d9c4e90daa52e42ae82f929c626cac64c70f0e22034c06886b50d65631e387807300de1274c6355dd8a425772c63c59b0a156316a9d8718b18714a4a9b58c1a50e533c44c56d98bb622bc45888b310d221d43ad96d8af67194cbd952a1808a4a82c5fc38b2b195b0e2b096c2ab571becad5563b808e58ea881c43922050c6e0c4831ab16f1c2cc5b51f78ad647da8e8c0ab23a160b62b0982cb0771574c1d54c38d1e530a923c1a5248d588e0719622ab371a14acd569f81c25a7ac32c55d30c9393e3488e4ea9cb1564a72560b82165a6a96dc06725b54f3614193cc885b019cb05442b885a1cd421558bd83026202c5dc7bf0ed201dc0038210a8e7440c9278895002e0014a395483810e520ac5cc055250962a62ab98a8b16f149c39358b590d21812c59d2ef073962c607e9312a9571a84a5558af868262b6192832301b562ae0df8344b153162c2e958a78ade4a02c52c0a104f1628e04680930861628604780930aa5047636f86e10239627e051842eaf4f032406583332f4d627607980ac9bff15746ff589b8f3e1d92c4cc1bd28ed618e1848a6ea8df06941984dff9bfe154ca37819f01b53f06bc685671f8200ea727c5eb03ea184271dc193253138ce0bd8177021a54ba6f1ce3b1c66393a6a1cd431bc5127e01d81552f29) (ReplayFast.packedGroup 6 0x12bc255944d14da653c2c38a610ad61b6c98e961711325b744238a5705be14ea15ec9e71246143436a86db0dde1b6455282bd1452275c56081eb276e0bf417c8ac9153a2a2c1d685070a02068c2b596bd159e1684193832130050af65528923095e12ac28a89e315a628ac56c8927057a2b5a515caa513c628ac0f584af2a821be453b49278cc6249a4f1c515095612bc552892313c6527c57986a5057a2bb2a4fc4ab095e5b7a34fc6630d3d278e2868923095e653c2c3856b13ce278ca2684ab023e6544574949f037a0bf4556549f8e66561c2eb817b321a527c55f5951924612bc25596df1549527e22b8095028a103ca4f853a954b279c491850d023e1ccc37686db0dde2b5447c8ac7095e12ac28a8aeb289a2bec98e8899108e653c2b585872c2e2b84b6e853b152605141848175037a2a92ca7c7330daa1b6428099410b9d5b7e37984b52dbd601637586ed15f2176cb959804b1634dc4494576f8dd61ccc35c84570bae06f417e8aaaab670afc9db49d78dde278c4eb5569aede64d40dd95b2a89b1ccca1a944d2ad20a4cc9a98b0ac1b06f42e842bd8bb61bd438c960d11320af44348600a55b4ab42fe55b38e6656cc06d5647901a071413f9646b29b0714ca5c27f042165269b8807cb28f20143fd594588360e52ca1c4fb31ad65061d883bb1ef557ce0728929080657cac9fc18d310164f67b083b51ea964ee65d82fd1b7d64e6075934693bf00cc4ef45938b261742c9ac6d50db206640ca8504ab67163cad9576f93c61ccc2e885d70b264882b85c64715ed514653581ed15f1396e28a8aec9c4714545774e199b1239824f3c11f0e6651424f1c6d50db201bc039850693bf1ccc37686ef0e62007c049842f0729249e39893b49247248c51586ed0dd62b6c3288ad4924718fc28686ed1246249c518864d0c8628d434f8a32924f248c3758a369247143431f86eb12461914328864f124e2c0c34fc6d5075a1b6428084550a0e068c398869f326e277a493c6eb15fd248e37686eb15f2143449185150c96194c493864b0dda0eb457a49278db21b5428685010a0e068c31f86ed0dae249c4f1844713be5dbc37686eb0dde396c2408bb293c712142418e5c93bf01bc08f873328a2036a493c7330dda0f84b8592410bae2baa491c63f0dda1b5437586ef0e621b64491892713c638744ef864b0ca63864c9a99391c35249e31f86d50dd61bbc39886d90c8a19443278e2313ce27a4c9d8e26924718fc37686d50dd61bbc39886d912462e2c4938b910c9a190c5c78b8d32770eb4c9cc5070a02068c22a869f01b664de24286c4b26b1bb437783ad1c316286c5085a6b0db13542688f82afef5fdcc368af2afe71c0cbf950c5a2de431416291cea89f1bbca27593385f2298a8f8c3210681325664a91f0b2635344b5a592f85f22a42c96c565072213128afc3f52d29168e38785a30e911d7e18786f90c96430c3af931ca257067c8955125893a0d82861c20921853f66376935f084e1a44aaf4fcba24a3f647e55125a24a08a41129136a24b4494117915eb25700fc87058ef81d208d435b98eeb25316dc0d6590780ca03a413e80bca5cf0ce414092e6b09361241179906a7ff1bbc9ff59278ade5802930c6f70ada4982bc1c10303025e0aa70c56729c1441e1a683eb220e0dd2c4ec0513139649602d94dab2472fd45df81eb1619648603084c4ae4b5c94179591f8df225cac8ec68f0c2d646e20b805929b564662b384c8a88f190437d926288f711eca23591581220a34c58590d8e6605d2c82d337160d354614382149a0337746a8830f1a0163fe26a98bcabf701141a684052bf663b606f8076a35f63b489f91af044645bac76d8ed0462089c8aa58eda25e08ac88d58c5b15a1d229fec565099539ae2e780fd0ba139a62968726976b4ff43594bb3975639ac5d78bb90c822ed25d6d8c50d792eae7348bb3175a191c5d54e739ce6319c0f38be09ce707ac0f48bbc9767190c3268bb29cd3192c32886531cd139ae7398e6f0c9239aa739c6450c9e39caac4d58901b5412e114904ab093010cc825009846a4d427ffc04326913fde0d687af0fb53ed611498ba9f6300fc04b48f7820e04ca0d8d919066e16c407081b10f5a1d9cc8a81a70abe643426085d731da0254042838b078e0ec4c7d84a90b620cdc0d887ad107e3ed40d3855f26f64bbc3d485d10bae257c0bb819f11ee24144818af7244209ec7d898490a3923de4af84a90b623ed40d3855f0bae402447c88f7244209ec7d8851d0ca628c27d8cfb11fee3ffc0c0843d10c9402632686410a3a3fdcc7e8ffe9f6b3ed480498ff1ff564662af81a7321a13042e885d70b5202542a48176a8a7157ca295917820e052ac8ac55f321a13040d385d1021650b2aaed55d04a9644e22685492b8d644629a990f889a571ac86c0953131642e0c089b2b213075c317821ab02f182cc0b5907a69e0a8ac82c22f00ed640e3d781aeb20308b430e874cb1ff135428b58fd869e10f41ce58fb807e4d22c7cc2f917ed63de0d18140b1eb1f7495350358112021c81a52dd83024b7409858f3811209f412c92a4b1db069c2af98ecb1e30f242eb58ef84fa0aa2c76c3c9079a175ac75c8030ef163a602a81ff03f2639e348860eb1cb1a1ca7558e394c6297c2b88a6cb1c306540e053e981de4fa2c6fc1d70512))) (q (ReplayFast.packedGroup 6 0x17ec1a588070ffa4274811880d10ae113c80c86b732fe1952cc0c0eb00ed65fe30e9015052201c4407876d25de009c21c806b01e251eccba8f9901f2036c0be819725e20a0480e5733ae660e72cbec63f072e115c28683d900ae4902cbdc0f10d6e119acbcc3d7205565de81383cd203d65d60459023011265ce33e9016b2e3096411182a4ae675ccc32a596f92ce404a101c0690f0a080c40b801907d958660449618b2db405ca85900eb2d7022404590172046110ca9249b7887a10e48119025012626dacb3d01101fe060cadcd41b2039258e001801112c5354630c819908a201cc31d862d202a40ac13f822b004e1aa4a3f80db204a03e47cc95b91aa2408aadcc08b086e01ea6a8c62d205603e47cc863b202a08ac30c81991d3265ac80e95b9201a659c162901f1aa24ad4a3d55b9875a56e2cb5c3ad01f218b422887472aaa659c1f15969831a403427d950eb2cf3a642a094a2ab7304f4adc811528ad1f063e0900cb2cb3a6439b545da8ba406ac4ac22f202561be19c901cab3f0a4c3a38fbea8bb517480893870226403c0c581892052248e491901ca8bb05fca33900ea6eb04049c341f1838e09640f84ff7a6f20ce40c18ff68c574dd428546298c5618a26cec0a102f534f6345959e9a0308c4a2e4c71b2ae0bec17f8c70860b34046ce83051a794bf669d8dd9060a366267fd2fd19fe0c3c6a752fd86160c246784c0f9a020c2c1848cf297d74bf45ec8beb061e303a97ed89517d20c145fd529789e613e494b4fbb81e24bf2556cd4330de2ab26a1cfbb1509340e6818d42b2c7485c69d59618c766332cafc0e70351657674283391d11656eb3b8a52b2b313fc37453558aba4d52cabc2fd06020be45f559558ad210a2ca9d66b32a32a1c17e8a56a123654484884052049654620384012045653e1718244a78b03ac9e29756b28b3a2cbb38e8eb21b114cc8653818dda4e02c86d52d0c7600e41d741378302135409b5665887259920f8d32705f207c2c4dc0e7269162460318394aacb037cab2586d8dd60b6c7ac5863b0661192bb3c05d0dda1bbcbb35833904660163bd83eaaedf1d8c9858242aecf0d54ca2575f808261ac75757578802626a9c1c6ed0dde008c9c15441830e493c3d187af026651040a55301832a4c02b53c6eb2d4d49d637582db1d69397e075846726b24d22300c2bd07531bac37786010752143c2898cb48753180437592750751180637686eb0c020ea42888e5f03d62e9a300c6ed0dd61bbc28785130c015b7e5c58baf2dbb14445cc4ecf9d9e3e0475d986d057949d62888ccea1fb4c84232504b8dd60b6c74350438dd60b4c7b04fed8efe10b47d3c01707353e76179819d05d93e6e7d38fed1f3a08ac7cd4fed845a08d48214fa7a0b6412c7d34fcda4ea3fb27ddd86314e13ede87e8fb71f753f2ebf281fa9f7f1b9433d965a9f7b078cb294a138b5624cc06d42279f96089c5098fbd1f96089c5098fbe96532ca4bab8b6c844f3f2c1188233044e3f327dec22b1f795afe34093248a8310642a0990eacfb0184b01c10b02594c36346930cab1f024c04893fa93df563c288851513dd563e4ec851313b9562622e85c092af123428884b292a314ac9bd4027804e439a064c38b2ef5009e8988027289a254418088ca804f032405f80270382447449d918f2f260c8437286952ad9009e4ab8027117e194447e49578d1218fc9da4951804e255c3268950804f009c4884933819a0324049808f3121009e49980cd006618fc013887d075d009e013808d006600bc00f808f0c7e5624ac5929512325e54096833d02e5562631f87093065285e34394169267285c49951198a5e1c9a50bd119142e0b4288cc63f2b1e1ca250bd333004e032406680bf019618fcac48091011e5e4c190965b0dca59f4ab64a13845a08d41199118926724cca268a130c8a193c50b86951431417eb01905eacfb1b84b3e56a5811a024480b901304b24062accd0130bf6407aab7c5ad0aae154aab6c0cd0196024c048956ca98f18fc3944555893a1552a4fc68f0c1d057601b824d056e5004179844f02ba0ff2a26c0910126500292bc69107265afa573c44f27b12b062299384954b336c669864719a928ae081818f0265278e0e7952c93af1b6c0188091003e02348c7956f1275249e2a4924492470cf49d6481f81d603a47a54213838a0894109469f8602229a300ce1d03d62e422dfcb33199207a45e545a1aece5d7c623440f881e5664302453d868a0b4a255c80510790ea637686ef1c1e2e240f58cac864f1bac16b8e86857b248c37582bd15b61bac53586ef159a12ac25786ed15f228dc0f589e70a1a047c399832715e21684581860510de207c1808a530752541c0bd8abd012a117420743a98dd629ac3768af915e228dc0f5860505f22a64437886310ce211448687330daa1cc436c81a7326a0ea4280856b0b7e115c22e8abd015655e4a63817907ca14f457345a18dd614344f386ef159a12bc2558a6b064e2bc43768af9146e07ac34f8aff0bb61804c02886687531b6c37583a9327a0b6cade81b904a2036a193c6eb14d61bb457c8a3703d624342d083271605168637586ed15f229ac3778acd096a220cbb743278dd60b5c37686ef1eaa3c1c0fd968300c607fc01c925707290af64f389230a1a1bac37782bd14ba5a944638a5f14c6) (q (ReplayFast.packedGroup 6 0x65c0d0819d034a4044806951f2052039c1e383bb203e408402296732c7d5826b049018b37f1104ca7c3bb20415826b04900d032a404407381a320520a948158081202a05f41148339329e06bc2da83d1204d653eb04900d032a4044073819b201e021c0d1902901024054143806902fa1eac3d492f7329e2192b04c081202a5824cd7c22920315826040901502fa5824997c0e920310a960409015045a66bc0739011032a064c0cb900d201e407416282a5265e493c003876900f966becd78081202a08b40be99bf20421874a478287203a66c4b1e44d78102405411699b909ae40a2cdfd9bf2046022c0409015045a66e481499af0772409c26bd3510ec61d9c3c8954d203a06840ce900d201e1344a8f84d6b37f020480a822d335e0ec480f8045336e66f61419972b36f020480a806902fa4b4c043900f03360674cdb59af8102405411680b3337240a42209021335e66ee3b19350b373020480a817d034606948069609203966de3e0901c842b02ec04090150c3a110410a90290346069480699b5858a4072cd7d2c90f2202ec0409015335e18649798211042a405c00a99b5201a0b1480e8197034a4044814889509a20ee481359b5834640a421f99b38cfa408acd7c791261602cc040901502fa66bc80e994f2052068cb04900cb35f065c0d0819d034a4044806951f2052225421f84cd31ae408aca7c0b30176020480a817d087e408c3e0819b201e19f480b81c9329d66b607680e9334b40440ed8f98ac7b05f40d0819d034a4034a8f963d20510a960ca8193054938360d0819d054b66948064081854a02047cc42a59c1a0a940ca901101ce068480e99ad01aa01dc3b587dd0432637c0e79017335e404a706c0d5008665ba152c081201a0a9470659b1a49e1da49a85977a02e404c80c827104b22c32706c0d5043240440cb901d0326403ccd681d903ae383480b42a59f3266b40739977039e075c8099017008601dc3b1876b0f221f74152901d335f3ee480c42a582fa0674152951f0265020606a821901860202cd6c0d50432008c061923f1f32035410c81cf3357404c11790189c1b0bd470659a984324052cd3c4cf13e6160c42a880a86370c6c80b540b8442502acd2d2cb201d488e7cc8235203a0ce414080e712ce404c021984904b2405c91182212042186433e94852045668ec6f8089202d65f61d8901eb2ef035410c587d81d64382406d23f1f310a960eb9017039e404c018802b30fa18ec152880d204161f62668039006200acbe0902109b61354814902708aa506c3a381a52aaa661c07f57c188a60eba972c1a102794aae80c909d84fa637c80b49b7843200d409f41f1886e0d341f541dba482008c0f8902b03b64084955909d204e65f481283c926fe566430b98df043a5f044db52ab83e240ac9bf901304624062560c2911581076e30b81db2a59481e35b97568f330b1440987c3101e1354b384657877a409230bd01503e240ac80c822b0cae40843cc901726fe0edc1de90132b3209c48128259136e1adc30b8689163d195e0f8902b04564274813997d204a0f2480f834b0c3a09fc07c923f26fe00f48099599038a195a84ec1f120560f4c9bf90250782404c84e902083e30f0c810901903e24b94806509da13a65f4cbb479988a603e403680912b4a0a3480e80db270a0a1c0cc8193201a40a4162951f240e1e64955987d038a083c1119018a40f481ccd0c3c1204d61f69bf9012aa1b0ce40d74139831a019c162813925e24c0c3de8015042d04e6007801102710a96044863b204201ac317902b01ba61f47cc80fb01f24094808901908721adc13e825904624a8c15281850fbe40a4415950d2cca409ac3ec62f20560374021823300ee1d8c985951320314e3e09e811530f94ad695a8076a64f09f412c9849271e4c9accfc4cd09b65ccaa38c18f03160614806900f28e24042ccec457034e664c07f599b89f640a299ec43b2679666606e902501f60eec7cc90092055665e0d287470cfa55bc2d7599585d2069414587470669664e80c83c3331e40ac1158231202a66464439012b31f03e480880fb204a40641e183c12056409c35b85b9146a28bc362873526f5620e41288210f2a620acc6c18305022192cc5c089050a4bc26a8c0b3017210e421b843b2042408c81498d71aa24062cc3c4490e8e171c2d6550d82fa06040bf900d201e13aca86598381de069c1a7806b086e022c80c9909330620549788183030a4074cc39028b3134d148135987886e0fb429a94772cdd66160d1813cb3074bbc49484cd330a06040bf9982b30b6424035808b086e03bc432882107ae03bc21b9027330a504ac84c27b04fa09fc80b9909202966161e7953eb3074034a87900eb2ff096480b573780866602b99c13d2019076e0e781db202526de80b9013203209c412c89b683b7076c0eb901703c64064138825907860edc81586132b3226de1188b1a901b506cb9b474f888226dc81441f1ae66405413f806b07ae0f3c813901f0696406c9bf9241202600f41ea81c50446409421c80f113d61d3c403880d201e4bdc3d992ab041e0b1480e81f1067a542c80b5733852218bc10d8023248152d61eb9026a13b0d2c21c80270bf6406407886b72e66187480a829132fe0e6ccc1844f20465d5ca5a909cb30703e4036938501b640340cc9736b2ff) (ReplayFast.packedGroup 6 0x515cc6b47bf822a045c3b48113201e06240438e0d25ba405403493bf017a00bc0148081086a036c9fc90290fb61efc74c90252a6a03ec80890191f320ce411482a90d6a6664810843d2046510430c92f332e5510635986790e821ba29fcc43b08824084ccc9018a77f00a4017808101ba083406d844920494d6604093590e2205029acc117022a3a642f686e89c1b09ec01a82191c194cf601a952ca5bb00d410c52a1ab82408a904c747332e12942d74fbb8012626a706d015128709fc80c48798e865e123fad0191f3216cc21d820d0fea407c1da902b20124d64cbd47f59f32019421d820d268e1fd43b3901d28e2662ccb947f5889601142d9843b041a4d1c72f87630eda1ad4427882b25c64f641ff87390a1214d42be4617810204f2216c185267910ae1148976863713acc7b428390b2203c80f8139204210e44f59411201a133426798f7205104e62dc820d027240a421d818532f6118c81583ff0a1218b429a98d7099a15fa09cc28306b616e4286820d08ae3a6481583e30d6e11a41ff86790a1204e433e8673284e151c809901706365f0431b924d31d10c6e02a86b71d3213e4926952d0402405412b822b03923eea141c5b9034e083422b807307860ed47cc80ff203e4d1c3b4876d0f5e20ac10a809332ce506cc3781ae842b083422b9023212210dc231413988ae01cc0f1821507860ed480f81390122024cb528271085642444a14139834e115c09c4215834e115c039902b004e085409cd967027108568158231004e078c03983b7203e566410a901d333a506a10ac6b70b72083422b8339254e1f643ed87df10f21ebc41586552c2211a430c900d3286424209cc1a708ae3e6407f822f283661bc03f413784560f5481540b5885a0e6a040c215204a083409b90210102405405a843b2052068c0d2819f201a407480782c502723e64cdc92cb045a493c81587690c2d081e9a3901e827304dc81099a10102405410a9025016a10ec81481a5203a068c80682c5033240440cf951f041a16e43fa92dc816b0854812820d0636404405a901d034206740d2900d2a3e40a409c87f9204d04e61418f99026e0f0481040b5842a4094106820705063e6405a831b2022020480a806902fa0a1c05e87af027240340d190290b6e06bc3fac339203104e6040901500d20854812820d016a05f414392f10f7a0b1410b801525b502d610a9025041a04dc8108081202a021c05a900f033606740cf900d203a40a409c84d133410a0e10a9025041a020480a8283010e000c007900f03360674806901d2ce6518a141c31b20220854812820d040e020480a817d050640ac11699b900f640a4143901d03420674806900f2a3e4d44a20876885070c6c8088215204a083409b9021010240541da901f0fea0a1c141901d202e069433e9029268e42442db93f88feb04dc81083b5203e0854812820d01024054034817d2541185e9a384d7876a407a18dc215204a0834040901502fa06540c98197277e4032106c0eb01de6692103c619026e408410a9025040e3e640ed9011076e0f0480f90270b7265d409b9021042a4094040901500d205f410698d7099a0c6c05e886510aa208423183ff0a1214d42ce857f20510c6e04099bd2029083610a9025204642441a6983308c5081e18d8081202a0a1c1068207203a66c4706431b826e408404090150636409c30b901f076a40ac11684d7000666da30bc081202a01a40be8045268e66dc3b182090f222194043800f201e04c40cd900c863704dc8108081202a05f41df83b32056407c116804532ea438209bc215204a020480a806902fa035c06a8439026e40340d0819b0346065480e900f2052404414380870b6e03bc97880bd10ca4bbc3fa882124123e6499e84630d6a185c2679027336a186430e86b320561ce41e5901f008a4244870867d04120c6acdac74d073a08b41a5902b0796407ab1ec045203d185e0409015026e40340d0901d050e05f40cd900f010e08548128195202203bc0d1902900d24cf435a8439017a215497892ef0b6e035c06a86170b05482610a9025087204dc806819b201e021c0be8081202a01a40ca901101de068480e8287017a215497892ef034640a406b80d5267a1ad43ab9027099e482430bc3a10e7218643594137842a409421c8081202a05f430b901101de04dc26d9029034a067c9dfd01d201e547c14382c5010e4b6a3abc3d7079a40ac9df901e826f08548128617202203bc21c8081202a01a40be963d203a06748078087336a1d5ccda8215204a185c808963d203a069481485b7087203bca398f99026e409c04090150506405c1e683a1203e4bbc41284630cfa4242cdac215204a185c808843901de51cc7cc8137204e0204b049014ac7b08548128617202210e407794731f3204dc8138081202a0a1c09c96098c3a65e230bc215204a10e404090150c2e064c0cc81971f32403c814901d01d6136c4564137842a409421c8081202a135409b90110c2e064c0cb8f99201e407407588ac826f0854812817d026e0a963ca87ad27d1085610a9018826f020480a81372c7a66d210ad60920560a947cc81db2022020480a817d045609fc07683d3077a0f248139021203e18741a5948f042a11043e19029101e068c1cf84d52019598e1629662ac130a941ea8f98854b0a948159609203a))))) (q (q (q (ReplayFast.packedGroup 6 0xd410ac2c52f8e405209cc1391f3210d4014802f0102081ecc9829301b504e609c8135040e40ac11a9018840f18c4cd79014827304e40599350827301d405c8435026a080c80681010ec61e449648133099a081c8128d51267a18b480a902b045a03fc09c4207886a040405c8203201a1d8c3c88133099a04d404083b90776409c81584d12052406411a820709061a942d642078ec64b2421a8135027218ec80a4139826a18640988203201a00a404082c525e64074a929016826b080c8068101006e04d41d784cd027240941de8f99042a02e40598133256e081a10ac139204a0ef47cc8203201a0854814818f265e090210ad019027240941de8f9904064034014802f335a09040c0818d20224074a9a941a8273080c8068e0d08ae083418a902902723e6410a80b9031a061c80e900f2032665480b84d7076a407c9a3876d10561e9423283ff2b7642423d2c6b527e9135e7cc820d2056402435b82350ed61f74b1c98ee842b00dc09a83af040604e47cc820d099a40340808133249e1da499e934726a2405480f822d050504e601b8135075e0c5481484e7204e1334101900d0202076c1db9011203e06042dc81330f3620ac42c90190272085218ac20d08ae00dc09a83af09421334101900d00ce3834080856b031e10ec1208f9903b60f0c1e090112056409c28285d50efe620c95c85b50e1624043238a0a848300dc09a83af099a080c8068e0d020204cc120877e826b080c8068e0d020210d4228844b088a40a48119025031e022c106877f088a40941068203201a019c21a84512052063c706844b2046022c432876309a2409c1d983c1203e4d1c7cc413188a604c49278769026a3e6480c99ad268e402426b4283876a40aa103c3b1040d04d6098879b1056076c1de83b707824044812901f204e16e410a82832031001e114842b000e083a098c203201a00dc74c8131030e403c08c811b28b2080c8068101099a04d2098c203201a04040984241a49e000c4a6423d8f4a1fdc3e787a10f7a07241628241041e0a7418a42039c1a040401b8e990226045408b900f010e080c11e8293051a0a4480c901d202e4054cd682e300d24d643dd90210fb640a4a2090232b8210fc96347bb810205041018291202a1eec14690170392383401080c520321f5c108861d205601a4089900f0526407417199ad022a0bd411e8087022e040401a8e9932ee1efc0a787a50f461f3c05e82410882095c81481fd09fa4fc23dfc0210406031414890152032383491f8f9900d266b411e8113201e021c29a87bf0eca1df421e84392046409421585a92c791efe101829302260a34807901d202e0b8c14887be8faf08a440647bb84060a4480a8113201e0a4c80e828d202e0b8c0e48e0d0f751efe80a81c91c1a55ba26bc4d7205508f610180c50226403c014802f03160624adc902884070204101901d0226045c08a8e99102e08f47df86e8847b205c3df88790d661ad474c80810226045408b8203203a4efc811823d005e00a406d80dd201e38340809249066a0ccc16e833720320aa43eb879f2b8240a427e920890f33a640408113022a045c101901d277e408c30c945710f240829dfc6790cfa49243744879847a00bc01480810f7e036c06e92dd202a044c8078e0d087a523c0bf901103b61d347cc4817805e00a404087bf01b60374101901d25ba40540348113201e021c08b81151c1a00dc74c87390e861d1c3749029031619e4811843f0a6e02f43c28855102e161426685ed07da5f041a79020847b4b7480a952d205608f481083c305c366bc7cc423da5ba40543df952d2056080c80e8117022a3a64314823d202e0b8435986c30cfa4064812902304523e640ed998320210b8608a811710f108f601b8113022a045c3df802f0052020406d8e9925ba4054a96902b0c524fe406e8203203a01a480780871c1a040411e92490dd24efc3a39029031602f43d182e10cf2408a9dfc0812cb549263a1965a8f7f4efc3df42e185c257023dfd45d086a4b7480a80690226403c0438e0d0f7d1e0621a845308aa113c81090290f02408a101d2dd202a01a4089900f010e38340c493bf040610d43dfc45308aa113c3c290212052408c40b87818a6e4922101d3bf0226403c0c492dd202a021c08b81151c1a020474c87810c32515c3149021205654b4acc90170f7e19f48149023088214dc10155999c1a072417192f30f771eecab7d2f7048954b611590188f7f19ec33e86a50dd21c44ab795988f0300bc014808101b64efc089900f25ba405408b8115006e4fe43c0952d20451e0601b87bf0fb640849df8113201e021c706818925ba40540348115022e00bc014808101b64fe43c28817069e01a40408e9907da14d4acc86e90cf61e02accc74109fa16ba3dfd3bf0226403c0438e0d03124b7480a8069006e045408b802f0052020406d93f90f0a205c3df87a302023a648149599204614dcae082e3202e19ec37483ed069e408427f97c0ab33403ca96c0690cfa1e063c09016a7f33a649fc9029088210fc810902328835f0433c9958a7f3020474c87db204210e481293f9087a408a9fcd441090e19e434b86e909fa16b23edc4fb2f811efe9df8113201e062496e901500d2021c08b81151c1a00a401780811d321da405e843501b64fe481487bf087210dc810902309f6) (ReplayFast.packedGroup 6 0xce49d6901c862b04dc07d8f99203240ac22486c32036085c12d90150452031480886b30e720f4481383bb078e408480f804528ca40749fa9029337e06142da99a684b70314317821e826f11248158081062a40ac80d9019026e0f547cc827f00d2085c80899ad089202049a8876b0fba0f1c80f804504b6519480e88bb01b61064047817f201d1066224808101b665ac09892d284b70a4c146901d202e096c9bc42418306543209bc4490102090480a8229026e3e6210bc4490102076c07e8f99042e08a418ad01504830a4431795ac842f03f4cd684490482106480b876326160c5480a8291042d10660ed8f9900ee01141e3901e862b01ec04092c910264e1c80682c5203a0a4c19e93cc8483076c7cc80fd08920204048828d322a4e14039900d20420f4481384d526a24dc449499b2842f0204038862f125e556c80b95132025080e03d80810275053e0c29550826b046c814844120420ee480890270b6a28ba08dd0111f3204d408d9018826b04d4098c093004e408c815843d329d046e08d80b3017202040388073202a4084b148229087a40748119351275a1d1c3b4833702620cd43d7951f201e0b740d785b1029d04d68088f99203204d480a8203042d08f63d687673135085e80e83391f32046c05980bb2446259c81590130c5e6124110997e840740447cc8135202a10d4040811b1d321d1c10185ad042e595c811843d204218ec94b821a842f02043a3811b2a3e403c0a782dd0669080e0409220826b046c05980b901760204b14901d0e8e4eb419a833705ba04d4a8f900f029e16c4a4981af27ea1ebc30c8fb4829f1d1c05c84350b5a59bc26685352586225209ac747086a020474c82e70262408c21e9021313216b4b3784f309f2150c37486710e6d04c6c4c965682370a4414990152c52407203dce99006e01ec8108135201e046408d8131086a110421e84392052408c812854907fa19e4374874108ea595a098c13104824042098c4d7042e08f4814831503b63e64098880f0eda4d42098c07b204204c480a823d2052406426b81db1f32473430e902b0c32080c8068e0d00ce053c10b831532ea4f740c6901d27ea1afc22a8135201e00dc494839b20460d2c2a483fd203e1064cb244d782624054120901103b60b82120c21732ea08f48148315029e080c8068e0d020206043bf42178482053c098901504064034706810105260a3480e9017031a0b149b9414f848201ec8108203201a135481384cd047a40a40a78181031a404426b901c829f65d4101900d0262405410b8583203a01ec81084d5204e019c70692f10ece16143a79019045208ac0a7474f8262405409a900f040640340338e0d006a586480b92692a16095c19b92a520311616104861d26a2053a10bc583203a01ec8108203201a135481384cd0262405411e9029005200bc0409975330e135ca0d82172c1203fa2c1c203201a04c480a8e0d02020b14cba92da842f080c8068e0d00ce4bc43de92ef0262405403d82172041135e22a87472aa90c662268926862b00a4017808101ba083406d8447204908f680c8203201a063c03d902109b6383408099ad32ea1dfa0a7d9791f3104d6101900d030e021c03d902100ce383480c99ad062a1e144078135089e11548119029069e136c1cd4135a03266b4101900d030e38340438067062a1e1442c877d25ee04c480a813520360b1480e814f028a047401b8021005200bc0408e99063240a426b9017047a04c480a81c900f64084101900d09b6061c706803701023a6439c85850b0614d429b902307fa19cc12282dd06560cf480887370b6e104c81244d780f64084101900d1d3202040a2811d2032053c09a8131202a0b1480e83192052136ccd681871c1a021c03383150f0a21643be879f0202135c39c85850a6e66ca26bc081066a19f416e92a0863300bc0148037004200d43a3959f066a5e34b6b920905e50c56101900d0262405409a82c5203a40640a7814500f6408401b8021005200bc0408441087a40a481187470cfa08f619a978d2cb504d680c814f0262405403d902104064034014802f010204d480e823d086a10e43a780db2a6a3e644499010847b406409a901d335a04c480a8203201a061c043807b2042019c7068101005200bc04087852606203c26684db09aa40a4813845528361d1ccc395550eae03fa09ac14f335a04c480a8203201a061c043807b2042019c7068029005e020411e877d0f0622b409a877b0fee133426d84d5202e40a4813878101b619f4811834f07da14d4bac85a70e72172418c8339202108f603d902104064034014802f010210d421c80db204a03eca9a8f992c5240420a7d9ad026240541018145023a40340c3807b20423834080808101b20a4c146901d202e0b8c11e8135029e110421c85352052409435685af262212849834241b35a406210bd403042d08563a39758840f18bc81541358406403404381870202383403392c482630a4496e407b840e3e6409a86190262080c8068e0d042a4054162901d203601ec0578181030e4044807833d2a16405c80c81c90452084409cd2c9337501ee10a90152032081c7cc8139026a186470699ad0452258c03d42158c7604d2103c1310406403401a8207042a4072103c135005200bc04083ab040d04e61208139203909060988203201a)) (q (ReplayFast.packedGroup 6 0x74426b83970ec64b2410789672029083e162820e89af04c406280131f3208a4cd443978262037400980771f310c66101900d203a004c7cc822f33464054162891a862b172418c428380263e64117813101ba01da09cc769268d04de28985151b6504c609c9021072e04c4806818d203a061c807808f00e6063ca0d90288263185c09c9021075a161480e8397027240840398131201a061c0c7900f2052023ca0d4131899a04dc81281310272408426b9015203266b40098f9909de13ec81390290b661fd418a9023104a118c141953e8b0b0e5c09c9021031a06443c143978b0a405c048813102724084039901909ae405413f80131f3266b40328081072e4bc4045902308965a3a2c2c1312032135c80a827f00263e64cd6806501124bc41cbc0131f32406426b83152029051e0229980826f04c409c902100e6406426b901504fe004c7cc99ad00ca02042228137004e036c146901701120e5c9788767028d0e5e09c902100e611140408137004e036c149901d032206248149969201d0cee0c0901082630cec098902486770cec814901909ae405413f99ad00263e64114820304b6407409c902100e610dc8118093283504c619d90292032135c80a827f335a004c7cc82290406096c80e8139204201cc098941a8677406426b901504fe66b40098f990452080c12d901d027240840398081087610fc812902305264b820a3d47b32f904e60a380b90271051e0a3902500263e6480c99ad09ae405413f82290e9a187409b4139828e409480c84d7202a09fc0098f99045266b409b861d0ea6408c33e901702724bca0a3c3972032135c80a827f00263e6411499ad0102161421c874d0c3218748158147202e024414680db00de403419d88b70cad0cee0c686bf2039051e26b901500263e6480c822904fe10e4cd6874d0c3a40ac30c83970b0a072419d901d052619c435f900d2872023c049900f20460d3c18a87cd102a09140a383ec8d7f3a640c3818f0302403c814901127ea1afc0b287368ce3135c80a80890872004c7cc901904fe08a4cd6865780ca4d3219dc4d7202a0724044843900263e6480c827f045266b4032807b0102195c97893dd0f7a133419d820e8caf0634a2e900c89af0a4426b4583808608bc03b87632616544a26bc4d7204a01c409b8081004e4c4a26bc0710102160c815802701b61a9c26b45838c5e195c81090190102086c2c195ac8caf18c404084532b5918d602293c486770b14b9941f3844a0714021998103e61edc3b542138426076e02192b4816b004c9a88f988027406400987a50c32195c81080b52056009c036807b0102076c81284490792036c80f8291051a0a4c1a59015202e40741e9822b25e6409c3e18799101e4034a06839e83b7004c3d286190cae408405a902b004e01b404084390d6e1eec14880db089e19c48118825069e62ca009c0b52056031480c87bf202a004c118996e80271e943df90150c7218d405a902b203203ec8128657204210e430c80811d32004c806875732f6209497783a1099a4e3a009c7a50f7e405407d90252032037430c8657204202d481581db202242740c0843900d60cec402886500260e7219dc6b70faa0cec15447bf8cae408405a902b01f6409421c901901ba1e9430c81db202254b413f87bf04191e9632b9021016a40ac0ed9011319a405430e87a501ba03eca969019204a083413f84390f7f1d5cb03948e8f4b63343d290190f77405432b80b52056009c03680810f76036c224858520491eee05a902b0456195c810861d03b640441468293202e40749799259254d1e9632b9021016a40acc6690150c3a009c036807b0102406435b822b204a11241e480db203e0a341499017203a0f4c97990270f861e64407900d281a59c23c0c057247d195e05a902b2032195c80982310f49195e3c080b52056406432b80c52ab6405411587a5b31e195a3c1d99b20191e0605a902b2032195c07d90250d6e66b4013806d00f6186431d901504fe08ac3c187d90fbe1ef4415821103860714809805500760d4c1ad8781203d1e0e80c80b5205618ec80a822b0cae03ec81286b703b64044953999d2039195e80c8453016a40ac01381db202201b404080db04f60a441468293202a405c80e822b03921e0c30c82110f7a1f6495386b70cad1e0e0ed9011052640740c1828d202e022480c80b520560a4480a822b00d209eccd683bd204a1adc95387d90faa1ef44328813086e10ec16290232052650c8064781aeae408a106c27f08721874cbd882525de1ef4a0240b58f024064c8483d5204a08340ed901104064034a5a84390302135405a80131fd9185e03d86168f030f0c810475783b6404403d85b70b72662481440b58302135405a474f88724ef2338c1db202210e42278455204640a4cc185b732f640aa2c2d021202a09fc035820d086a01ec040844f08aa408c814808b069e51c497892ef333e0e6a2c1c44f20461154814808b00d6083421a81cf03ae404c80b827d28e21e0c3e7951289af406435b99ad0436073c0eb90131a02405a20cc4511d3240141d79297043907660ec821a862b08a4cd6876726a10a0ecbd828284b740340c687c0842f179c30a4137862a40ac31690210c3204dc07d8f992032406c10b825b202a08a413f9011335a62ec8e687af017266fc0d49029066e) (q (ReplayFast.packedGroup 6 0x1b4c5c52cd81ce4b32981c5672e0d4b76286964ea5b703a4a4352d3803e5e9a73ac6f31ce90fbe2ad83ee813f027cb5552c78cfe114cb4752c583f607fc0e891168f3315243cc528580be4a12961c0e1035523de0c388f6a56715842eb4fb184ba3ec2958c05f007654bc100838329c14aae021823333014a860ce9524a52f157c29685cea5170e1c214526f87aa0f3caff525d851e087a92cc36d0a2a64c2924c5bb0a72115c1f29954a47b5b4c38e52238bb632e432096e70fbd4826346944ea327569c36f949ca323060495951378bb6178cbe1512d8bee19ba861c1b9068d427638190c2a1231a243349936a0b74974b0d49578d1a138413c48378e12576c7f1829112cd137e24686f70a2a1c6cc648899112e2284417883710c6255c6fe84df135616ec0268181024a03bc3c593a2a0a30f8c9e783e0a0831994ac5502badb25b6a814d53d0e31409e2b1926ea04b158cb0650238abe5292810c5db2fe5407e2248130a03b0db4b8796e70bf9406e2b09722a0331aac06d859f318937fe6ff83f901b6405e2ce93548573045415c5015890214ca809c5e7070e5322808c5db2db650c49ae500f8cfe403614686b29103220435c50058aca13127f8c507021660fa7f7d549286218927f6c21f051e0bb27dfc25303c13ed629694e49d330bf451d42178d06085a5fcc2f917f1393624e94a69c5f221443a97f29c1b10e423246c180960dccc7580988bdf1b1c39e45878a26586a270c1fb03fe1a349a1446d8be64fea218ce2f02ee05ec74c8e0d09c210c4377810d31b2121407f443189c21bbc3988e991c1a0a4c3a38e2f02ee05ec08684550b0e11b4ac3965730d610c2236c08f034a096cbac846d0a9258d22c3c4e10dde1cc474c8e0d05261d1c717817702f6043422a85872eb21524a0c812d2a5e008cc5292688b0f138439882930e8e38bc0bb817b08aa161cb2b93172831161e3778731021a1d1c0d2829308aa161c94c82e91c9a5062270ce991c1a0a4c0d287471c5e05dc0bd810d011e115419a815905ce16bcb3786c10e6e1c442f784e10dd13e6617c8b5e9b3f367c6704e998e8e38bc0bb817b1f323ed431f83031d313ed6717856b0dd6122c8bd86c09f331d1c0d282931f323ed49884f999c5e583c3608747034a0a4c22a8f990b5e3ed60ac83349f3301cc038871130622ed274cc90d065e244a360d4e327e917be2f7946b00a61b0407f44e189c2120c2eb4e67887251ca72dc18103553936b7783fc9c5f15742b1966e9c1b1d1c0d282932836023c199817712be15749884db3b15a168ca554d9d8c5e63326a8c3873239350e7f884031fdd34f604a825d209934060c0962698cb355438d4c1d8cd259ea41fc517107a20fc40287ad073602e405981aa895711042da84cf073612ac28b4aad8a120f6c543c44307f908f611e861e94174fa495893d689b3041426c4963887e54c24a6d981087257d24a1c17700b205d2497c05f00b605e2493d4811251248e032822904fe4b4a48dc68d27fd22de33f8277089e5722456cde31ccd224e2c6935490f300e41468254902f1a3469e481388ba1ae2406c8690fc64a2c2ff47f78d1a1b123fac69b281d1f7e1b685fc8faf0eb4aed47cd8d2609e23e0cc5b1896117460e47bf9cb62b223ddc093089a551205ac0b520b6410412c90508f6f11d491e47a59c5e15c472647838f062bc4566850f15b51e660cf97ee8f071e0cc038ac48f071454b56475785f22a223a9c6410bb657da3a6c38527f91afe248981c8ce364cc54846578f16049a30ec68304a6564ca134617820e4f4a2c2c5112e1d135e181921a883333bc17c8c64872f1b5439b433b85f631e2170d4bd05c260ea18cc4550b590b8689597a8850706cc0b281410239096e0d285ac84371a1c126867e840f0fd4a1542038d2655e209ac43b03222192098c2932a8d046e6a18aad06160c3c54340b5816a464c1309136816b099412e912c810303bca1d407b80ba4642008c6b3089e19fa003c011202a4aac003401385d249a494c855d1b3900464a18007840604c406e80131f32001c00880812a6a10ec03d9029202a096c491901a802340640098f990452004480a4081800e004c09880ff040640342418134802340640098f990022625203dc07b204210ec814863b083101ee101900d0262004c21c8441204a54d408d90288023073c09880c500263e6410d9019046a081a003c0070022405403d80131f32221ccd5407b8406403403d833b026201ec05a87632616080c8068187201e001c00890152032037406280131f320204170901705066642170c1b92a150a0e0e3932680f7001c008901500f604c406e80131f32019418c92d280f701ec0408e990112022c04390172046403c0eb82e924d24a6434385450e6d00460038203201a004c7cc8011066e0a0c3b482e10f5e40440c0995e85070a0c05a42e1867a406a008c0070406403400882e1031e4eb481440b58262037405a42e1850604c406e80130cae3e62141c01305c10046044808732d9001e80c813101ba004c7cc80650406403480e818d00224bc43de88650ec60a0c80a82c5000d0a0e0098f9905060c660219013039e04c406282188507080c806901d031a004c7cc80650262037400888650ec603144b382832025004680e8203201a04c406280890006004480b83192026) (ReplayFast.packedGroup 6 0x222e00e951f27ca00ea2f9c6e90a4f00742f9448b8ab64eba1c0c51324bd0306a9d881280e7222c40940718d0a48c4a53406f8b161742036ce3b02f500ae1c090048053350c7cf401d803a00a401585272a6e15acc5b863f2b3e233445d891322f65fe4bed86ff11fe241481588f8803b00ac00e802900e201bc03688c711d222ec8bd8fc700e6030426a909f1f5a07ac11988f90cd642d2060c029005645ec7e388bb01820074038806d1faa57a489182330cd6462a039c01d005201cc038806d223e3f440f5823311f219ac8be40c1ab8600a2015c029091615acc6180c0803b00a400e802b03fe236cbed80c091b700a4015801d03fe58240fc476186960dca014c0291175034e16b92f4805b100429c402985ae58e43b080290e661cd447988db01a600b44ac95dd118e238c48685150ad2157446e83fd11da123c4b583430606233490b94b31132225c2ec882f0fd24ca4bd7836d1f8e23e432f962a92d723b447981a726be233428a9217113222844178863265241842e042b38566223a469c51324c100a601496390ec25774060485f84463a0a014d63911e6236c94881a70052234c4ac896b2f7626144cc856b0a2a63242de86f510be264444d869d0e3a194c4ca496b834e23cc4c5856b130a26644b5899a9317069c47994b9130a26644cd898b0de615bcc644959ac720302469d6390182234c01488db2522069cb1c88f3121a238c48986f92f7a6322469c0292522069cb1c88f30dfe1ce448688e3319215ac4ac856f297223b2014d291034e58e44798029121a238c489896b0ad625642b788cd11da1274469496b8de66322067c2090c925942014c90d11b64a440d3963913460cf44b580c111e6145406980cf00e601c40368029003a00ac38798c70e924a642b598c90b7a1b2442e885f296220bc44d811f09621c740bc83670c7e089c1ee947d084a1cda4d1c07100da268c507529191b658e447980cf0052007406097e9025a0b5c48688e3119a4b749488913318e5e2494c49a3803a00acaf081f892d7268c4b548d380e601bc28594b90e22234c3af88fea523485c44c884700e601bc0ba81452ace23b48e1849d11a61d7c94888ff0ad65892945c68f2515578600e802b28fa5782a65c563299558f6377855f29b958e616b88db037a0d1c46d54cd8aae538a855c559299939a611290aa8a5b39a429686df2cd158a629497deac4f4b243b1842aac3310e41cd56118a6a0ff2b07c53502954356348944ea1974354865560d8a26416a3e6c0ab0f99582634894eaac0f02bc9a452b7a56e23daafbc185035527c64f890c0abeb1304c3555db8e121caaae1c5290a620302ae0c64d2b731be481455a78bb65f22acfc5912a6d44de2f09136ab3308bc7ea50c9a1aa4322ac3c5db0c8217f24a8c55f12a155e60dc9866aadf094c179555d80c25f32a5fc687297e5302aadc6e905d65572aa9c6e50dc21b9cae1863ca93f0e1ca4f51198cd64462309c66b0e4e1b7430955518ace132a700c6dd0dbe14bc700554f989a1d7c5ef55478bd6073c30855458a2a2f122dfc403111116862d085beaa7f023cb5d51ab8e66173a831d1ab20c603c482951ab81c603948d5553d85f22fba81ec259207954d6203804b06961d3cca38374a06f02140459036a77f151c2268360a6431e4c3fe8374a3db1bdc9df409b886e100c2319321013547ae34693b4a3d3157c26550dba42a132286ad0d509b613448f450d5a3d613548f650cfa1b6433c21f90d4a1b7110421e90daaa6312bc2554377895e01341bb552d8dd2547e25284a30075543634987b69bbf144428a8b969baf375cc1a8ddea96b19ac9cd54ad8bae06642e754a58bce1aa48075097897a425aa49d37b090260da9dbc7490ba2407c2e74fbd889e086a732c05b03fd391e3218fbd276d38167028e651c8e143c713548f9cba38fc2b88e70a91766c4099548780ee4b4c0208006a90309349c9520781e2481aa39d2832916517aa38c0912d214d5e0439356a8d7134447b4ff981d208d47fc947a9c6b38d4730545d86420bb2a2cc1e903d62f52a20c0570729422624e8504a10b001c842825d211124ce0a2806d01f224cc2ae9441012604c2499c55d2882065c2a8829302621d1c49981bd0665510606683f928361542a1dc17302f61574c465437a4a223da5a3c08904fa4bc25a1cb47169a14545a15431a8220114ca450c7899e13448635427889e571a39fc6fb0ade1cfa35ec45d0d79503e28a927ca81b1bd432587189fc7197c7f15405a27646b4111916aa8070e1c10b53ff889e0ff2198c29306614ff613f80f1327208a47fc4e4f9c9e5c5a9fdc49529dd4fe671c95489abb356428a8d5ca7e309c41108226a5fb0a1c142915299ff33fc97e53d3822a4b929e7c30f26314f361879280a78b32f417c8d76a77f1be43798d269cb3378c72c52c382fe4b0a80fc0fd203d40463209010a16305fc85853bd808a08f29d6c1a5330d083e143820e841b08ac10653a381de59929b9c089320d40260749008a6b30664a1b534d8452553a99ec43d2aa507c620081f0a50710e4a084c7184d64a0a345c25718e111ee345847aa65f037cc7d52d3807e63b2907c443241d27ce26789f2806700cc9694e758e2a39d2993c68d04f14c4e2ac94aca6171a0ca135035810a40d24efc08d13bd057e0cd815ea60f)))) (q (q (ReplayFast.packedGroup 6 0x38063358e0086af0d5c84b535981fa4d6281bc087206d4f7603593dca6f7512c9bd428382da0a0a491c0e91245004e0ce8012af2f1154ccb56d98c9e5b623c4c04b0f11597e0c5965ea7df01049f748378cba20da6ffc49d1bfd40ae327902aaf2b0114493461d81221872bc6c0ed331902060c28080842708941094ff781da3fdabc2c27d32e148c629292309fb303d47ec54138872504abb2c18532515d8e11491cca2bb1a0c8ae5215af2648525ecc30117b15d3e545851115195cd60308394ae6726640ba572999660be46b75723961a194cb5a4c7d85f60c0463e5705a6fe0d1a587cb0f2f3d54f6a9e8bc505f631d2a9ec3012a7956bead797652e9d56de6cd86431b292d7e5af86511b2956c655482fd14d114fe1b3853e9b9f49f4a6a93a72acd32466e797051921373e17b95b69a9f373c17e8cc8991b56c46a782f919195c76c108aeaab3b030cace57198a4a52ba6dfca350ca22bda5c7ce1b0ca22e3a2aac49d0aa9345659985151659344e6898dbf1a29344e28a85131a2534ce69985151a310e463478390ae2f14542888cba969734dc3288b4a8aab0eb438897b90aa938c671884b0ae1f1bdc37c8d20ae0f5f1c3eb56e784fe6302aa9c385086538d61c6805f099538b67168e349c7b332428a8cae9b7f144468f4c0f9b7e145471e415b82b6303c2a886e72255303e0ad8552860b303c18250c38db6554a71bc64315a936ce8618db28be35c742f84c698df231a23d2c7a50ade38da712ce250a2a398aa80d72919614c262b394c498bf4c24a804bd797ae0bec17c8bbc97af2f5c1808c5ea98b1c441d68521092a3fc4a6256e1a02e1274c329734adaf34d428a8d1cad4b06940d08502979b5a9463d82fb17992f0606280c303720cd41a2468bb2ae1a2cb8c8bc0ada70db46d847d78e221f5ab5ad6b5060263e2b5dcc6b05f233d2b5acbd105f631f2b56cbe505f633d2b55d32919895a9617c830117e95a4658d830116695a3e0859984ace70434aba5625a8021aac1fe4e21814a10ba5b7cb6f2c492e365c6864b1c4159a602d805f02f55896bcb962496df0bf45b786530c96376a711ce231595599699185d709064d2ab2cc683317d593e38d8899105e1f8cb7082c0971b2e343238b8eac4b2cdc3238b3896e300e4b124b6f96de2dc2b1cc63f2bd1393e3488e4e96df191c5b74f999f322ce2b12c037004a4a7434896249bbf031406c84889713377c5c4562b8c7e4c2a93cd279091137b628a85111bd95896013863f1a8649843075609af8260f266fc6992b8d316662c830119bd57a61c5930aabcf18fcb3d55e19ace144c6b54dbf9c2e144c7044137826e36fc2888db6a9d31b94af04391872253a4c9655e1afca1842aeec347004e18fcae1c7f708ff407c1a043ef87de16b2237c47f08de036aad8c2f705fa31eaad7c2fd2e9d56965758515158d567e1be9060a4bf155c39b41fd807200940fe4e6d8ae2497a725d59f1cd938d671a8e4a9cdb2ec43258e6c989f19443258c4f19a5567e3218651176d56760d9855d02a6567280bc49d202d2c9e3df864b0c8628c2586cb2705f20c045864b27964e0bec58445ab8186031c2d5559381865f82029c38d07c6014c265557f88e6121406d54cfa99e22baab4c3671bf9383e2a687330dd117c62f88e0e97132e1c2898b88aa7f1cc4362553b8b5a54de0cf85529ccb09cc7328274aa5b0084053943aaa4b6484263551f8de615bc92f54e194ba144452f54bf95ba52ce2888ace9baf069406d45898c9a162226fc57109bd16262c48dd6a9632bbc2898ad8a95f16449704d9999b21ac617c8d988b130bf4a8243f98b120fe42a646af8d621abc06d54ab8ae2144cc3d54a99cba194c5d1548d860617baa3fc687049a612c9fdc6a70d52427cc2880da920b15a4482451f8a3e4feaa38c55d29d914fe2b4853ea83b1a9ca0dc6a901b534060218d00a0b726543624ffd8dde159ca7149138a26244a7d0c1950281165e110867e805300a47fe8401080e3e820bcc93b224101b603681788b2b16542cb832320b54f960ac94bea1b70674bcc4db38d4236ca00ec01d21b54ede00e9470a6cf0074a9f535f803a62ba981c01d2a594b8600e93b6a50b007494252c7803a4b1a727c01d1c9d37fe00e8dfea03f007480f52a1803a4a8280cc01d20314ac600e92b088db0074236461d803a18723ddc01d0f754b7600e95ae8feb00743fa4db3803a36ca948c01d25c101ee00e807aa45f00749174131803a04c293fc01d3005498600e94ae942700745095231803a55a2910c01d29c1485e00e9914a42b0074bd25121803a62b288fc01d224142d600e94aa893f007424f4fc1803a3f0284fc01d2839418600e9876a0b70074ad84fd5803a4d9a7e3c01d2f193e7e00e97949c7700749814d43803a564a4edc01d2b49268e00e952493370074a464999803a52a24cac01d28fd264600e941a81b7007406d498b803a488201dc01d0075261600e921492d7100492f49598ac6538a489c56d20b524362ed8701304d241600e80ab2a0e57fc8e8912102f123fe36687de91f31a4c99248f386da5344476c88310251b261b692590d8e1b24abf85fc91d35d2cb5a48e383d61914af3453f815647440bc83e50a7d23762b4965884ef1a4c055827691b700d493f48cd849a5d8c10d48c793b660ea45dc455272d) (q (ReplayFast.packedGroup 6 0x26a40608418935334146848d0b0a2a4ca21c7c31117ae0e3cb3d871505a63674c568b0e871f085c3bf89a92c4a094ca268321071e0dfc24f49a98622532c60e89a92bce0e4caf3931d112e38e4188821729961dfc2f3944d0d062dec7f1838f06fe127c18195492c2e34c42b78d2a935331ac1808be487275b5c69a8d110707030438e431187065a4ca6583110df2579c38c8c1d07263e6417c89a896b3094c7e0438386220e0c5864b53913220bcc4b98b7018233021c1c77f2bce1be460e94cb0e32085c1b385e7289a0c445bd838316a659dc180839396722cac0608b328707159c1c9838320c200ec26081552f552d4e44c882f16ee2d4cc17830101822c625a9c899105e625c0608b3893532d640608b528eff1bb43418ff48af737f46bd44a1878e5bb2188d8192066304460e8cbb30ba4bac34885e7042e22dcb49944d2cf6388c18882f90a1a1bb46ba845f9a860ed4250431185f21be44b988970fd238e444f875b042e179ca2682ab2bce35746ba80c11fc6350c2668d7f1352364489a8d8b020210d410496db2ca25dc4166857b0622117c3bf52ebabce1be438b9033183a3044c2e821706ce5a4c65d92eb2cdb0be444c882f2cda03046ad93291ab159b66bf93291ad54bae37c8717113220bc1b382f91b0a4ca46b750339bd230427f0c2f91ae937fec528dff049209ca665c2f917e1304660e94cb042e0d9c3418cbb2bce1bb46658ff51821332e180967698231be438b8301113220bc6658fe1018260846084fe198564ca46204ccb9fc23092660d6ab196532ee65d871505a659ec6ce98ac99771a0c37c95e70dda613465d8c1d289e32cc64b8cad018225ca65dc6830dda613410b85e7289a59ecaf38c1d1982143428a8511199a32ec7f183c7076a332c8198cd12cda12846a188b716f60cee19d8bcaa0671a0c376984d0df25b94819856b18f240a4b4992ea998312a460e86830dda613410b83670df2579c38b8899105e4ca47fa8cc5316e030466057bb8b365eeaaf7c2d72bdd62de64b9329193546b689d8feb045e46b2b84d4e50b5d3396659927d19891286250870f19ca5c22c57c19f01b52dee15a98ae96ef2ddc9948b7ab167145457958afacf636747df4c578ebe315ac56d67b042e0f3c507589f8aae153ac4ac36d1869620e3af8bdab0ef283c8d783d7079e5392c37c6510c9a2eea8adc22d22b55f5e06197d6916f092c45b44339faa10ca613c515184d02d60488027011a02d2982c62f2609619e7ea83e0922b4c8c1f040b5816a089c48a4ba7974e294ac24c6890cd24ed2c23d44d16d95e3e1e784329c4f030cbc74d8f80ae4904c784d7dabd63f441118fdc98b72c4458f8813163110261f2840898a7316c3278c529ae3363c6b8850f1af92db635686ab01b52dae5c88e1d0c9e389a5b2cb6d16ca2dac3648b669b1b53fca7c90209ac736346b18d950d9235ba6c1c2091b0560f60d38346b06f60dc5485267b19605040ca83448927124c9335023af92408a6f9c98b0bad37be6f78df2ae235c4470e58378a262a32c1ac683043a3674aa358198716085a5d3d81914952e265c48ba7173a143c5c84def8a1e37ba814c29f205160ce0399588950f11d45434e159c2a0db46f956e18e220eb4b705831893a5c22be4d84720a15896b12835528010e361c690aa90f3149c43c803aabc3176c31255b7af9210a229cc5392422123c7014d75abc2144428a8d749b27364cadb52258d0a4892c13c56907ea627c6ff5821a6523052c0ecabf159e1b245794f9d9126036a199c2ed1f3a0ccac0ad46702e9601e22a85aeab8715949d7542b878e175a995d32b061e0c2c6a2532b99d20c2467c4e6386f61a141f9847532a9128e0ac855d09460fec2a94e5794ee29d45408a7f14e629f49118a7a90f321e472b4e49818a031c35947a58f4a39221d1c35b0746403a72acb0315fe641457c4a0d8c822c0a4fad58f0fe927be9958e5493d327bc4f48a0d0a1e27d272ccddf07b5395e1f9942a9b47368c2a747a58f4a395c2b68e449c931e947314de3af461c6a456cde3115a39642b68e48ab3314141df850aa8775e8c38c5135ab8e403a891d43b068911fe23f83469fbf570c1a34e2b8a6e38aa7e4d1231fbe3f241149134a247456cacc9122b00709fcc0155c3a23a570a95fc0e1257d600e0748229269f0aa49a78076a9df010401f8006a927039c0d752ff888e17420d8cfb703623e6a90ec68f28a938be06c92fe866b069412d80d9066936de07e848899df38bc40944cb8abe132ca778481302a524ca56921c99d736ac1b68db691ff33ac6778cf10d9233a2037c55700dd12d647f84b4afdf1444474401d83ee007229fd27d2652047c29f57e5892a4012b83c65f2e0d5f8664197df85f23512b7cd6f9191137a634898529bcb37a42898de4af9b03ac9a45717ae2e32a42898cacaf93635c1ed57c386ce047caa857bd953a145455157b994ba145453157a180be59825ecd7a117b2318274cc2ff1d315ea657697a788ba2ae2bd2c66f23c14986095812924c15e7e1048c8eadcf08a4b7357998452469abc1c301149952be2b194aeaecb03bcbc157198282543cc6798da8f13037c3c454af8e1e5c62a25c70f295d05e619081788d931454364502b8df640aa7d8c0df1f61504e0779412a12f03bcbb24e6781ce399a3ebc65f0fad) (ReplayFast.packedGroup 6 0x67c34d87f508de3882612c24d29423ef4a8a909e87df0fd43428497282a0e1498998d3033e0fba611d875294d307612686a90665306691586f9150930462b888c297e748acb0f86f92dad2e06a7f93f910cd2dfe32686430ca22e0434a8b7e979f0ad45e74bef8ca62d6a5f4c6f72fdd2f966688cb70d92329a5efd6db099e4d725eed68514752f5660e9840872714ac2af833d034a175c1c984712ef65c2219dcbf306752f463229020979f17d47df4b0d84522c322c1c6830b052f2e37795c2805712640154bbf9c0244625dec6432b652cde2b197329667155c2eb442d81de10b2445cc2711152c3621c91cc8b070364a5244d781d2160a16fc2df09ae44c43ab8321064a2c345998b6c961b0c8c5864b338372629405087352aea05ec086988c961b157434398a50e6e55c436a901889af0c4416f84d70e2a1a943ab832105ae2c3492e866f235d1d5e38a8cde89af1a5c16f44cb85ae47c216fc31109960b7c069893f166e193432896531f321a1c38a944f19be1a5459384d685bf1d5c59982df01a6132cb298b231673359417c8d910d9235ca599c75705be132c18896530d611d5e2658b230ead251628988c28eaf0b7c4a28b3716661d5a59bc94505be0c4417c8a9287f3257c2b183f91f392cce98e8899096a0be45454b2b85ae3d72589d31d113212d4c3f4b099d263d341178f1292d3086c7de83fc928b594c26544b590d212d249fce4b0d2a16b6c37893e85bf0b7c53644dfa25616b216fc94506221c5416f86430ca2541434a8b3685bf034c2658b09164632744b48687263a226442383372ca6325c63984df193237fc64d95670ade0b7cb0b4b0989961a1c0698b13128a513c5844b238dde2c7e2b394dc96134c7444f875b1612204c5314b1389966354b29868d314a1c5466f8e2f13b660aa588d65318e52c2666686c9196525161888a6490770db46aa88e88a7732841b68cb089970c44265883b0a7524fe7388653176120ee41d86950e2a0c04a82483b8d2a1afe35f864d30851afe58d865318a114ee29d80d309961afc591883b06022cac5998b0d1ffa4c2459c8b2f127e11744698b3090772c645888b0d26123ff449f8b15163e2c5c289845d2a3d1afe18880d30a7620ec37786bf28b22514bff8bcf0602227c653875b0bba159ca718ce2928b31345f48c1f17aa1be438c889911423ff440698b510c6317408f83672aa242ac28685211876230a35fc0d30a761afc1808a5b263a0c0444f875b14c617747fe8a688d7f0c44069853b10764c7444c86f30d7e2f0c60b82f903d62034c5a938b17da047c1b386cd2156646460a86e731151afe18884cb01a614ec41d931d112e38e435f894517ae4c2458482f9147d2c265e393cf177d251618884cb01a614ec41d931d0d7e228443187151ffa0b5c9848ba7127e30c42d288c3227a07ac5e8493f8ace125cace81591b451afe98e88990fc621a42d08bcb17be1814b798bf306ce047caa890ab3232148461e86e70d7e30ca41dd6912ff620ec5de8c1890774c7444f875b149a56142ee83011ffa335229dc0d3062214ec591931d2d222264584830116562ccc3648b2c8a77034c188853b2ff624fcc08883b0d925ffa49fcc4d183e1b24617453b8622034c2658b130a760c0449f86952f66328a49fc3010de64c7444c889f0eb621a45f28cad0d2a32cc2eec29f0d7914ee188931d1132228443188690de61c5429d81a705ae656c5218be5184a2f14ac481eb1856198c89f453ba63a22644508863108e20bc43486f30a762f945e18c17128224fc17c81eb271614545f6880d0bba177c08f81230242470c00d8c150f46373a29dd31d112e38e444c884710d21bcc6128bc517ba251c4a282f903d64e2c5f7880d0c0a1b342ee85df023e01348e18c230ade629c29d83132f6d2f9692c836d0b421812589d5a5149a2ef41808cc92cf21a5466a4b0990d22c445848b13096b0db425a4bcf8e320c046374bbd8602327a59ec7153055132e188871517ca132c7fe8bb289972f9418884cb167a1bbc591931d2d22227c2b3875b177a0c0459b8b2b16664c5413186bd29c62ce25decffd18b52cf61888b3d17ca4c7444f88770dde0c4438a82d7176e159c6088bbd03d22f3a608c71503d62f3e89f94e30cdd2ef65e7902117792edebc18a64967b5feca2c931518b1132e1888c1109962ec45db8b3d2e624c52265c31118222f9438a82d715f6516489f8c290cde14341a0925d141e61dc1e784ca985314ac89d4c118e2a57ba5f2c3111822313cb48864317c9304606997a3062232ec9148c111852168468285151a2a0c045894c298c0a53fca808e25263a2264180880d095e30a2682c5a103d207acaa24cbb99762c8c38a84d719bf0b5c1a04cc1a4ba0d1265dc71505ae0d0492e9405235e0f5c50740d38e2a034a635c21f051e0d02623cf610e6d309e04780930aa1307618094e0982338f41808c27188d2f9658e8301166d2deebae8cb08137039404d4b77a5fe175a5a9c2f7190526a62f3868319be19fa45bc6e324c264623aec567004204ac036445f85f210661808a3e87270f2ca15431186220e3e341944e86230c44af386ed0d0659eca2682170bce0d9ca65877f071e5a4c45b8c1d072610643ae850d08be344a3aec71d2cda2d4a20ccd191a661d746964393ad760e4c98e8899105e))) (q (ReplayFast.packedGroup 6 0x50745d997a486c30d0c0adc71500e20b6419d85b10d0a15a42fb836123c211d40ad92bd2f1d056e0fd913b22123fac8d68b291a0261c40ad90c086870cec03895090e2a17dc301834306c20b642b4888b1ec24eba445c1bb036a5074337460388ea0cea1a1c3610e2a01c416c833b0d0a15a462383cb068602a43db43438c060cec73195090d0a15a41e583d70f6e0d0ccaa83f10b42122c44590db2835222e2fb81fb0e2a01c416c97e7006a4b3c41dca0f161d1b2e10081d12761180e19d852508ea01c4731871505aa16c4342856907fe174c39b831b287a3d6c7788f571d9203bc21c818108c6209c3d781aa8b134f64245433b80e21c542fb858900e21c542fb833b0f9a078c30186cb2f7a0bf4bdc46cb8a1a50543a6979b0d9652c23dfd24d0075180e05582d50f7e0fd4acd860304051efe3e6968301561a142b4944f2a5e01b6a40806c8c070f141e391e08a774cc4969433b979601c419d85ff0d150cee038871506761c7445088631132211c16a86850b425d0cb8d94d106ce180cba0848f249215bc29d973e8c070c04c0d45ff8d0a15a4b6385fe8b4301c4345453b8d0a45e436d8f611eba463cc1283cb06862db2264c36d0c065b3223cc55d30ca222a1d1d8b3159d0e2624e8c22868711e4947407180e218fc1d1834323d60e221d1c071004e17dc1a183890d2e48245e086950fea06cc1a28303164e486c49f4343868630aa1c4c0710bee19346df434380e21944326863f276628d204fc685289e027c8f8834286c3194432687150bee60bca824343836606e45b68c270681027ebc4893b013e0d0a15bc3a7074501c60388bcb06c101c603883610ad22cf40d981b92afa2db2086c10d30d5056e99a9814813f0c84192809f01462db204fc5690a765932038c361013e01c42fb815a84ef19bc7b0415b8ad255f40d981558d2602ac2b495950f9a092c12481ff071210ca069c8cd2509027e1b08071015652041b080710e2a034c04f859505f25ee204fd507015615a40bb810d0d26095c19b8e3330d604b4c6c82d704ee62948e895ff007a637c124929102fa027c1e89064813f442c84d906680e30d842b485f7099201c4abe871505ae06e40d986850ad250743378c4680e30d8434285690f7e0d843428071282e55b2038c0710e2a034c26483610d0a15a42fb82d706760adc0ad866f283a028c936809f2c9a0554096415b83f644fc8f0815b0b410ade18f833e82b7442c0ad931123c616dc8ee8fd507a60c7414882b730f101c61b086850ad22cf403887bf8dae1cda363cfe12e2d17fe1fa983a86771c54cad83012f71056e2b483f522be05640ad88ba80e306e40d981a70e2a034c1b080710bfe1c7445088630d8e317c19d94d519962f22363c71d1142218c18082fb18f23204a6a8c7680e3081c9db80708bff165417d995a8a7705dc086986b2b364a62264c3610d0a1c54935958f3056127e0d981b90fe90fe638a96b286c317dc6148b2305be078c1b080d307f2127c38a84cb05f235744ab82df03c60d8406983f9093e1c5426582df03c60be498a85f71ac623fc37c95410d4a0db46b6449fa62a1a94a8043f986c20b7c0f1871d113221a4a7f83f90d4a2ae21fcc36112ae1c7444c83f905f2227c3ad882f01a61c5441d84cb0bfe204c6b543f986c21c7444c886905be078c30294ff0d4a14ea1b0c2df03c60d84286849f07f21324363871911322034be198b4899348ac3798c1887f3127c16f81e306c20fe417c93150bee233461484c90bb21a1c38a87830b2a1efc126896929722f94a0b984b13211326b5b8bf287f30d8428685f705be30a44ab8563037a59a40ff81d103aa1a1c1fc867f15ce4c6a24fc3610a1a0b7c0f185f7185231bc38c889910d218141b3849f0ace58f426284952f35127e16f81e318de1c6444c88690c0a48ac2ec931506c214342fb8c290a765ee41fcc687119a158c0de9027309e59a436c81ff03a21aa4c25867f07f22a1a1b0c5f705be2334b4181e318521c7444c886912be203408f961f0c0a17641b3849f0ace42ac264868712d201b4135867f089e0d82466c0392da1127e16f81e30e2a255c069871d12be0be444b8e390bee30a416b849f156a587cc0e8a89291a233224fc2df03c61c7444c88a110c6225c71c882f0bee30a441d961f0bb2127c4ee983d2b1127764f286872e5238a47de824d185e17bec25909e893f1c7444c882f1076385c58985ef093d257e4ab80d314b61c7444f875b14c6204c5344595b0c22a42037c1bd12be409498d806f22b216522ffc5f705f2358a2f7d31d112e38e444c8869096a27743439653049a078cc2596990bfe17bc708830330a25072466d31d112e38e45f288cd324e379a5f2c1590aba231cc0f8be505e255e437382510f7652f2466c24d119a0bc41f28159292e2aca617c24d05e20564c938e0a893f37c4ba58e128917122c24f4be582b215745f242b7a8ce04ec15b82ee97cb0bbc15b97e896734f2c71949578d2e17dc4ab92091851255e2fb8c2b261a1c5416f8cdf0606255c5e08699065e427c59c8be497831a345e0824d3095255eb41930d0ac606f4b2a96690db251f44ab86990072092c050869b08da0fe41fe4c2b8bee30a60fd82de984f38bc09843efa9ce14ac1f74333849a0cca245c253242911be349855b07ea122c36c854d21ea) (q (ReplayFast.packedGroup 6 0x35f47e74dcfaaca36fe12e8d918cfa454a6bec67d1f62454a243c7650ee203ec7e780f7208a45548b3848722ca0eec1d88fcd22c61014a3c95fb2c46095c12e85f722365e848a944879afa45ac3b1880501f63f3c03280f7208a021407e90ff22aa030c21e892931fa5e3426684cf0c3245848b693f50e8e121c18c4d7d81fa43fc07b904522aa362c6c8907d077235f26c8c7650ee2099cb4f4d8b830a060c0c0916d22c242b427593ac9afb45943b487af0ec61e4407d8fcf00ca03f487f80f7208a455406e80c31afa10f457391670b8e364426684eb215a23dc87596570e8e362a6c8d3ad1b174ddc8b04d7d8ec620143b380852f1a30c48b091531afa13349d6916d184635fea0490ac9afb24a46bdc67d22cd35d61e8916e9ae706140bf818122da43ac8568d6d822650b26b5c4eb21593136aa397c6835f20843d480e90b7206bc15096a28d273afc39b4361837a02ac3498561189a0d84a864d6587ea31620abc157094a634a1a1c68704f24ee405383429ac708a47d449a98cd2404c4d4930a9abb1fdc224909f01ee52026aac6872942093437280109a6719a4abf87f69a63039c9604b39967207ea696cd03006633fa695c2910442004268cc62f2d012f7e5ef8fc897e72fcc8644d158ae24cecb964d1394f629cc22e8a809a172afc582845d15e534262a496b89a0b111c6eb4d0194ca1d4c5344cf794ca299c3208a6899c7143c531483b9076335a670c6f52b4e5c4a16ac71500e20b5266ed247086133563d5879f0f5a1e5408388f702961334668c5350b49333e6379126999b07ec5948f16999759a40fc4cc98a660f6a65fc6830bce635c15b915c8a87150c2d242c98dfe0b24c2b9280984b588441bc3b3106d11b6187909c83ab1a0412698d529023994b4188cd00b6075415a8df908da3ef461295d69977193cbe94cb38ca640a2367c6cf10d50d8e33480930d120d8c65183fd018e035c3fa4ca7a9de4d22651c68930a528861878595194d0e8e1d18b0688f31bb4221930b2b8e533423c49f194460be450f49539bde37aa23cd30b078a0ec422195c7194632ccb90809326160d546598479261659ec03185e712a63f1c15c49538dda5f6437442b983a60ae223cd30b078a32cc938967b1946110cae3848508f2179c4a983c900c6024c37689f1260619f4344967b04ea3f2a4f8d67b2112073c3c182d713e23f34510447980c6557c0fa84789967121498584432b8e328c04987f50dbe4d52656ccad19663fec1158fd0996708d4114917c995b46e47ee822d22ad30be2208c2e994f2c1c1878a9899474c2c2a0957a993f179ca644c9d80d6022c21e92f099371de441587730ffe4bbc1a5874f1c1a0dd430c86b522593266085835925093206277813e93df27bc7168e4298df07ec0e886692fc64c2a3a6c74d2db5317e89585ae98b75304372821a98b350042c1954298a31b6c17944dd891a1bec2b8850f2e5a1d7439d88af116222d4417883910c653f426e85bd009a22741cc9320989f33dc17c8c6c989b11d4aa9426fb24a09bc2e24c47818a030c1954c3b912e38e4c934c338e161cb2618c0e3168d30be074827f320130ae21b840125c5309e173951c98471e4440284db08823e9cb1f4aa9808a4d24c9c80e72201236e46d924c93df38b44f74415827e050401080c3247d104e2098414853b2aa414e8a4097bf2f7c6118c27044635f426a8fac984f3f1426a8faa984757ac11782292bd930660cb81992d5d2fe6ae58e492d921aca14ec2a1053a2942554c29f053a2aa25efcbdf09aa428c7348fae97e7431c8654be58b6a2b4a5a8cb4116a12f7e6be913297ab01940358fe697a711243594bc18a56408a594d45114a52c4e042992a86af12ec1ab83da95cf4594220916c91ff143c47f48f98bd623e489442b78cbe19a415b97c08c2b0e2c45b860e8bd71a442f581f50c2923e637192571309156e2ad88f8945315ac9314a278df63fba4f2c449201d2776375985492bf0fd48ae4957b1ae4c4a49fc5e7002124ee1b3930a91ff15c445dc5bb29ea5b6a445c685304d1686513836d145115de2d08a1d03d628ea143c64129fe4cdcad5886710d20a1c71c88832db61ae435d857725bd0fc61f89954871b04ac1c6483b99c2190466e47b78f6e2f4c17d8c7e8f6f0c045fc475da99e5cb23a6d2fb2b0d180e6678cbf196916860f697f48b1f638c53188c314b516266f68de487e719fc227813086f7651c3b04343849611e219dc091011a09d20dac0a70eb9055643988af17bd01b6acf9220806701b423b803300da17dc05586850f9a056c270403380da11dc03686970b421a141a181b50d2a01c40198155091506d634283f306f665520aac5f703f61c5403882d32f3a497491f883a80db17dc19d806d0f9a44c43429453015615a471981b502a901b65e5833b08ea01b20adc56901525b02036c33b00da06ec0da9509283a056a036c33b00da14349594361815615a4a83810d02ed056e19d806d17aa14342b49509295e1a141a18e6302b6173a1a1c56901525aa20adc33b00da2f542c795090b121682036c07102b601b4b53985480db056c3e680ab067615a42fb83430b922f2c91996832a5e529c0364343815615a42958e3282b70cec34283430a56056c1c2874d02d61eda1a1c71500e20b6419d85f72a120d0c1b081b50376) (ReplayFast.packedGroup 6 0x3740628f1d32f6119c8b786b50cf219f431486730dd21d04008414da08a3f3c01f848722d210e406e8e210f9e1dcc3d087ad104a50cc8b1814d08c64b0c1ff8403035343acc899166829b121c8b480dd0b62389c29a877d0806459c2a490eb02fe06a417b814c8efb037404c458182be026c0798fcf22aa151c8b1877d201216023bec48722d2026c0af916501e63f3c07a90ff0f9e151c8b1915508720374063876b0eda1f74415877d08ce16c41e58fcd254e4584444c74704b51f3e26684eb1cce42b23bec09b02be151c8b19155090e45a435b8581879645ba2a3c0f521fe03cc7e7848722d2459421c806b01ba0114a3a93490c321d8c3b68767102220ac2a386b527ea45840c1998b03e235ec8a94547890e45a44029283099a03d487f9155087201ac06e975708ce459c2d8879921d605fc6f8415f8a1a026c2b5848722d20ecc2739163077e45bc0af904501e603d47e78fcd22aa43fca3d86b70ed618d43ee885722ce4a9cc6b86190cb222ac35286951775057e8aa809b0766458c2439169012a3c7406383bf22de139c35b83c11f9e03fc7e685c9248a18d48b398d70a8e515a04dc48722d2031c06180c522da10ec04d85b70b6643fc8b580f913363f3c8229155003245940af83bf0ae7121c8b480dd22de382c35b952882bf026c00c916501860314063848722d245b42db90ff133641142d9916b080e0ecc8b1401981860314063848722d245b42db90ff133641140af91670032057c8b380c3018a031c24391690b6e43fc4cd904522aa36fc06180c5018e121c8b485b721fe266c82280f91f9e00fc03291550b6645ac21d80dd11121dcc3bc92ef0ece20ac70592d308ca0a643dc8573250612961e5916282bf121c8b485b721fe455406180c5018e266c82280f91f9e10ec1a7840302be16fc3b9876f25de2044494856d07d1057e2439169080603741f5881510221d9c41092d3053e119204dc48722d245b421d8df922ca1604822815f21fe03e47e79155007e10b48b3840311e2026c14a95cc885b03e47e79155090e45a421d80dd0032118c41187711b7e222200cd15501f23f3c042806b090e45a421d80dd018e030c1ff84070cfa458c8a995c704fa006497b87cf0efa56fc0c58dfe8033097413e835500d6090ca8981c30032446c91784a5085a30c40c5818f21d6044c856442da5de1d9c1cd8e0b099a136ca30960b2159057e042806b090e45a421d80dd030a057c216808125e2208471084631f9e101c8b18963a2aa1adc1e7916e82bf121c8b4843b22aa0a0413e916122a63894412882325de1dec33e9167069e100c494896307d2136c8758535215a0ba40af4e25890e45a406e8463080635ea710c767265d37fe87590ad022604ea2c0cdf922ca45b42c0916701e63f3c243916922da38046ff91629c0330ac411877b03e137fe8b3834f011603d487f818522aa01ac243916908760374700915304fa2d1c21692ef0d6e0e6c8b784cf1bfd380602e916701ea43fc8aa80f31f9e121c8b48e011c2e09acb30860b22b9385e7e78a0f2e6e446a700c34f011601ac2439169087603740618f1d0ec61db4402978d10564d841cd916108ce186426684db0d6a392485687430cf64e3a2c0c0f521fe06148aa806b090e45a421d80dd0b021d9c6f8cb471b21160607a90ff030a4554035848722d210ec06e8df10cfa454c5a38e0125de1602700c0f521fe03cc7dd8fce9bff0f2c8b54581890e45a48aa843b01ba118c1ff84670d6a03d487f818501e63f3c06380c30736223426684db0c3242b433e8e4922a61ce49b988550b0214d497683fc9be303d487f80f31f9e121c8b480dd1c0237c26fcd16d1bf237fc8b38e019c024552709d3f7265d380613e8d909bff121c8b4843b1bfe209441187670ef61dc48aa848722d2380482293ed22c60ed47058e11876e3f3a705d34d25a538060798fcf1c0240248b74e01890e45a41da81f122c537fe243916901ba118c20091631bd737ac8aa4df9890e45a48b6843b0baa411407980f51f9e45546fc997b1bde45bc8b383b51856458a6fccfcf21fe121c8b480dd1be137be243916901ba118c1ff8dee9be3019441288210ece020400193489bdf1424243916901ba3c74233997b0d6a45bc316867931ae60c472445d5890e45a48b6843b01ba02142ea90ad00ce063c43287851042216423183ff080e100c8b191670a1214d42bf84d11bcb0ecc8b545d5890e45a48b6843b01ba175487f80f91f9e45540328de526ae37b6a3390ea9bd765ec6f3c3b522dd379601f848722d203743b1882100ee118c9a684071afb0ed48b148f19f9e00fc0329155010a121c8b4843b01ba0314201809b08c6573412b825d1042283c8a99357026a550c87582e922c11756042848722d245b421d85d5099a23c40408065082a3f3a478c48722d203743b1882108c6101c8b183b731f63f3a2ead16d030a02142439169087603742ea88653002208429a846307fe100c6be45d5834e121c0328fcf078217544784dd780ce42b26bec50922cd121e06e80f701f641147e7803f090e4d226b9d66122a5121e07e90ff1ae61da43d787650ee21d8c3ce80fb1f9e03f487f80f7208a455406e80c5090e41f4b1d969f03523ec488d82570672454caa181d122c20b7493493a721d5121e07d80f7208a455424387650ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa43d587710b72004c7e780f3208a455406e946901320b9c087c40306aa459a03fc183030245849e990ac809303cc82280090dc21b9c05f8f1d0092011c88d907d021e4c1a009c2a521fe121c8b4807509e642b40c0801322d616e408c9165076a01fa08cc4d51ccd01ee85890ea80270a9487f84f3215a060403a80650012121c8b480dd0766459421c814d00ba45540e98767168e454c0ee80130116021c8b390eb023201ea009c00900ea0a9487f83b322ca05348aa806509e642b40c0848722d210e406e805d03a61d9c5a3915303ba000c37384e922c25e5c08c81670025074e03a8009090e45a470b821503a6545a274c075054a43fc1d9916522aa121c8b4843900ca5e343b183cb04290a961529163018e03148aa80c31336411407c8fcf090e45a42b9840322ce0d5445382e78012031405f825704ca097488d915303a6018c7e38254854b031c06280c31336411407c8fcf090e50cc8b4409b80121b9437086e7018a3c7412b825d05cd000e2439169099a000c8b182a51f9e64e43b18769100a1e443d7928322ca139c27d916b215a026c47b916121d664fc0c6907d09d213e60b090fe89d316e4b5042a58006458c243916901ba03cc07c82a5208a43fc8b284e709f645ac85685b909d21dd427ac7af1cb513a624393ed22d10a96001916301e64114025848722d2101c2669283100e1dc42744003899a121c8b48003017602e421c9165076a0ecc27d916b215a0edc8b780090dca1b84373848722d2037406380c3018a3c747e782a521fe266c82291551f9a00fc35b948b3182041c12b825d21d60b9eaad9152854b3f3c24391690b7201fe03f82159f9e3f349a94003899a002424391690186000c10a916b09ce13ac8b290ad079a3f3c0af910321fe493c2e488f721d60b9c61381b90b364d9210ac2150a1a002437086e7054a0edc28342a580121b84373811509f660fa10ac00300123f3c152821521590a96243916909ea43fc0c082a5013713d487f8181099a0024243916901ba225447b800521d6548419b809a89eb133400480c7018603144cd9045265e1d8c3c884f3215a23dc87582e7184e06e42cd970289e7002410ac1152859000e8b08003208a085487f80f922aa0a041208189031a43aca3390ac84833f3c01f9155010a002406e90e1269a283c0e99518842b45840d382151f9e0cfc1208267879a45aa120d15506720a040c18003208a121c8b485b9010a236495f42158306000c822848722d200fc0af916b0b7206bec4d807f8ed21ebcb504003890e45a406e80f301ea3f3c8aa90ff0672060c0af916b00fe026c00181ae82bf139c3e79164813716e49b7989a8013121c8b480dd0136057c8b580091f9e099c82280f522aa43fc2dc821509e6090427a989b22c21da419c8183320513ce78e8439086e45948b384f309f256d227ac21504ce41143be916300ba057c8b580091f9e03d487f848722d216e48aa809b01ba3c74120989b1cbe1db435a86b7105645bc23193f507fe555c3144241842a13343be916304ce411407a90ff00123f3c04d848722d202fc78e80050082010c83e911b0482459473390ad09fa13d464c4241842a13343be916304ce411407a90ff00123f3c04d80dd09f60ed48568fcd0302522a10ac48722d217cc8b2843904ce41140af916b00123f3c07a90ff22aa026c120989b26a6000c0d7821522c106be03281832f1a06ba120c48722d2099c822815f22d603d487f85b922aa026c06e87690f5e08541209160842b031c3a382151666096a2f9c77d22c600247e78267208a03d487f848722d2455404d8353287a18641da916f1f9a1adc804876b0fba215c95386550cb2458403885f28efb057c8b580091f9e099c82280f521fe121c8b485b922aa026c2a38aa90ed21db43d7882b1856459c6f780b929260cdc19c91610be71d1cbce458189f650222b9c48722d2559412b826504ba446c8a980632cc2182c33e8573086e459a133d15500123f3c13388a688d33c7439b400981e6411424391690b02458c203800922ca057c8b580f921fe16e48aa80dd27da1de441584690d6e0f0c8b74581801212961db9164801303cc822808501f243fc8aa815f22d6026c243916901ba02fc78e84a522c6015c00483ff0806459c1aa93bf321e342429a90eb02fe16040a58101020e17cc0a190ac8b0310e403585b90f4e1e8c3ce882b017a1ea49d1829b035900262439169087203e487f80f3208a057c8b580c32826209441192ef0ee258c483e84e900120e6c26684d51afd13a6079877d2089129607c90ff01e64114243916901ba101c025941310461dc404c415f890e45a406e815f22ca160482284a522aa13a48b1840700960f5c8b786b71c1a208c3b8877c89d30f34252c581208a121c8b4815f22ca10e47e7915509d215cc45584a503c645542439169087215cc31f803f01ba0d2c5dc87730ef24bbc3ff882b25061d3c1ba84650e025784a7c9698977300fc3be4b9b899a4a0a455d1552236385c998962289d316048aa8fcf208a121c8b4840722c613a43b383cb1c1513a61ff809b0b02411424391690806459c2039163277e031c0af9165029a43fc8aa856b104a22ac22e84e92aaa1a5c1e58fcd11822e6cb068bb889d33c7427495b491570ffc2c09045090e45a404d840322ce4efc0af91650872) (ReplayFast.packedGroup 6 0x2ae2152d16b22d2458ca7283d90a12459c2008ab50b7216cc87f916d033211443e985a680a745bc013814d22d600ac8b48f1d0aca1fbca0a83850722014c36f898522c61cb4aff8ba7054a446c0e8915522a61adc12e904502d643fca1193d0854b17ecb8e8b28829b00ac8b484a90002130425d91630a4205341ff82a5097f4d2c7e7437986be5c2c57c435f8c862832152cf1d008a64e43b287fd0ec20dcc1bc916506920d341df916722de024cc6b85fb2236516c31b9284829b05342609163005645a42908ab1080e41140b58347153e0bf452f414d8982458c0159169095205348b2834b06be109c7e78045054a64e2213c00126950d7e26091630002101c822816b00b243fc0b390eb06be48fc7e7435f82fe03bc2668045327226cc3b187690f3a1ebc0d585b722da5a3c85682f72a55053629784c122c612a41e083bf1f9e45bc02299390ec61d943ce87fd06be101c200904522ce05ac28490ff02ce04a429a90eb01a250b40bf814c86bf2af45bf8378854f64e4200834d054b42cc3b2402b854e109c8b384bf06be539401584a9054912fe8b1834d09521334bbd8171208a012c20283730ff6200c402876d12524cbc8b284bd877a3f3a152d16b22ce00042439239097a0f541dd8fcf22ca0a948b684470d2e122225ec00122de4c2c34b86a509120a54223844522da133c8b2435f854e109c25d84bf0a420f44297835f261645bc34b86a517650d7e243835f2625109e01580011e3a110c244842722d612fca7144878b4a5fdc8b644278056110c153850d29ca0ff401c80251c750a9e0158001098212f41d8916b22ca0f241e3838b06fa45bc15385a90886122491d8427085a0354243916d01a24d9c0cd90ff246a2f92243c17d1f9e342487581990346167487f90ad01ce041c56a8adb0ca2522a216c02700021fd2213c4cd06e3135426790ad2d1e45b2153c3c722de0f247e7802b00020ec48b284c122d6130c25e84a922ce0a948b6844709121a5c15384cd0b4a0d7ea9b9892854f24a4407876d20124552152c34f099e12ac17390ff04cf05ac822402b854a0a9c8b2835f088a00ac0009163200a539436f84950e560ef41d783bb1f9e5b8c8b7802704ce49549d2837084cf1b7c39584950dce42b4213826721fd109e000908f02620dc68b68749115a00cc4f742a7854a45ac1ff84a9054e43fc1c29163200a53941a58495095645b423585a702fa067c0d190eb215a041c26a81330f261e6c3fe884306e200cc28c442191ee43aa153c2a5054e0d7e2109454867f1354173d8b1265d0a9e8b59163200a539424a908f02c2582c8b690eb215a1344a1b89f2854b0ffc25483d309823f3c8b18045077245943b088030eda4d2414bc0e922a90a5656b8e3715b5099e235916b07fe12a478e804531361d8c3b287910ffa1d841b99165002e0d7c44a84d122da1a942d2424185f254aa10ad86b22c5074e12e826522a631bc88d41ada64643fa079c3371f9e03ac78e873700024d6c213911b2abe09b48aa8a0f31e6454a069c0010f01030eab580d2817b042cafa40b79c4648ec581409d81ca43f404c409bad3642b2024c001247d004e20386c080130004a1483cd22c64d148b683d3078245a457380ef0b6e01fc001d2bd20890006000801320890006001916d054a43fc24391690b6e10ec06e80850012118c4118821104e1dc43d79097013200040409155052e0272004c48722d2101c8b18009090e45a406383ff0806571c8b34019a662517a004c535090e45a4001916d0876002406e8013208a012487f80f91f9e455405b85b3003245ac8b280c301e642b405e9917013643aa05ec03f00ca02143d087a30ece1dd405e92d3052a025a04dd15501f23f3c04d88a681e70454277969a8187000c00c916522da121c8b485b322d6062c0c790eb2a2242b205bc04921fe03e40099045000645b406180b70baa23c48b2842d22cd030e06e848722d2000c8b6843b0026411402490ff01f23f3c8aa80c300fe458c004857f099a03cc85693d322c20a0412040c3807e214c42888550ece1dc441392d3012e0a7c2334049802641142439169000645b421d800901ba030c2db8185009242b403f916301e615fc42c87b1035503ce001916d09b613446f2916480ff101cc0593ec8027002406180130093045409d4013890e45a4001916d01ea43fc2db80f31f9e03748568e5b0f5a1ea43b38c23155208546be91648007004c8b1800900060a9487f807f090e45a406e804921d6074c0799155208a55d4025840727da4a3c3ba87af19ba458419f8339050226ec0d692d70b7210e48b581dd878245920e9c04921d6004c8b1800900060a9487f807f090e03747e78aa9008a1d8c3b489b30f3a1ebc0d591550b620ce471391610a6a4f4c0a6c14b020e42b2024c01322c6002400182a521fe01fc37286e10dce121c8b480dd018a3c740248fcf00ca2aa4a198767208a151c05080a322aa556cadd915322ce10dc5a340498026458c0048003054a43fc03f86e50dc2121c8b480dd01863c740799155208a012c20393ed01361dd43bb87af0fba33748b08339050206b4153845b271e375c3dc401380263f3c13380131f9e03cc822800900060a9487f807f090e45a49f487b110560534024835306aa45948b38403282505362439169054a43fc004800300fe)) (q (ReplayFast.packedGroup 6 0x626c9de817f0ec645b443284470346043613d80da81a7459c02990ad021a0f441dd83d522d645947e784d501a504368569167029a04348b5414d817a458c02983d307723f3c8b2843d029a3f34a18414d80a60ee48b2843d07a63f3c8b7808b017a458c01584cd09b645b4223811921fe51b446085328233111c022802700ce0004073818132164d1c3b1879d10ca4eb413d916101b60c1c0cf952b21d5043608684cd0a1a00ac91d8782821b42b48b380bd22c6014c08683bd22ca24a4403880b0ee2493c47b90eb02c2059c87f904500960384b16410da15a459c0698fce81af3f3c7e6807c81a702f48b180450f1241140b5816721fe43ac95b989a817b014c0158061078a0f241d883c722d63f3c8b280bd215a1354069916705ce24a4822880b249e059c21040d39f9e45948b590ad09aa035c8b7800106aa110c1ca848908f248ec21696a50f0502f6015967c80a700ac086916300c2580c8569169017a45ac08691630232459426a8053079e034c7e74053a15a02f48b5811922d2014c2dc891521fd050e22a80da823345a4086916300a602f48b585b921fe04640a6916d005611440d484cd28da48e43c14119887210dc22c916522ce45541db8fcf1b9e099a029c14d22da04348b191690056000408c967d215a014c21c843722ca459c1da83b70f7645bc8aa8fcd0d6e1a6c5d24053829a45b408c810d22c602f48b58053099a13548b2835308a250f4352946c80a704640d491650286061c02941a9829a45b40cc810d22c645a400083b5076e11448b78fcf004e03ac06d827b2906014a0a1c0bd22d645a492981330ec6050cbe68fce82874c8c08cc10d22c602f48b59169000243fc08c83b7079e21ec8b2916f215a135421c818102662084cbd9154826720143c8839b002e04ca08ccfcf22d243fc077814d22da04348b180bd22d6057c822816721d605fc9f487af0f5a1da43ca8fff2236050c856811911ee33548b284cd0d4a0d4ca1e415f81de00fc99787650ed21dc43d780992a664b0c1ff81a88287042c7e7814d22da04348b180bd22d645a401580011e3a059c9ad90eb02fe4fa43d687ab0f5e1d9c3cf989b000a052c29a814324aa45941f091030c16133463881fb11b639920a6c02b029a42b4085810d042905368b480bd22d604348b1818f09a2057c7e7814d0f220a6c09990ff000a08f20afc0bd22d6134409791690b6615ac0869163076e140c569414d89a205340af8de722c90a6e3c8946b00a5057e075843b0b661d8c410883d26a2119c329851a829b03ac0c79253184659d2086c0bd22d645a4000814d22da043487f815f215a21ec9de8fce82bf03bc21d85b302be43ac08387f882bf059c03f9044821b014c0a6916d017a45ac8b4815f215a13442d98367005651ac086879b249e459442187690a3664e47e783c315a645bcc07930b164d057e000887b02bd05360a690ff2646053487f916902bf0a6c7e7414d86ce02f4000814d215a068c43d858107b505360a684271f9d05368b480bd22d616e4077993909ea1da2094cfcf0ece0dea05ed16900020dc405e84be821b50dc94140bd817a458cc9c876d10561da43d787630f3a1e4403a90ff01de00ac08f8001286641140b3817121d6021c0bf81ab0b6e45b40af968f0a6642b409488f7322e0534565975724ed02f687f810d017a42b2086c3b322ca0f347e783cb01de00ac73384cd09b614cc8b688c10756169429a818100561e8cc8b810d21d50eae3b4837b9f9a4d421b8d16906e2458c1e683b322d23f3c075916502d6058482290eb007e4cbc3b187650f3a1dc404c953307fe459cafa80bd020242b40c38c23029664448b6437185364c8c7e7429b82d650cc822414d81de3f3c0328045327226cc3b187690f5e06ac22d886505364552094c8172649035e2118411208a0b9c8b340d3a206046492790ff11ee014e0b090ea805705348b5802b22d212a402980d30252458ca7283ab22ca0dc406b837b20890eae1e18fcf32721db441583ab1856459c31698d686f7053409494e522c6034c029916b005645a4254837b22ca0f0c7e799390ed2210428b83ab8b7216cc87f916d08a249121bdc12922c605348b5802b22d212a4941880b1082145c2dc816b21fd04a60698053029a45ac015916909520e141be83cf076a3f3c8b28129208a05ac87f85b906e22b4a094d32f0ed21db43d7882b0252133c26a916d215a582c87f85b92586504c87584031a12459a094d32f0ed221043b1879105ce145c8b385b90b6643fc8b6960b1a12108485640d380a605348b5802b22d212a426680d322ca04a43e983cf1f9e440c92788410a2e16e42d990ff22da06640b090eb11ee04ec85642a591ee42b206bd2830096101c1bd40d3876a1f4a029d16f004e05348b5802b22d2000402982a50716034c25d83b7090e035c1d584c10b7216cc87f916d033207049af946c89832bac578864d1ffa52c206bd16f22d64144be4829501ae45b4a0484d12159121e91c9243090e5f244ab44bba2de05348b5802b22d245941b88ab115a6117456c923b0d2a0a52069c14d186600ac02982a5071601848b7916b22d204a406983e12f8a0e4425d9167080641140b590ff0b722bac576864315e112ee619916f004e000428490170a4e27d45d940d3829a00ac02980d305490e4655b8abd0c86) (q (ReplayFast.packedGroup 6 0x2141d983cd078a45947e78bd522d203ac99784390ec620141cd801707d2113c85684eb22da109487f8421270910962db815e884304c413d813522c10fa6881924f012600ac83e8001327e58fc12ad161132245b211ec02b20fa04143b187650f3a1dc411e814a847f00ac83e90eb1f9e037c0208065020a021c0009163286613648b4916b08860ee42e6848922ca0d2c453932f0ec61d943ce874b0ee2070c11e814905ba08fc34d825522a508f6000818b031245b48b0844d13b608f21d5c40722c60394015907d21d6041402380010f023f3c4539349061b1d94957943e809301241e98fce80930c341d587690f5e00046c5837122aa4a4414c80488757039c0158b6320f90c36015907d07a63f3c02080e7135e45941e98fcf01ce00ac83e804121d605fc286845707ca06ac1e293492162458c3b1977d100a1e441bd88f7282242b40d18ae6817b00ac83e810522d60c349eb80bd1f9d0dee0bf800125220dc6149915505324582186c02b20fa05fc9f4916901ce13648b185a90a6a42c2173c17f005641f408282e71f9e039c9f784d90f42458c0a583078a6a16a2173c02b215a41f408283c922c64f5c3c3879131fe0a961de9164853303b49bb426793e606b6be893d6829b068c0cc90ad1cb643fa029c08b086e100491b404b808a626a024c19d22c100ae01585b10096411402c816b02ce43fc875817f00a6458c0a6916901de06ac3d68767327201247e7414d80a6458c025904502d643fc0b390eb02fe00ac2d8814d1f9e01140d7414d877a00ac8b2847500a6458c1e9916b009641140b590ff02ce43ac0bf80590056000405682570b623c748aa80ed03561eb497787b513e645b413785c5223609b402783d522a645bc8d781c727b5014e025904502d643fc0b390eb02fe00ac02983b1029a05b61e48fce829b16c407381ab0f5a1ebc3b3814d1ffe446a0a6cfdb08463c74135826f22aa454c573937280a7012c822816b21fe059c875817f010e00ac2d8916901de06ac3d687b10ece20ac029916500d610e4960814d1f9e4d4c233829922a905368b4805322ca10e4025904502d643fc01585b101de00041e6814d22d5014e708804b208a05ac87f816721d605fc01585b122d203bc0d587ad0ece000478e8fff22364d6cc26404b805616c4025916300a63f3c0b690ff035a45a40afc0df265e057c3b4916d0f5e57da0d6c1ad21d605b487f80531f9e012c8b1802b04ce0a6e1e2916a84cf037c2d88001265e1d943b487710f5e06ac30f818322da458422392a1047b454c0e9cfb122a906b60b680950056158cb7a416d80a6012c8b1802b02c243ac0b692bb215905b60c3816d0b9617348b6916b28d61e4c3cf99170a6a14dc2d4916682db3f3c0b691688353061c3c8879d10ca4b2ca95827b061a0b74195916082db061c01f8097265e0ffc201876322ce1e74c8b80d38a6a509a029c1ad01a645a4015804b22c6014c00083cd22d616c41db9165087205360a6887b215905360c08e5b09aa04cc3d440d3809602f61e4916280a703941e491688097012c06f80e1035a3f3a025c02b0b62012c8b580bd215a014c1e983c122d2459421c807e80a716c47e7943322d2173487f80531cb502f6025916b005616c4000810b268a45b443d8fcf286645a42e690ff030a384a029ce210f59012e0008053215a012c05e90eb005616c499787690f5e4b0c95d90fe8097014c856802b00023c740b090ff0096101c202916922ce21ec7e793bd22da19cc2e2404b8096000404b80bd90f63f3a029c04b005616c402984d509a245948b680bd02c243fc72d87ab0ee202641ff84052b76459a05ed0eb00564bd402580bd01321dbc3ce966b2a5502f6025840722d20ef42e58fcf21fe229c17f990a80a700ac02580bd10161dd402993ed013245948b483ff080a459c284853501a643ac0c3861681a756ec0b0916d21fe4ef425e40bd805616c492787af11ee396c27c90ea80a70d2c02585b113d627cc1cd892922d245b405c91670b9643fca348dbf22a900ae78e805301a6104c0154097a65e037ca17402b80a6034c2218001091206a4822802b07aa074a015c05301a6110c00084890352411405e91630056025c87f816102da0534991923b22d643ac7e783df1f9a4cbc2848b890ec61334a7684fb0f220a920a6c3d3193e3f340a6409780a6034c2218001091206a4822809722d60f4c0e9cfcf114e095c0e99154812f02f48b1805301a6110c00081a9047a45941a5806b208a038402580850a1a0f7c91d887b215a13540c08267224a140c283870f2cae43ac08388f72a364f8c3c98771012e08fc6c8426780561e0a11ec1a707720ef4284916b1f9e15749de916d2b7605da10ad7170c0506a602980d3088608520a6c5a11461034e05e91630002034c43d8fcf008a459c0a69045265e037c202942e829b034c0a6916b02164d148b6916700a60f44000887b02e2059c87585510a6e3f34516414d829a000402980d310f602f428683df088a06a4822821580b210940b8846883530004069887b017a3f3c8b1878922cd053600080d310f63f3c05e916322ce0d3402983bb22ca10f40a69045265e10141738763099a133c408916d07d2111c0d19644829b459c02983bb22ca10f405e91630002034c43d8fcf008a0194045808d02d6059c87f90eb01ce) (ReplayFast.packedGroup 6 0x57c07781ab0f5a1e547d990ad0336044c007916308360274049800100a2036a007c0ef0b6606140d587ad0f161ea404983e5005641f400093d70016003c04e810d010102f67e780eb00f102de05e854b1e3a000404c9045016e4d540009291017a3c740008099208a02dc8b6841722d6024c1f2816330ca43fc0c2815f00a23f3c073807880a309ec028989d0076095c12481c322a6090cc2d837082bf16d4015907d06920d541ad916322ca12bc267883e817b3c740008099208a02dc8b68417088645ac015907d2b9214241fe816322c645941a4953121fd02de20b80930a92067c6848025015a1a1c2e28b6d262102660158001012a026487f80b7002e45b405e90eb033e4a44b2694772cae1a5c6ef40bd813243fc05b916d005641f400b916b020a05fc17381a301c21e2c9eb80bd22c61eac2d4879f2c1d03863d6837a813345ac015907d01c23f3c06f932f013243ac26c823d002e0c1c8b1409981c23f3c8b5815f22ca4cbc3b488410eca1ff43b1880507ca02648b6802b20fa152400b85a9211e458c26684af069659c428c83770c8633820afc3e501c202648b68fcf06b61162070c0e1077a005a070d16522d600ac83e801707920f548b184af01c242b40af916d13e6201c957962f1bd9057e9ac923b2aa22b34038930b158d03868b2834b005641f4257806b008e0214000810309aa03848b68199035a5044b3880b931024f8c9db87930f36454c3fe8843038e0ddc98a851881c33ecc92889f2816f0f9404c916b01c206142da801703560f243d6916325de27cc15240999f9e037c03cd16b22ce00ac83e8fcf008201e48b485b326921d8c3b488051082027404c9163095e27cc28b9165099a635c31683e2813b113c8b34099a2d601e48b485b31f9e10ec015907d00824d243b6882b08c60ffcae385351f9e45ac8b4802b20fa01049a487630eda20ac42788050b6610ec6f5916507c2133c31f9619074215fc2be83510322289a03dc02b20fa06540cd807b21fd01e62b5916b005641f47e780410002110c04c809d09124d243b188050f223ecc85680b707620f1c8b28ae722de133c216817d034201e48b0810f8cfa4bf205bc443000212248b5802b20fa458c25789f322ca1424a6980b721fe16d456240b78126000434d9384813b3c742094099805641f47e7804101320ffc20b8097208902662d8856b22d600ac83e8fcf0082026403b87630ed220143c8884f10823ecc856809d22c612bc4f9851722ca1334284950f2fb2627a04ec5b122d616a429a856b012600041d8916515ce133c2bf8191274a458204ccfcf01320f1c7e640998b6245ac015907d0082458c8f484af26921d8c3b48805108227cc28e9165077612048b7930b0ca62e3a02bc3b122c9005e00b805700c602647e79155013a3f34b198257016d02768aa80991f9e005c02b80630c16229c12b825d1ae5026600b9169079e45bc1579169002e015c031802b20fa0edc8b28439079a45ac92090ff008e109c087809c80af446c02b826522a9015e8b4802b20fa011c00b842100ae026408290eb011e000492083cd21fe45ac2dc94690306061412a4099802e02647e788a704ae10840319155016f097499f91528133005c1db9169002e07948b58099005641f40239165061a0ffc05b81270f0e1e3c3ce884302be45b426785b30a2d057e1aa802b20fa3424c8790eb0a6a1facae290ff031224cc8b040b7a2d2057c0f28017061a0f3c05b916f055e45a48b2843901ca00ac83e804708ce20949f58822816f12a48b585b108ba02da186d16922ca10e400b802b20fa011c4b1809c855f1adc8aa409983ca45a4072802b20fa011c8b3840301321dcc3c58127002e00ac83e804722d245ac8b38403012e3f3c07280990ef220ac21b84630a1e57cc25241e583ca3f3c8b480e5005641f40238095194e0c3445341e5879a005e8b4916327da1dcc3c592ef28663f3c015907d008e0d8c8b58017095a0eac09281dd27da1dcc3ff92ef0ede101c042806b07d20d2c941874f06ea1d2c38081e50c820abc97c43ab805641f40818105215a43aca88950f1736459200bd3ed0ee61e2c07280470026005c0934363a7da1dcc3c580e5095e4f5c00b801282bf45a4072802b20fa011c1d5916b02be458c25793ed00261dcc00b865682bf1ad48b4802b20fa011c0af9167080610dc04e415f86c60eac8b586b522d200ac83e804702be45b42d9843b1cbe38420afc363075645ac8b4845b21fe16e40af8e1088b70d8c1a98e1108b300ac83e8047265e025c1ff85091a1214d411e90ea86c70eac8b586b522d20394015907d008e02548b28439013a0ffc201916706aa109c87f84590a8234249df990f21d6131c29a83631f9e08f4653436386aa0d8ca204459a2d2459421c916b0d6a00048b685b31cbe1e047e74427887200ac83e8047013a100c8b383ff01ca16e49d188270f5e06ac961818521d634248b643e98872109a1d5c3ab03ba1ad48b4802b20fa011c21c83e922c6109e203809c87d30f341d5c6b522d20394015907d008e3f3ca199163265e025c3b1876d07fe100c3ce882b22ce0fa41d991650872119c2d883ab22da1e64c8790eb0a6a1fac11e90fe87574ae461190ff215a5a6c08983aa884b00ac83e84cd09de28ac85644219f9e446c8aa8a0f30710fa626680930002)))) (q (q (ReplayFast.packedGroup 6 0xac83e80ad1f9e0104c4d87690f5e1d943fe80b9086a0004257834d06e610141f3904521620234875819f06e2036a056c00322ce002c21e9165086e043a005c0ad22c2060c0019167011600ac83e800b1f9e0104073810d0231002e056916101c2002c05e810d85024552005c08122d6000c8b3802b20fa002c0359165024a45a41db9163095e1004086412580d60a9205ec0ad22c2060c0019167011621943d480bc82330194968989a821f0ef48b4410d8006459c1a6802b20fa01341b988010f1a049a070c0ed22a902f614c9154815f019407392d1009502b6040916b22da000c8b3802b20fa00040569163009a12bc1a680bd1f9e012c3b287fd06e6101405740bd805641f4040916b015a458c257916d0006459c00092471322411404784051fa602de08290ea815b02dc0b6802b20fa01048b681a5000202dc22389a322a6626c3b28771015a074c82240ad800202b205bd16d0002005c057d045015b02344c84081810245b204bd2a72f1a1f52040c09722ca000c8b3802b20fa02b40578081099a13ac49480b7215902be015907d015a458c026800322ce025c8b2834f087a16c42e3853122d203bc2008e0108c63f3c41283d725de1ffc8b7874f06ea18642fb835f08f60e42056c00322ce025c8b2843d00d600ac83e8001078a0f341e591691f9e45bc0778041004e04a43d0899122c2060ccc59153276e067c0d190eb215a4e9c17b990a8103000c8b3809722ca10f4035808b0002458c040844707a60f447e7916f01ce4d1c01387631b16219413d80db034604648564081a2c6000c8b3809722ca0d3c21e9169080202b41eb8080815b458c001916722d21004077916522de02b4875819f055e3834411877b2cba14d4bee40ada2d200ac83e80ad02fe04140268825104e1e2c3d7812505fa4aa2056c00322ce481c8aa40978006459c1d99163069a0ee48b4843708020f04040cfcf327201e63b1804990220faa007d53b0b49000e0078079208a005c1dc8079208a000c87f80170092003a03cc0ad089e02048b4800321fe01e48b1800f005641f404b80af099a139c2759165215a10e4a0880b7a4a262f2057c097000643fc007802b20fa02bc8b285092b7614d41e090eb21623f3a057c097001e3c740578fcf313a02dc2e194dc816f02048b4843900d6025c00190ff01de00ac83e879921d605d4082855d0b4e06948b094491b2102be0409169087201e48b1834b00d6025c2b5800321fe03bc015907d009a0f94c9c94750ec620143ce92830e0202bc2d8879921d6021c082817f1152052c9d3874b2422124415685e3112102be040916900f2458cc9c87690f5e10e40358097000643fc07780930002053406d827b015e43ac2a48b6d0b5d02be043817f1a61025e00190ff010245a4077916d030a16dc0d5807922c6003c3d6876732723f3c0ee87a900f2458c3d6876732723f3c8b6800321fe003c6118009801242b2040c00321fe003c1dc80488007003c0008097208a000c22184170b9a122404080d50137024c3fa4081801e000c22183b922ca01e48b18093005641f400087bb223e4e148b68ae721d642b426d8105010258fa001c07922c6024c000916900063f3c03280eb32721d8c04d9165089602bc06d87bb26ce065c8b690eb22c210ec0879356815f003c8b48003013645941df916f00f2458c7e799390ed61f74075827b22aa3f3435b82a905fe3fe204dc0af01363e84856409b8872003c057809b00f2458c0018fcf32721d8c3c8876701d60194000963f22da17243cc87bb21d609ec043818725e1026e015907d0202040c04d40af80f2458c05787633272000c7e740af899a01e48b1800f100a1e44941916509ce10948b640038006025e007809701330f4c00b4097812e025403c9163001e3f3c06f809909ce45b4212924f027102667e784cd00f2458c007802b20fa45946538763100a1e44a0880b915ce62046b540978056003c03c907d0132005c1e98fcf22c6013404b88a707fe095c11f409980f2458c007802b20fa02648568103062a45b405780b722ca2b9c04e40b78772003a057c00f013242b418a916d031e00ac83e810300ce021403c9163009a00048b480e5015e10ec8b2844b26ce0f041df827b25a2035a057c439013b58fc26d80818f36203ca08407980f2411404080168133044cb4d4081878a003a03cc44f2b921574000841b013a557a007c079016e003c1db9162801f02dc1ad844b00f2003c875808122da062c015907d020a0264822916b27ae1e1c3c8879d1f66052c856853507fa105c8b48a0b015d02de040916d22d645942678ae700f200ac83e800f21d6041404c904504ce458c20d83c922d216cc069965e80f302048b683e51f9e0a5c03c40afa53643fa040c08101324114056c41f083a11a2040c44d005641f400790eb020a0264822916b000202048b180b7015a62740128fcf27ae13641fe8787015e14d49f940b78102458c04c9045016e43fc0b7809c816f00ac83e916b001e43ac08293d70f1605fc505916901c2068c173409d9e3a5372040c099208a000478e955f0a825372028cfc705e5003e05b916922d60264822800f22da11342a495c922c600ac83e84af009a0144856816321fe16e4bb24051801e35b48b6400f816e45a404c904522d60f94015907d0b6602f40b190ff030a) (q (ReplayFast.packedGroup 6 0xc44376855f27be147a0f4c8cb14be1bdc1c5962b03d223e450f9029147507a652f86f714b6298cbcd81e581821c5a0eed76914b5074e0f597ec835f0a44ad641adb11e18420d5d29d267e59fa0d4d7991fc9061e7398b25161607b45a4417faec22ec462a81e719b100ae2bb802a82eb427c176416d8e6e1b6c176415f9cf23a043008e9282af633cbec964a8193159c064414f9a2211746a0414d85ae04920a5d403062104e62f3821b03ea07dc0ae83fb007504ce1b3962a8253091c18e82f0824f1a5c534412584120002079ca5b021a03cc53386fb021e1cf408cd6d9143d043e1858a54821b29acc228a5481e74a54384866522f65ff452e872714c6297c1b6850d0eb903ae2f288370c1d0386ad4889901af20bc05ec93b1bf902de18180b707ea231a05bca57061e2952054c15707ea1a14b1a8203111602a42938879049e081a058c2a1143d02be247853e815b0e642f08622813b2a9441d4099814e09d2040c55d27c901ee03c81fb161e0b6c14e912e80f315dc6034057965e07a45e3402b949a29940f38a30802f314c590400b8b160a4c3a4400988a611241ec400385f233ca000c00921fe015c1ff801722c600041d891690006459c201904506a601740058fcf005641f402080eb26921d94957816321d6041409384a91fb20e5202bc00b1f9e00ac83e80410002005c8b183b122d203ac9a4876d1056000c8b38437076a45bc1578464802f005c8b5802b20fa002c7e780410002000c8b384af054e45a41dd80570eca035a02bc02b20fa005c8b584af00163f3c0019167069a010400490ff0ffa4abc1b98405208a058c05b93d6802f002c7e780010006459c1dc83b322d201ec8b1400b80020edc03c916b001645a40019167005641f48b1804d069a1004257837300ae1fea005c3bd0003002487f800322ce00ac83e9165087a0004005801701020f248b183d322d6504440392af26ea4f5a040cfcf005641f4005800322ce4594494880f0eda0a5c5b14017801243fc00b904522d2000404c80eb01010266001916700164594494880f0eda002487f8017208a0004015907d16c6020694d8fce8017133400490ff1f4200068b290ad0002002c26a916b00f34af404c90448017002c001916722ca24a40019167069e10f4c028806800342b48b2800322ce00ac83e8fcf008200040408928800302747e7800b215a459426684db09aa45b48b5802b20fa0104001916722ca0d3c21e800122d203ac03c93488003459400490ff0006459c84780010a6a108c99e90451c42205204ec02b20fa3f3c020800b215a040c001916722ca0d3c21e800921fe458c04e80ad22da133426a916b015e45a48478535267a205497787670ffe63f403e83750c8a35d2057c00322ce01eec9c876300af20440f84001801243fc2e481990002111cc49848907a245bc01390b4801700ac83e90ad0206000c8b39165087a002487f800107fe002c8b4805722c61014822807b1f9e02748b68199088e172c24480ad099a1a5cc4940ad809a5044040c80b101e493c3b69607310101ee015907d0206000c8b3843d001243fc0b183d321d645ac0c384d527ae04cc3c34057a15a002c8b4916500ae41140b6800322ce0f1419f916a80af42b400591690006459c8b2843d001243fc015907d02c643ac0c3915507923f3c02080e9053613549a481330ec5002e0019167001243fc2018401208a458c0b1816f21d6002c07891548017061c015907d0206459400490ff0006459c00587930f2a1e7c64e814b04f614dc8b6819908aa266a005c187005641f4081800322ce459421e806b001243fc04598812c7e13548b6916b03320f347e78041269203cc0d487628013002c02b91690b6e03bc0019167087e00ac83e800922ca01ec8b1804d069a100470084631f9e20941e087ff059645aa03dc00922ca015c00591690b6e0614015907d076e02047e7400980ae002c8b481850006459c1a7800922c601ec8b584cf2c32202c3d793e88013000c8b3834f0016015c8b485b701de10fc2008e0108c63f3c412800925de586203dc057001645a42db80ef030a0f341e581290f5a06aa02bc00b030a000c8b3802b20fa015c8b1804d00f602b41e983b91f9e459407393490ece3272056d16b0006459c045805722c6002c21f818500f602bc7e7802b20fa12bc1a683bd0956459203dc00b01c201ec0568fce8013002c26784db001245aa056c3bd07a64594267916a80f702c413d802b20fa015c8b1804d001602b49a4876300f6459461190ad017a455203dc02b20fa00041dc8445077645ac8b78fb3004e42b406d800322ce066c8eb807a81c302c40708fcf005641f402b9163009a000c8b3800b087e4d243b18769100a2104a089165077245ac2da952281c3000c8b3805722c60d34005802b20fa0ef41e991652a6245aa05ec001050209f48b0915301224e92056d24f0ed202c4015907d00ae458c026934880af02b4875808f00ae066c0b6800322ce002c21f8185005641f400080650082039c9a487630ed22014408814f0f5e09ec0d580db088a45941a789290ada0fb202bc00b005641f485683c91f9e010407393490ec6308c02b40ad8016000c8b3802b20fa14dc858816c810301040d7400b8006459c005843d086e45948b480810762458a040d16d0102000c8b3800b22d6) (ReplayFast.packedGroup 6 0x2c409386970192035c53240c9aed202de05880b714ca032453480d7821a1a9467b40c98d2e02c205bc0b1024e038405b8a6b01620324b098a5b01de299c06b8a1f14c6192422e80f3230e040e1e2930a81e70874341954681df1a9405840e181621a940848a6681af02c43839828819302dc3358a6a816f1c5418880b70cbe299cb408a1f029a295205bc0b703e202c446586a514ce52bc52e8a5f29c2038205bc0d72f72296c5318119070502c60778a69016e040c53580b114ca03cc06481e881e703cc081ca1f016e03bc5348a6d0206055453181dd14ca0a5c22b823c82ab040c05b80ef14d229b41218a5b08ba0a5c0aa4243816e5054081ca1f016e03bc5348a6d03ba299408198e32056090a081c0ef14d2287c0ee8a650206115c53680b7047b4a5c2b5902b047907765df80b6820702dc0818155977e2992081ca1f016e03bc5348a6d0206299c815875330e6638c1b38fb482074a5405b40c98162299406480b681af03240f440b7820629940588a6b14ba02dc52d836d01de29a450f864f01ae45ec12a8a6681af040c53280b114d6297405b8a5b06da03bc5348a6d14c6035c22e87532ffa299a081ca1f01de29a40818a59054229b40aa977514d5055633597db02aa035a081ca6d04ce040cbed80d68207099c0ee8a6d0206143452a86ff01de07d45344267943e03bc5348a6d14d6194caf741f5a04e409422b8a28820707d40818a6d0cd6287cbed80d722f614c45338a55041207dec66918a83eb040c0eec0ef14d229b450f97db0c9208f406b410381de29a453581030233194c50f410394da29ac3798717016e227c3ad8a5b01de29a440994cb14c502de0798a6d016e035c2b08a6d14be1bf48bd982d08ea5b0c2988a670ad6040c532868f0cd635441c3937f2b6d040e0778a6914da0464b6d40b7820629940798a1f0d0a5ba453180ef14d2193c53697fd14aa299c104902b0bb6289c2b780b714c1040ebed80f387fe29ac05881dd14c903be53681f501e603bc05896c514d503ce0fa8a6d020607dc13380d701e614c4240902683ef6124333887d01ad03be532984901de035a0faca6d03ea07dc53580b114ca091e33495e883ef03bc52d8bbf0cda14bc94a8a6503ee12044a88bc1264614b20fbc0ef053207da0fad193020729ac0588a653092040c5318a6d2956297a084ca550412287a081c69714da03be46597f914d602c453286690d12612407786152f7103bebfc8a6b0162299433480ef2bd22972077d7f914d602c45328669250e226444b882f0fd203bc52c86952616299c1b384b10da229546ab8a1e81df5fe453580b114ca404c34a81f514cd035e52e8a630e72297cc718ce3091a040c14d866d01ae29940778247096103be35a848d0dfa2324462836b06de0db4bea882f2e5a345439d94fd116222d4084883910c627dc2de843901de119441287950ea222742ef82b281af297c06b97d48537297c53580b114ca19a449d92028207040c5328a6905360ffc0ee410394d21ce4c7180b114d6040c50f86652056299a081ca690536297452f8ce30e72638c531829d143e5f54327848d105e5344a7e836f2e5a345439d88b3116a1184081875b10c61aec2de82a123210a769cd8a648537297452f8ce30e72638c5318a5b0b1e117442e88bb105e299c65c8dfd14ca0d9c127c65f261507de52f86fd0e72638c53183ff016229ac2fb9319115e21a44178cb914ba07dc534824f0cda299c52a829b08ae1fdc5ee8a1e8537298c98c88b110ea1fb4aec8a1f0bb61914104862709aa0b1a14cc0b114d649c452a86e10e725fe4c718a670cda1bac181830f14ae0bb41778a1f29c6088432282090a8646320fbc0b114d6298c39c845d052e638c0fb424f94ca02c45358709049e527452e424f94ca02c4535870914b65c7c5328a63016229acbfc824e84cf299405897f914d503ce0798a5882ab0b44397410f86da176c3209587203a21a40aa40f394ca043c536826701e629a2133c66d276a1a3474c410f821e099a14bc6b50bee0a5c531851f06ce45ec6808a66852f0a5c530856f03ed0a5e2fb85230d6a1564a7283671a02531453341f7a88e090a086c0b114d6043c086826701622374535410d816229ac3839539016229ac297850d14c602c453586eb14ba23cc8bc8a5a816302c4534810d0d2e29b2086c71500e20432058c71500e200cc52d80b114da04360869952816329ac3268a5907fe1a9453381f70dea298c22e80b11759099e0fb823da2f6299a0fbca591d32296c11e8a6b0d0e27b41b681f6847b1c1c2989538821f17dc50f86a514ce191411e8a5b14aa2f4443988692d0a277451d410d94d62964087803314b60434533864313da585c1b6856b14ba43a4133410d8d2a0434534426794d6190c4f6961706ce0db4c3987d314b9093e52f8cb9048f20bcbea423d943e2994123824f0056295411e8a5d04ce58f45314267847a297494a8a670bb61c1ca4e8cef14d108f611e8a670d3a45ecbfe8a6914c6297c67188f284ab08fc52a424f848e29941278a5d06da08f43028a6710de45ecbfe883514c632e452f424f848e287c532929514aa3634533424794ca01c45354243a52a299a11fcbd129f257e211ec5db0fbe219c4388a5517a2287a0fbd44f14b907d652a861914d601c453283112d02053450f41f183d2))) (q (ReplayFast.packedGroup 6 0x4cc375868730aa513c5448a8b08ba58a4549836d0ea50c8e5468a9702660c8c195c8dd15110c8e3528a9502660a6c37583231516159c5df8a930566537451f96852aee1772191c45d053604cc911850f1526179c341866b0c1e0d9c6fe883305771d6c35c429d803a01b214dc13305360a745df8a9285370a6c549829d8566193c3228a970d2a2a5214dc63f26160d9c545813305362a5c34b984915362a4443e8a8d0a1e1d7214dc2b3151604cc3248a952fb652d4352917b151a2a2454d8a9108ba091e2878d1482672a6414e8a970576091c1958a930646227c3ad829d152e2a640998a9b0de655041a98a3f19760aca123c29d152e2a64191889f0eb60cac549829b08ae04cc54d88971c72091c5469777151e4864548836724ca2a245f487d115150d4e54c832302662a6c44b8e39048e2a34bbb8a8f2c0215ac0f1834286570c8c44b8e39113220bc1238a8d02662a6c1958a952f9e0cfea658a9086571a0c1238a8d15325964ac68a8b2e9e55a214ec247151a04cc54d8a9906560a74c24921915210a76186995115260cac14e8323113220bc1238a8d153258f4545858506c22a2214eca9306560c8c44b8e39048e2a340998a9b15322a44c938a8f053a246c5448be915150cae18682d72bba654a186c109147d091e54c8247061a2a5c34a8a950c960aca186ca99048e0aee32982b2848f0c8c44f8877113220bc15d8a9315320c3454b98490cd2091c34a930b1516165454a836709621b3453797f305650c36191889f0eb60c34544832b0667204c548432b8576532c549432382662a6c98e8a98861b0aec54985e7061a0c5631f949e861b04cc54d8a99263a0c345488c3b07122a3a186c2bb15261a3cc3442bbb2a601c454c4133953204cc15d8a928617158ca2542bb80e2654a099ca9901620aec44d8831060228fc86a830b1516165463281330e390aeebb480b115320c3415d830b15210c361868697152d0c3632386a515290aee54488850576235cca982d71b66204c54b42f385421af215dc0b105e62a4c15d830b8602617451f42bb953260dc54882f315262a3437b8587113220bc1858a8b091a12c41b3962b113220bca7e848d112e02c418082bb147e5da43aa869115121764060860f0cd22a5a185c2f3152602c418090d5147d0bce54c82f3060f02c41808b23147d0bce54686f715165d3c38d8899105e16140198a8885db2efc54542e78c8a0aca007c3f5001e529a165c30f2f690b1e6dd8b670c9e4c7444b8e392d960204c938db485831ab493f42b3858228bc05882f914460c0450e82fd144a0abc51888bd117e22e415986eb22f21a1cb789653049a3fd40ea81e3119a28d44b486e50bda5174519828714710ace15782b314610b060588301143a0bf451282af14626394159c071146d0abe0848a1d01620be4b498a22805b12442bc94472db622bc4348847005a561a09cd44d027102b638080ac82eb463c0ba42ad8df232ca153cd9d18990a96b40940a853b4474237429b8c9a1ae214ccb7111990a5e08a813e852b02445ac4267b14610ca12ac5db06da4ab2127d017297216640ac812924fd090e36d869b066508f617e8dd0840f19a488e9091040e0d140d987f4840f44740588d5d325d064e11f8192815f20bc42380ae83e30ccc19640eb8e4a1a0c07541e986fe56320f2c3f52dd6080a0eec6810dda179c6678ff5135104e609c96528377179c10381d112be605c9a0959a8327561c434888310ce38e4aa487532db658749be86ba82f331e417e8d4c82330824635800081eb184403d400b8aae002c36a8707072e04642ab86970d06537403d400b81ea62a44bf800b02f2224c4c5417981ea62a4005858b0e9225fc0bc819d131505e636c858b0aae1544339984c82ab037ca93948681eb1a5c4bf858b01ea1d2436f98d1032606ec5b640f582aa04642c5855702f239ac07a8c470a620464a40807a82f3065c08c897f0b1604c4149844f2d2a0caa0aac1190b16155c0aa85510a9a1b7c3a4950b280105563768557294504660de8119090662a208cc155023205e41a24155837a1124c54411992fe162c3f2811902a64c6c191898a8233155cc6886d929b90076297801d01622c8c070c30114a500760708ffd150203847fe850d0a422b6437b811915ee58e438b88990fc60e2c48480b10556159c45b814d03c60c041608a51023e17ac00e414da9860c4208cc0e11ffa01c4ad8410d8602290a084c30101610386070852b071e2bac079c0b100e25cf2070c5210a5e143407080f3071e042444c886901620434058830116462932086d69905fa01c455341098e3a586c14a40f383c6052c05880f306020be45269653152503ce0f180b103d627c4058830100e20bf4b298a4081c3143407986f702121c5c44f875b01c21ad429586a50d722f2c68541098ca61934b1c8a3081e7148428680f315620e0c326963915a903ceb71803315a903be17e80b081c303cc1c580ef01c24c2c32f92190e7214ac2908ab115ae0fbcbfb96e481e7038429080f3021200cc558410981de4862079c0ef0a42486456a40ef8e720384379850d0c9a58e455b83ef15c230ec38d40e18de61484286845d01c203bc3268e6d15a903be37981e481c3143422e97cb0a420e2cb1595a10ae2093c56b40d795d62b5455b8af718222bea064c45f0163) (q (ReplayFast.packedGroup 6 0x33c57b40ad84161bac08e863f0cd60cac0c380ad15ee6154067ca812cce08fa056c02d023a0cac0c3866b0e4218fc10580b1066a0a0c05680cf005a0cf4b788afb0d0e439c355832122420284c5292c52d0654bca9640cf805a04a405680ce82535e4c48c40cf8c325bc406781290d61033e2d197f1058102b638180cf06060c3c4ee80ad11fa2adc0fa824f15d62b8422e97b0825352046aa816902510cd653e98e50bb621ac43488830dd61ae4c2a8d128657047418dc63f0cd6082c56c80b114ee2b54141c2090e06176ca7d886a823b1a1c39394eb0dd63fd4992944f30aa1b7443e961304161864933833b023a4fc41708e4f05060d141818ad914ee033c56e42e1919a05c6c4893ba823b1b740b48171023a393c56c8ad515ba5fdc815420b8c3249c433697f90dba1c1cb5f87350aba158cc66924b0586082c88e92670592089c0f182e102d205c40b7811d068a393c56a8add060619145c042e18c321cd4c6682c9223a095c2b1855d222e3e6c33e821b0fea06cc7db867105c25fdc7eb42e1a36216d4453900a85934af49e08278858712149cf420baff20c320f7c301148d061e3859773092a608c1da82c8805b02c4b9d802d06a6576c51a81191501053eb41952e805b0d4c0168367029e061c91d866b03de0d4caed8119146107be0a78353005a48ec31f872b0dba1b84aed92392ac219ac17081ef131e2d2410596db11661d6c17c97d319e20d7c5f0420b8ad615c42bc8d2f1a52155c25041ef86a6053c0168367030f561c4338e3903dd053e1a995db066a48ec33592391a760d4c2ed802d06ce48ec31f85fd2ac248e4693831b2bb60f3c1e38b4f18d6053c97a8d34829f21a4441886f106a1ad4a7e8d1d070a34440a78fe90d7900b61a9831b0e561b7c91c9561005a061c693832b1a76176c5a7886b10de20d497a8d3529fa574468e4187a47619ac1a9802d2ac20b840c3831b0e561b7c1054187805a0d4c39586dd0dc2576c91c82c3123a59040c382f906be2cfa170cb4505863482105d2f52ba234bca798d1683df5644aa4402da476576c395831b06a619ac08c86df005a1bc437092392ac231ac0008069041657440f78bb1173253cc5c541ef8dd645e415581ef173e2e149118b9283df0be42ed964103de0b84808874d288e5b6c1a5845d115e2de4490888f29e6124a170c5b10ae22e541708b54805b0d4c91d872b0dc21b7caed92392ac21bac335811925ea2ea45cb8ba306020be458c8a9130aa0b845be802d17410d4e91d866b01620c0405882f906a61cacaed9239163a24c436e86e106be2d721a9c0b10e561b7437095db24720d4c4c98be305f233cc1afc35f2de10d4e97a80b10e561b7437095db24720d4c5038c492de264bc1afc1d51f7a4f64a504353abb648e458080b106a607ac91d863f06362034457972d25ea1cac37095db247255847228c372de20d7c940855d0f490d7e181830f294235e21a9d5db15e90cae335923a86372374195831b2bb64bd41a9923b247255843368ac916022bf457697a90a1e15c48ec955923bd0d4eab095db15ae0c6e18d95db066b0464159432391c62bda18dc32b14ea4bd4b9d833514aa0c8cab08a77063629ea19ad5db14fd0cae08f872b0dbe608a191d23915090c6e54085710a1e5b6c45d88af08ba21a426e82bf2d31031e2d888cd2ad65a0c0fd82b30a1e031c332831b2d022bec53e8af50ae208248c440c7919a07ec25484cd0dd61c9c38480c727766154c4840c78e4e1c240fd93c101f6031406387f70d650c6e058850f09521334375866d0cca1c8418d855b0646129c983432384ae1bac1ff855b2fee236c803803b2aca016c839431b891a143c25484cd1cae62444718b01157215c41b691f2861b0424523430783ce30d2176cfd721c50b2624a8ff0858707acb20429b97c201c45f341f7a91203c40718fa2839748fc94f961305ad03ae14d806f15360c8c0fb8133015a1c2438f870b0e462a545378a91151a15c405882ab0566082407582c924ba0d0408d40eba31a0cd418d90c4815b0acc0568a93026602c40f5830d03ee143414d86eb0d0e23747fa944f15122a3cbf68a8a815b02b4099865d03ee03ac39440ad952a072c54480ad152e5b1409941cb86462a440998a95015a2a5c0fb850d00de2a6c0e584570cda5fe4a4e8a8d15161d741b694df1525072e1918a9100de2a6c0fb850d026634540e540ad83ee0c8c548806f153604cc0568571039714a454640ad80de2a6c37d81f70a1a0c8c548829b0266235446896db115e22c445988b5105e20e443a875b10c6204c00e852915162a34a7e85bd091a37f405689ab009a1cec89b888f0c4a072c16193e083ef04cc1838a9305da04cc537832315220a6c19587270e121c2c1598a95151a082428781f686570c1c549866b02650c1e0998323152201bc54d83070ad615c42b78a8d151e1c2c844946728e10c1e183813306a62a5c0378a9b0e9a578c54a4307860e2a2c099836d06550d4e09983530e4e29bc3858a8d24e62a541918a9105360acc104835f152663348c5850f05d90d7e09982b306a61c9c537870b151a49cc54a80b111c612342488a8b151e246c20c43538cda04ca191c1330dd602c4180856329ba28fa037c323152204cc2988323152202c4ca9830100de28fa191c697061a0c8c54b86a5152a) (ReplayFast.packedGroup 6 0x1e0419540c7817e584c0068007099a004c20a80ad0566031c07280fb2416437c26884d5241a480410595932e7103ee1e480fb065503960728aed1592091c58040e58c922bbc56582471609031e15980c701b30364322864915ed036657a864f15f9031e05f96130162003405688dd0566001c06780c715ea2b2455c81eb06da143c8a891f5119a6242063c0c7158e23fc57d40bf801a02c400384cd0026105405688dd056618fc1e7866d07aa0f0c33580cf005a02fc2878ac7018e2b2205fc63f21ba32548ff966709b616ec15d8860805b00b40638af708ba2ada016d7a915f9004e05f866b0162001c056800d0566237400980bf0c7e033c06c802d018f031cb8a8aaf159621a4476402d81b2001c15988dd015a003400980bf0c7e033c01684cd1cae2bdc55b8ac70412117428798cd2305036657a800705662374056800d002602fc31f80cf15fa00b40f58ac915725ea4287836d20021a7c20740cf81622b145768aeb018f1c0424684cd03d6395c15592f8805b02fc009863f015a003446e82b3000e133401680b1158a123472b8aeb15da1c14af2402d800e133401688dd015a004c00680cf03c611246db8345060602c406c811d22b2556406340d995962b1c564933705f22b3c8ac80ea819f001c26688dd015a004cbeb81411bbe087c05f83bb060d02fe009800d015a23741598007099a02fc06782e1044d02fe00980ad11ba001c26680bf019f036410f8ddf07c102fe00384cd11ba02b400980bf2c260acc113929d2ae6501c9dd8d430c1a07440678ddf127d033e2668cbf07c102feb098013015a237405f80c99bbe2f4a05fc6910e4e1b74307837f000e1334be083e08027004c33387270dba57f434481ad29b21b8400384cd06fe4244b0484730162033c0588007056602b400680130cce584c39386dd099a57f41bf90912c1202fc1d8845706ce1bc4c668207195a34545678b01150a123415582092b02186c8c540bf899a499c33384732bfa0ec4c6680bf0191033e99f8175022103262668cad099e1354176825b068902fe266946d195a133c26a82ec8027003446e82b3000e133433682e1002600e405f401391ba00340098007099a19b417082b3072a008c05fc21d044d004e00384cd11ba0034159866d05c203941ef400d817e574436f92712bc6033c0568013017e5394aa8812b005a490400384cd067a06ccbb685a52ba212640b08f9f11ba05ac36f87270ace5c641598aad206e06c45ef83bb075e10d4bfb800d04ae03220d8c0d91cb2087a067d5e3017e554409590e72442004c2b38cc12de22f3c06440bf858202fc1e78013000e13342b3971905660ed45ef40bf8026159c016872709721b8436e8709072e608ca9280cf257a1e04991837d017e5de4aba8cc120c2072c17481e0819f001c26682b3015a004c3938709177e12e4c11811f0ace1bc4b09971903620ec411380cf040a637c0c3925d02c206cc0b582711b46624c5f980b103ce2f5c26682ab2de61f843f482cd2fee453c26a914683cf079c739817f061e648a0d8c0130566001c26683e101cb036411340138ace004c07281b10989039600986df0e4e1824a2740138ace0c6a006d551005a001c26685672e3212a415982a5066a0034801918504524702006c26f01ca517c19e816100261dbc84c800d069a21948de827f23010cd68248fa504524162152cff322e608a48d9426f81ca01fc009834d222506c6306932481b3036438486310e4d02b62b186eb037a02b41528b39037a174400384cd0bae2ddc056802d054a55ac2418345224206949b5917b2d021bac46e826f066a0acca72839303610c1e5ef82b2854b0cd418381bd000e1334152917b056633045ef4335a57a5994c4c40ad837a175c24180ad1b1e0cae9e08612815b001c266866b065645ec37593bb27be23740de85d70906001c266985f0cd60cac8bd93bb2abe1c9c36e8bbf015a6262195c307037a175c2418025247e0cac335837f07bd0cae0de85d70906009491f917b007208741838007099a0a9415988cd17bd0c1e0de85d7000e13348bd82b3060e03641dd83bd06562334113432b837a175c1d8830730be4a74309431bade207ea183d17b000e133410583af08e2173a06cc21f01b241e2160d5e331990a967d098f70ba1093ebec82970dd108fec6f827284171144a1e86651149001e00382b283eb19143e241ef85f202c20c3c2212d3a3fb208ec0b102230be40754007822249cc0038ad72ff2044608897fd000e047408841298602293a08ed7db0162237457e8af50e161c9c0c38ac903d61c2c393863f15720db417c80eb0602293cc7297a9081e0254a404111800e04443328ad68223001c393870915ad015e0888057197904460f58306800f082c05880070602294405881110cd6001c180863f147a0a0c5264111800e02c443e81ee819f330411340adadde4eecb9a986b2ce61842003c02d015a4af40039613019e044408e40098012403208ed7790d0e0b22088c33d02f605cc98b9116819f584c30c820b1c924d2a003c31b0c3202b495e82a504ae082c058870b10fa5f6c0c3863f07aa0f0c9379027019e044400385db10d60a0c4348a7b1106204c5394007879e4af45638007041229f2003c007156e2bac22e9171095e460a003d083000e4204a39907e822363640888ff0819f))))) (q (q (q (ReplayFast.packedGroup 6 0x2263488847010e022ca278de901120be44d29491134d0226043808b040d021644c8847103605840958087011601c40a682572d0e0214044969302f2513c6f482f9040d022612b968712e20be44d6832129020934178816902d9021644c814d025601c444b8e3910361fc404580850376263450a86f9011226b439e8303290206c40558a050816274a044c08701120b920ddc14d112e38e40dd895d12f60b2cb498960837704ac038814d04ae2264b43881b05f25a4c0bc414d810e04ac0388899108e022c105894f2d0e179c0dd8311029a24d44a382f9292224e42ff894883771bb444c8847010e022c0dd89492922251c10f921d1281087e04580871132211ca4889471036526ca78894a83771bb444c881b03762504a4d925f1295082e180895d122e0ab4095420792da52444b741ff85f624d20bcc6ed2ed261344d0949b152105864b2968b02c2271cb49968c82c304ac4c086f902c22724043808b0c9a1c6444c8847043e02044e19491164626fa0b0c965060224f40b086971399058639c816112ca158ca6e82432d1905860958161019a271a0b0c96505f2267cb49968a827326d409c8a10825705844bc812b02c20bf44e54161825605840bc81ff05fe5a2c49a41ff82f25a2c4b241e1882e536a0bcc1e1290205e40f041f5935a0be44b841cba92227820bcc1790396028404181e7849a0bc41948b6c82f302ac043808b02f21a34904970d03c207d4b4981e713a226f44e794b70ade213445a96971305079e0f38087011602140ff89f9158a52441b694d683ff07fc4e182fd12dd07fe043808b010a52dc2b7884b109a207445a840d06da26fcb4b898683cf271c17e897083c3087c17b88d482f302ac0f081e7041605e40458085040e20640ff420b8396028410580ef1389082e0418087011253043438c5b049a1b9490790ed05e20fcc4c890e50b6e43c20f3c087011628244e48a1b13fe52dc2b7884d116a5a5c4cb41e18396082c055855d047a07844e4808103cd091e0d28a1283c302ac04380890102087c12381e121da43cc135828b28de0d0a0f0c45d03c1091e055824708ba275418489a0848f1bac043808921da09b47fa423da41e5f5c9ca421f933e0be44b2420b810205e20ffc40b03fd081e10389c305ee269a103c845010e022ca5b96fc83eb07d44e641ff83c226f20fac2fd12f505e64e282f702f1079e17b89b483c30bdc4d041cb82d25bc209bc5630a621742095c12b026e05d6298800682c309a4a7541378256020c0b0817512f2613c36b81371f7a1a1c12685ee82c325e409582f9137205840d8d84f0db65282095c12b11ea243c47782690362513c47241b18162022c043949110962074003850d2daa0d9c426848f0dd602148bc88cf11be5d5420588fb120e14a4a6488eb0bb21b4a095c12b12f2020c0d884a302b20c044ad824d2ca6530481a805b1f8d06d60ac855d010e022c04487371dba19f477141b1826e25e20bac97902c30c044ad413785f226e2095c2692e19032e88e80ca81e71b8c24d8497093203644b481b500750336038812b01de033409b817500660424bc5889901e606c45fe816117fd06c6423803300e206c4bf081438102050c6d441b1908e01c40b081b11a8e02040a18db483630be464240cd82ea03bc03880cd0a262a8a066c07101de04acbc58aa301de01c408481b1148201c40668899108e05d40778aa1028752640a19212836301c4591868a82eb04ac0778071153d0336bc880cc82c31bdc2c285112525050e0a283e518b504ae0778071021204ac59187d326120d9c4f68c088257050c095807102c237546de86c90c8619346ee86951bc10586038810902c22b145ff82c700e2058437986951b72176c3218071006617dc642938b16c90586379814300e20db44f6816102ea14549438899096e21a441784c9057e29a434a8c8e82eb374434a8dd282c3193498e8899096a02c20a1c071025600cc08485f701de36c46d58bfd19f22c8c6d28515250e225c71c81431a8a4cac9e698a70ad636a4b708daf0c861d7c5b24143810230ec6d4412b806601c4352812b1646050c058816105fa33aa0b0c9ed0479050e095869716461a940a1816105f201c434b817503621b24321864d1bb506c60388d471c8e36e20bac69705fa05860388cdb0d9232c4642931503c60bdcb298c74828701c4019812b0d4a050c6418ca1262a078c17b8b10828701c4019814305fa33e20a1c12b16461c542fb80710d4a00cc34b8df50df21c6444c882f05f20bf46d28d451b5e5d146d48bbd281d04ae0388033021204ac03886a5028600cc0848c17189227b41b3836d0fa62b120a1d5af00e2190c4f686c906ce1f4cb8d412baea62f0a066c38d0946056414a80508197024404980cb019a506207dc0d903fd03969a1827881b300e434385f50496033e9ff867e818f010c4a640bf8bd20d92056c06300aa0f6a016c16f068d004e0cc8142801b0b5c003d5e300264af403a800d056602c405f800705864d2c3c093c101ca4c9c0159783025219140fa9151228241ec104939c800f02fcb098013001a02b446e82b3000e13340638d131a1600b406c80e5018a564c10f80cf0ae203ec57e8acb0412540a07dc6492f51033e577864915d900b605f961311ba02b406380b10026003415980071c92039401680ce81cb) (q (ReplayFast.packedGroup 6 0x1ba04ac52f000e0254ba086eb163d025629780070dd60bf41808b1f1805016e14f8237323d011e023826104ca3cba023cf0304ba3c1201bd04d1a7a0984897402f857a3ad2010c2ff006e06d40238441087e00bc1dc805b0cfa19e40598021261e04fc9c3809480eb0d149e1402184ae008408a811703c201d437440b38e4613c493382d880eb3a8c79a825d1e8d016e33e91a904ae465482f8259047a44e2017c02f0772474a017c3b9236a016c01780210202045408b8113021643dc845807509e205047d080d5221a4ea44db917480eb3df412b86e90cf6466c12e825920da450c07b8fdb27924e948f7860723ca50848fe87a10ece51ea02dc3b9236a01d409f83b9236a3df427284f10166466c12e825920da450c046805b0f7d02ce98780d1012b14a429e4075877204fc27284f100ea466c33d83c506c901d60128f7d04ae097412c906d22863f6c05f93c8808f10fc03a8441040e025409b91bb086a095c0598091017241c4132914903a2034488880472126042c9584137b2c245fa068c195242d02e633a828d0cf6024407b8fdb258e4e140cd911121f64d048a4822f26d2424c02c94db021604b4bf281568167095ca0091a104ba0964838914900b6649434286ca812b110421f82070166095c1dd80951f2a3d3411a867d1e764d8c12e8f13047a3aa204ac6790cfa110421f8207077610d42b580b9026e0254cb080d1045208d48c540d1a2b6471204ac09501a104de33c813a81a3415c81f9105008e4214085952f0ace519c0bb40b98cfa095c0f08417047a0084284919728ce1574a7698d7027a1a540ca959d241e04dc16d4095817210d42b5809520ea0344208906b28f61d8c09d903b037e519c81c41bfa09e4da48429335284a41a209dc09301fa06540ff941d043d034683a903f04ae142429a9467207203441d8906b261651ec09d8763210a1e74ae24095816602e412e91a5041614241d88094836b00dc21f856b036a43641dc90ce836b00dc22081b5048642f20dac037077242fc0da8257048906d633e90ba82774eaca97403785fe10fc220843b016600dc86e90d721a204ec83b81bf036a01141d990cc837f0d6c0498ed331ae13b427185210cf25eb494290a72fce40bc13081ca836b0efc0da90de827710ec22090d1087e435c0598041077e437c09d81b58c3218ec857822d256a07d209dd8d7077e437c1d9852926164e7c5d94037887e110421d8037240a47fc1ad813b09ee13fc0df81b5212906fe0498f8d02164a148a5867d234609648df41b588763e3421f9205036a44540ff95b4836b010405c89b28277110421d91ff087e4814c6b86370c663e341274037888210ec01b91d523ee06fc09d950f21f2633c7d0908d259a443a09dd1f7087611047bf80b90a4a519c87c8679188a045409d930f01aa479c0ec91770cfa467417881c905c62a442ba81b4837f4c7c7bf8679037e45dc31c824e837f0a5c7bf81bf2fb218a20dfd50f21f2480411698cf1f4242349b4910e806f13bc21f843b086a00dc31b8633037e3e1c12741bf812610d401b84ef0cfa1aa4bec84ef3196543c14b82f5086a10ec01b863b017215aca2b86ef0dd61ccc7b48ee51e723c9c299854f03920b8c0da85d31a9206fc9c2424584ba0964818823d2151090e121867d216d090e12b825d04b240b4852823d80b6078210fc35d32b2635a04ac095207e09748cc94e528f61d8c3ce821f210a042ca97421f8a6a5714a3390ee8417097401f83ff08224664a17947a840f47e48db820720de097433e919e840f095c0f0805b0cfa451412c919e83ff04549c341f5a5e6072e33e90b8806f13bc1d780371901011e0c29633008e0bfc99c416f868e562c0b78c6b1f9a0aca0b7c16f118203e491f937f06820b241388735262e1d620b7c6eb02de53720ddd445016906d614282450fe60c5a0d8c66f0c160f6a0c9c70d0e0e2bfc1698179b19a04920b4c2f91ae105863838cde829b1c1c04340e1888e62ba043c0b10222021c57c80b12d260382043c087160e03bc55580b112220c0417c8a53026604e61909481049a5a2405082f1033e2db2043c0b1010e1a1c070408781061ce42fb8087160603bc55580b11222242c18082f914a604cc126965330962a0c0f1808b15fe3954ad58303041206c41438af08257020c0c9408b849a4fea043c2b301de2aac34a8aff15060b5c08c40518d12056425186690bce06b46678050810b15d4b5e408381620bf40b0812b00e2021c042808302561a54480940d125902160438085055d021e483812b02c2020c045807112e624b40958083011625cc38c86471202245c043868305f217b431f81ad2cf60a6448f96e3019e25a499f408b82561bd448086f30df21a944ce408782c204ac04386f90dee1bcc4ae8989133a5eec17c897c810f04ac043816100e2020c4b9871b0e3224b437686832c72249428a925f1255021e095816100e2021c0418a69132e1be438c8a112c560e1c17c813912a9021e0428161025601c4651892c810b04ac041940d0d2a2402041c161010a020c0a68087011601c4095408b83ea09a40da40879132211c095808701163ff403881cb13f5053609580711421022617c8a68810702240a681dd02561c540418cdf063a0c7c699414d92ea5a4c4aa4089913202240a682f903fd053649c830112c1) (ReplayFast.packedGroup 6 0x334c6338b3519b211b463d411982363d4a071cd2d1ea502761249392812f186408c408d81c609941514037856a55ba001c09f0d2e000c019871500f60b4c04e80371b3a00043528bd92b5e082458740378d06179c376930b2cf606b4a74915d267e5c9435591792b8d00cea40808d0142079c0a88b6c8007025c09297690d4a027c0198697000608f428a825c8007000c12e86f90e36227c3ad8b6f1922204c01b400380061c6c44f96bb16de00dcc2c875b04ba0bcc630812785f2339a001c6f5000631a204bc033019a027c6464037812e0bf4bef40338d2e00cc01b856329ba027c352985f0e2a0b6413b40378ac61a94c2f8baa806700cc0938715013e0b640a1813901220234ab98037126d04e60198139029a227c3ad943505261aac2c896eb25b90536352871d0e3214347e1830a82870c0404f981a82731a5c09c4127804e52ba019c6972996064c09381390c9a027c0a18be9006606cc18097528287321c1808c008273027c6054127a996027c6034125813e1a2a04ec6d5024a613c09286d502c2027404f814d024e050c386870f027206ce603972f17d2321a09cc69715490276093814d02860494005870d0e1e1c1c3788aff08fa04e412781b303da1a5c04e41ed994a335c63682550562456463f4139829a1c1c64982f718fe04e4606414d824a1b54912814d013e050c092800b0e1a1c3c3788739036607b4288806f15ae123c0fe8c070c860bf467d8da7055609520fec1250daa613a0f6c1250daa613c09281ed0daa25620f6c1b3029a027c0a1812500161c3438786f103fa027c603871b113220bc0f6864d0bf638c20f6c1ed11d248f46098bdb0bf260220fed64f180e2ef4ad741b3824a1b540b0c6833099050e3838161028630b20c9c09f2e350586092985d024a002c383870d0e1e050c57f847d196a346c70e88e31721050e092809f0ac61b54a6e971a824f049436a9224824b049404f8127153a0bf40fe8125013e049c378871b1132211c54e8ac5019a1c343878ca9195e32c434b8a690c8e050c64b81611956484c46983e508ae15a49454143913e1d6c1798b2c824f02c4092809f019a050c6a781fd024a03341418143013e1bc438d8899108e20bc387812726520bf41424127824a03340a181270de207f438d828303260be435a873900de030438687451b25064e04f82fd1b59050e0588283024a1bc438681fd013e049c38d8899108e20bc38781b309620d9cb15819305fa0be4180814301820974b498c04828736ac6a2814317f906ce2468ad70c8e064ec9d82fd0182369a093c12703fa0494066828303260bf404f86971b960be43a28d528327027c38786f1091e06cc34b831114d2078c38d964f113220bc17c84b106ce58ac17e81931ba506ce247809f0e1e1bc438d8899105e211c25881b3050a0bf409342859b5a37042b6896b242506ce04f8d4e832706cc6e141618dbe1d04a534125824a02c209cc6e10e865282092c70702c204941808c4b05f25a4c5484125824a1c1c0fe813903261edc38387452e9a303435a87070e1e30e43708df7028a0c043e094ba8327064c38396cf0e86337a0c9d69302c104e6bb48160824b058434b81930e0e34fc50c8a350e1a2bfcc1a812505a604e4bbf41938e0e367a0b0c707050a0a1c5d78d3902c2064a143c7071b2d0a16143828b0e0e2e443878b9d055607f414287070e1a2bfc2ed86f12b050a2e383870d15fe1c3c471847d0e8a1c1c3868aff11c60a2c246970085171c1c38796b0850f1c1c3868aff0bb607f438786d5169a346c6928645203a45e4687428597060a0e36a917883fb1c3c383878282e307f40b842718b12254a127c6a5049d00de8268037207a414a127c27105060d04190925d013e2bfc627800104122d84127428385ae09c660c828306425e4c138428398324ccc138c1b916d909be45390528367244ca4c941f11a5027e38a982b013e1d5c19281b9308d05861908160813f027c0d9832507f1027e137871504e215a49d789d705ae027a138cc2904df2cf40dc913116d909b6b4182de84d3333c4d441038cce040c0038a0282071a2433381030d8902de17c80b684c31a84c5090b484bb5bfc058424f98da082459d400d8cd21fdc7ef930b078a0032125c303294109162b7944684871904141423dad265b2a10fd79f18c1025e5a98c728107020c04b420b81064f8a103c083124507fe04193dc826b020c09a41f5810661f20ecc08321c1072e04195d4837f020cb2141b58106553200dc0830035066e041874a82ef020c3c24157810621920a0c08325e104fe0418750827b020c951413b81064b6209bc083254900be0178f5c822f115444441159322406a089cdd92da636f2084c56f0af2347a05fd6f7198502e600382d080df01bc572869715d1025617c8d8480df2ba404a806f017e5a4c05880b92df502fe574809500de02e405896f72df6594c0f1931505fa1a946e440b9816202cc05c80bf016607bc5488b570ca64354bb48d691ab614541c140bf816602c4a6580b985f201c46c040b386425e4c09c406f812a2ba4058806f0166280409c988481672ba40378dcc812b042404a97510161025657480b100de2ba426582f906022fc202dc20900b501be05882fd012a2a8435280070a520acc53c8ac315a2123457183011492238c570969305f2))) (q (ReplayFast.packedGroup 6 0x3c2cc7e967113e63c3c2668f150126265414a4079900a01940e380791e8e3d141a596710336133426a810125ca3b1a03cc6ed045e03a413e825900ee1dac3ee82a3066e01e202ccf511e2e08bc074804300b1018601a80c9001207c41dd83b11ea23c5c027822f01d2016603b87630eca1e449648771329a3cb4158828f1e2e3d4402c80f727223aaa02cc0911a0a50e49508f971db251ac7744035819200240f887330e62186403083bb076265047a88f17009e08bc07480770eca1ff401a98d7075e3e2c012834900b21a4c257837307fe101475580f729b6436c4d1827280b31bbcb77403583e201841d8804f01920eec78b8f51045e03a403b876b0fba1d943b8861900121ccc39884cd13ae0af4349808d01ee016401a904322420a62046cf171ea21bb4375873104f23aac03d8b2918520ffcb1140359ea203a411780351e5a09fc82183370546023412b991b1d5500d636c95df006a574a030c0c903e21ccc39881131ea23c5c1ef8f85045e03a402181bb099a0af449386931f16018414141bb82260f7c0f88f170c32002439986d504aa11d49c195df03764f649fa92e08227186413340c98dd61bb474b80c90c3219ba064ce9707763a341e38e8b03e23a047498e850012032474182930226088cb234113ace263f44f983a91d1e3a5424181a5252103260f88e810dda1bac39880c908ea3a1cc6f827304ee0b4a064c0090dd61bb474b866f03e23a0474986d904aa057c99a90a08013032400483d11d2d002606480090c321b5c36a811307720f141e8863d1f0a3dec7a88291069608bc07491fb0ec61dac40287dd073a63f42208f8b1f2e024c4ca82891dfd0a7e7a3994d1e45044e06481f107a23c5a064c1f10492002414f8e851d2e0324111862f1d05032614f8e97078e3a2c00480c91d1a3a140c1861908ae1bb43778a350c5e3a0cca687c3101e27ccc7e96711d2a3a3c26a84d30752024c73d84750906172c0d183451cfe1abc931995d02250a7e06480090c32010c14f8f471f0a08bc07480770ec64b24ca6862f1e450a7e02180090192186436b86d505760f1c7a88f6f0c7a08bc0748281053e0a4403b82af01fa1d8c7cb88050f7663f47c542bb8086002406481830c320f7c15d8f45045e03a403b8763259265343178f20855f064415742bb86960aec1608225057d0b06021861900fa1d8c40292c902720afe3178f1a85770d2c021861908ae08bc0748a3500ee1d8c40292c913e663f41cf84d509a60ea42419263027218bc78f8f251e563b1404985cb03461abc1a28eed06722dd20c1c6191f2a3a4c7a68f81078e010c11780e91eee01dc1a58763100a4b243178f2902730714ae740c9801207c41dd8e971e2e3e54ca083ad04aa3c5c0218f5101d208bc03b87650ee23dbc3998731019204e434994652722136477f8eab02c63ba209cc1390b96582c7cb84d11db104e60218f51045e04e47b740c99e2e010c7a8822f1ede1ccc39882bd0d2603240b58139a8ca3bfa064cf171ea21bb4377873104f23aac1329623312a3082004c1f10192099c74b8f1700863dbc00485cd1dfe0ee40c14009827207c436a874904ce3e5c7b781911d2e3c5c0218f51045e0a0407482af1f0a0ec400482b189ae3cfa157c44103b10ab607480df1e8e05ac26782bd1d65032636a81390e92032436b86d502721d242358731201e483c1ff81f104ce3a5c7a88f171d560a96117853b2c45037e07480df1d4104e636b87310272111c2b581f1054a013c1338f7b1d2e3d4478b8f6f01d208bc14082ad01fa172c24483ff00ee1d8c3b28767100a20443b887fd2c463aac9078f8b069a0dcc157850d07723e1464e979531fa4cf40c681890e022122157c7330e623e54257816b0d250ab61338f511d2e07c478b822f01d23dbc152804f0dda1bac77f834500ee1dac3ee937904ae01ea144cf511ede0ce414086db1f724de40468f3f04ae3aac144922d01ee0384177418383063d44140822f01d23e1403b81d90ed610f43ee8f8b1f7219f479f42678dda1bac337404f84ce3a2c0278e80854b0ec41e381f11d2e3d4478b8f6f1f0a03a41178043053e26542e58ddf00ee0ffc21187651d561dc4b11429f9d2e010c7a8822f05023bfc0c1829f087a3e2cbb392e71d550a7e74b8f5101d2076214cc6d70e62279214bc22d04563a1214ac733052606946f9811682871bb40a1428b8dda1bac3778f451d6612bc56382d5010d0a1e0e798df050b39940fd41f18dd60b5c0f842838dda1bbc1aa8411072907c60f88f5501cb018c37686ef0e6207ec466947d072a108c07241f18dda1bacab581fb1e823a1c02281f11ec219bc1dd86191eae3464000822908565d8c3b1843d25923d64979867d1e6107c67a0823508fe1bac376950517661bbc141847503e22ebc5c8836d170507c637586ed17661b6c37780030b5a1aa460e8b4103e23d4a141c6ed0db61bac37782f916e6000c0668c1d16b509de6148b2884cf01140218f0a84bf3cfc12f8f1684bb17c4b8842558dda1bac377821517120ea40f585f11c81092637582d71e0d08f631e8bb283fb1bb436d86eb1ea63d7c895816083db203c0bb41e784ce0b7a0d9c87b005d064e36b863f2f7d058668180cd19fd054639999350b25053637686eb1999050e3758bb282730244049867e824b1bac16b411b8dda) (q (ReplayFast.packedGroup 6 0x1bb43378bb31e7e072401a8f510dae1b6c377873100060044a1d82932942225c43f87c90fd24c5417e811a80c300d437686eb0e623c5c13981f3165201c403d400f8dda1bac3988205001e19bc5d982211d2e3d4401a80611e2e09cc1178b29163a338458d40618dda1cc40e78284806b1bb412b81fb04bd003e0078061001e18ec01a801700121bac376807b03f61864377862f1f223e140a68f170872000c16f822f008605fc1ff82cf2956573201ac00f006a01863178e96806b003c01a862f1f0900d60048035008e10e4004881f0c320494a3a8f54808f1bac16b8f5a806b1cc4023823e802f04947a0400f824a3d0431f86190012003c00b86b70c763dfc1ee8035008f018c9c04035846a207c37686eb0e623c4402194851f0e5d9c753827904ca1afc5944017801e08d451a400f80123a4435b86ed0e6228d411882871d0100260f880090c7e003c01a83df008e3a147498e81002e08c402c4047801e002431f803507be07c40238f4d1e0a3d1411985fb00b31bb437586ef17662ebc5c583ad2db9011e00780090c7e00d41ef81f1009e1bb437586ef01d208d403b87632592011c02c8bb30c320eb45c4847500c22ebc5b58b8306da3c2cca68f2080c31bac16f82d3022d016601a800f260a0182024c6d70dde1cc40018d2a808f07c40078f13008e3e2433e84d71e75011e0f8800f1e26002401a8f770bf6013c074823500ee1d943fe863f07be111401386d70e620f94afd834d1d520dd407b83ff09123d7402380d5258d011e013873301b6011c2e881b72785011e37686db132a34148958345191900d600783b100b20a4401a804700923e22023d7670822011a024c00f006a3a4c7a681f11e26010c1d88f8100124b6c30c8060806b00241d880590522009c01a804900f202340738eef132a0ab47a740798e6207c407a8fdb04e600241d8800f01ee1bb43778079271a012401a80590522009c0808043012203243b487af022604dc7c18ecf0c3e034477b4137888e038459b848882271bbcc35410187621bbc786975f019103d6024803503e200241d880df011a03d47868e9b007e032207ac04301221d943b880c927223a8a064c6ed0dd60de496d408d83e2002437686eb1e8e3c14119804306f2521203cc049006a07c400483b100b20a4400780270c7e1bb437586ef07fe11d4211986701be05f403c8f471e0a08cc0218927290a1334702864104b901e606f823500f23c3474d843d007e076496d8927050218642678f0927ea3c5203cc04301221d8c3b288110ee2588c751843d069e0faa024c03503e201241ff841108463c3c7a482a51d49012601a81f100120ec402c8291004e012407b97671e1e3d2402180910ed21ebc224848901b616c44cc817d2d423be2024c03503e200241d880590522037c0238f0f1e923a9411891fb26624e42023c7330dda1bbc1aa8046806b0ec402c82910e661bb437780351d1e0d54bb38411008f0a0cb9a955d223e05ea01ac03500123a140f88e810462003c22480270e66011c07b8fdb0912036c12b85b1133239fc2e88ff7034a3a22023c3b11d1a07c47408e8500121bb43758e7727221dcc977837931f900d61d88e8d069e10f40f88e811d0a0ffc2118e772c4601243b7400f83e21cc41dc8059047e003a00bce810bf63a2a007c3b900b2637c1dc8059052211242868009004e07c43998731001e506400b803501ee483c0f080db0b9a00944a18153150d005e00487330dda1cc400b80792436011c181816c80f331543268c5c808f1bb4375921b17d601c414d830f17e9005e37580090dda005a007c449001e0ee4004802703e21bb436a86eb0dde000c3a4901f00f62ca419b91211e0a3a047868eeb1e063c5406e80f704fa019411a8185088204dc01ac0471d423a6c12c8e9e801f171c1dc8059052200d403086a5088e1ccc36c9559001e1692030c14300110166004863f0dda1b5c36a86eb047900d600480350b8e111c1e283b9004e18fc36b86d50db61cc44ca80610b4644acbeb8bb500b2483c33f91d1245901661a280090c7e07c436b86eb0e620162030c6eb068a0024013863f03e21b5c39880db01ee016613c80f4806b009c4c8901f01ee10c2004c1f1001200d41dc83c507a2013c7bd8e971ea23c5c7c280910ec6201402c84cd2ce2504430c844127ea3e5a02cc03507a23a5c0f883c5009e3d4478b80910ec6201400486eb0dde01642e3853280b30ee41e88f85078a3dec1a587330dd61bbc3988f9708820e6c26d8ed903425024349829313ce262c2994035889207c437686eb006a3e5478983bb030619ba01ac0c9001207c401a806100b20f1c0278079011a0404089876302723c142158f008273024478d822500f9044e40292c9022604e4117994d09ae3c62089cf051e023c0c11492f2811b044c3b188052592065c149808c832f065c09ccf471e363d141a582250271065e117994d053e3c84c7e967113e63c942668f2b01260a5208bca0f00023c1cca68f4080f307c400480c9006a018402c83c7009e01e40eb92ce8227626c77780911dd5040607e89da80f30a3c1e3873104e601e43b1824931361ccc37686eb0e620244777819713362ca40f3807a812308bc4bb40798e6209cc14783c7100a023403c8f331e6a59c44f998fd099a3cf479b81a50126262c08b408d9e1a) (ReplayFast.packedGroup 6 0x3b1c7698ed705b610ec19e84671d962084140813480af0024a9f8011001e1ad437586ef1d0a3a4474a8e7b1d26005c21d83bf1d1a01ac299950f0b6239f4c65846703163a24410828102ad006600486b51e963a1431a8f48802304bc004953f0daa1b64acc800f001254fc376801103c655ac0fd88cd1a32095c01a801900ae016434b87310d321b5c34d86d50db61bac36c92dd115a4d5470787f50cfa612a02cc6ed0db61bbc0018059197a390c17c921b049635da02cd3150d2a2b5a02bc6eb001e0024a9f863f0d6a1bb43778f8f1d2a3d3c7c18f2b04fe10e41148b0d21a62e645ce8b870c4223a200cc0092a7e1bb400888cd006a07ec12b8d1900323a547a78f2b04520aca00cc067031e136c00c403588a64f9a00cc0090d6a3dfc7a38e8d1e46005c21d827f045204f2008c00f00121cc4a9f86ed0dd61bbc00882b300c218bc110990d04e60064594800302fe61ec26d8f47045e3a3200ccf1509b63c32008c0092a7e198c375800f001254fc31f86ed0dde00445cc8b9d165e2e1c0018e7511d22de418087cd16290046004953f00ce003c3988061044264341398b09079600447408f111e2a3c147818f0d1e16207c0c7843b168e4bbc94140118dda015a007c0092a7e1ccc36a86eb0dde1b6428685cf001e04bc282866317120044c6680608023143436a86d9001e04bc28286ef001254fc33186ed03f62334be083db015a624405584e0801f00440078017903e03c474240118e6614342e780092a7e1bb47698f8f00223af415e84cd099e3dfc3318453075e18044668f108023042c377986b0e661bb437586ef0e6254bcbf38f5b1e22603413c82db05be2ca2007c50d001254fc37780111d2a003c73d843b0b66005c73c810b30d65f9c745807f1ced005e15e84af099e3a2c1da8e8c8023005c00888250ece1ccc28685cf001254fc31f86d50dd61bbc36c8783099a141428081251e8200bcc9e810b2a5e01140488f06802f1bac16b8f5e802316cc21d936d0011003e7498e910dde3a548d585b31589002600780090022186400c8017006a3a147978f1b103e4bcc96487630dda1bbc8fd80771e0a00f40209683025a3aca01ac0170032004430c800f00121bb4398807903f65a0c12b8e650046070c01a881f011a3c9c13f994b0f7a4b243ec876305460cdc02c408d903e1cc437681fb1cca070c01182572d0628d430c87330dde1adc0468337017601dc020812d1d621a4c586862d1d7502ee3b1876b25921f74ca582a304fa3c62046c6eb0e621bb40fd8e650386008cb41861900b21d8c964994b05b6000202cc6ef00ee01040969274806b006439886ed00f207ec73281c304ea005c51a80110c32003c0048e911d061adcca58e970f8618b440780c8802f0064007800900c2005c19387310dda07ec73281c304ea23341148f271e3209f412b80351e425dbcc9c40358dda1bbc055989080330024376803503f607449a0825728fa018c00c8f4b1d0a3a840468f448033006401a81d128fa018c37681fb04ae4d04007800900b208a47938e9d1e420236203956480b3002401a934103ee00640e8947d00c600f437681fb04ae004400786eb1d223a0c73b8e8b052e023200cc035268200240e8947d00c6017c01e86ed03f6095c008800f0dd628d400c81f700b23a4473b8e8b0d6e0236a2f84071d2e326c3168e8c80b301640aa8ea680b3186435b80591ef63c84586862d1ee1016630c81470ec61d9440287710e9e517c755862d1d4500667a58e851d423d1400c8146806b004430c800f00121bb436b86d50dd61bbc3988061146a01e47a58e851e0a3c6c02181c500b218f401a8f5104ae09e40c992ab03e60e9c3b1864d0bf64b245b58b9d1e8a084402e83b301760e547a683ff0a1e573202cc0791e0a003c78d8e850086002440f8f4b0dd6018451a80110c321bbc31f805904ae47ec10981f30ec61d9440287b32a965704155862d17223d1c167874f111a1c142468351255901e60078061146a004430c80090e6201e40468e911d061adcca68e970f860164316880f04f2032674698fd0e9e6512046c011001e018451a80790c320024398881f011a3c9c35b8f2d00b218b413c8f2323f61d8c40293610e9e3c94bb38f20811b00440078061146a01e402186192c4e653203cc619001e00247408f011e222c3435b8f0d0c5a3c5a030c06100f23a041148f0080f308bc42f40619d0a3c141128f1a80b3004430c86ed0dd6016431f800f001228d40308e851e0a3c6c40f82132b722ca2030c63f0c3201847408f01161a18b4786406181e21bb437586ef1652000c0bf832f2d7a0a0421d819103963a0c02181f480b3003c0048e911e4e3d2c788881f0452018201ac0110c32003c00486d70daa18f41138a35006a016435b8e911e4e3c4440f806183b6653202cc6eb0dda28d403d87330e623c145948c290c9a19f4214805907663d3201ac00f0022089c30c80090dda1bbc74b8f511f223cb478b814d103e653400187bd02fe0cbcb5e843b0369004600780090dda1bac3378bb31d2e3d447c88f2d103e09fc11480110cfa3e2c01a8f1723f61dac82187dd066e098c15140358dda07ec9a082571d564b4c99885be80231bac3768bb30cde3e447a88229103e3cfc01a81c900c2078c0fd80110dd62cec7a89043066e0be43e540118dd6)))) (q (q (ReplayFast.packedGroup 6 0x3dcc7668eb902d610dc13f81bf1de901ae7a296e71e41012eb738f252eae3c9a00cc81f009e018403580190096018403b876b0fba1d8c964879100121ad47688f0f1e4a23dcbc2966330063b8c79b8f67066e542a035c04f00c2002435a8f451e4209fcb7382ff00f100d6004953f0dda00d4c8688cd00af0184159404b903e018403b876d1056002435a80192eae3c9c78882632dcd011e0078009034613ec010953f25da00d2010c00f09f6068c00487330db21214240826106310046114822f1e5a278c78b400f808e003c00486b50dd61bbc242801107a20ee41e280211e9e3de47cb80e928f608d43b587dd0096592480a404b9e9e01ac7b68281254e0aa477e8337260100861e883c50772143424286b50dd61bbc80a84cd2c9204bc03580211e8a3d1c7a1834b088206441cd880725de1e7c02580e701be3bbc068816b02c63cbc7598edf05c64e82025c19100ca662c02b98df1e5d008603280e9004211040258f7b1ede50440c8828103d9012e220823500963d8ca08937128f5012e22080e903220a040ff402181d201947b88f851eca51ec0c882810ece3fe401081408023002400786d90daa012c28080110902011c36183df0dd61bbc0728b8904aa3c1411a8f1680230044025800f001211dc02380650d6a1bb43778f931e9a3dac7c080e90502064422081570ec61b0c1ef8f95271a08d4617807703fe020c794804109b63becc3593891d590046025800f001200441b386c307bd004636c86d5009614043778009001e12042398485008e1bac008807f13d202347c28f971ea201ac09880e91db23bfc61185b50f52396a046c4810dd61bbc1e38b8904aa3d141148f0b110e3c8203fcf77078e3e52008c04b001e00242398485008e009c9d2813100223b547c98f4d1df63e0411a807f26a500460258009001e1b6436a8501002101fe61187628097011c00780090762012c03f8293011a3b34ca08f791e8a3ddc0c7802709a203a411a957f291606740838ee0811b0c0c36a86d90a0a0eec23b84810dda1bac377808d1f2a3e5c76c825d04e213441b68e0700060cbc607408d85261b5436c850508e611dc24084850e66009c098957f02fa06742a78509011a3d3c7638f4d1dde3b7c7a484d10b6a38aa046c4770e661b642a78509008a1b542828235011a3e4c7c4843f040e6434794408d8dde12043758b8880ff1b5436c804b0a0a003c1dd80090902011c37586ef011a3d0c7b5807f1edd023636a86d900961414004800f0762120402386eb0dde0234ca08f4500fe3dda046c009001e011c1dd804b011a064436a87490db2141423b848100ca1bb437586ef008a02447ca8ed91ea2134412e827101d20a041b693491c122b143b1857502ad0246004800f008e0eec025808d0daa1b64282847709021bb437586ef01223b1c7a684d104ba09c41b680cd1c0d024602380450012003c1dd804b011a064436a87490db2141423b84810d6a1ccc37686ef01d208d41408ff903b2095c21f869502e2635c787854d0bf627ba046c6d50db2141437784810dd63d3c7c98f9700ff08d45c4404b8012003c1dd83b10902121402386b500d6012c7a78f791f2e3db40748235050251ec3b587dd05524a9c19b98e11df901aeab193a48097002435a800f008e121424083bb00d60ec423986d50e92012c7b18f431de63dbc074823528f60654013876b038249fc3ee833704f60aa2025c0090d6a003c023804b090a12041dd806b025e064403f8045011a3d347ca80e9046a0a04c60802103b10236004800f07761204242804b008e1ad439986db0dd61bbc0468eff1ea2065406883a3038255f4ade8f3f14420cdc56092e91e59023602380450012003c1d884770902121402586db0dd61bbc013808d1dde06540688ac107460a2c0e095bd1e5e3c6c510816b052e037c9e3408d808a064435a80e9046a0a04a3d81d90ed6215c34a86ed0dd61bbc1d18b270aea385432d407f87621b6c37586ef32823d147bb8ef5004e06540688ac103820e8cade8f331e420cdc51092e880d70eec1d880e700d665047a28027046a4e949a88f6331ea1daa035d3bd1e9a3e5411a802728f64e943b598f51ed5012e023800f00121ad40358f411ebe01fc0468ef1090a12040488f5d0b6a02b41d883bb1eaa3d840258027046a1dac9d287dd254e3d4a056cf5d1ebe1b5436c8f570a02133cc9d4091890a3d0403286b507a20ee47b08f57004e08d422093a501063d4a046c009001e01ac03f819501fa12040e0407f8e661bbcabe847e80f303a49a7406b8daa1b6403c806b0a0901e600780090022002400786eb0dde40547ae4047801e002436a86d9008e01e47498505002101e600780090dd61bbc80a804700d7003c1dc9648808f3a54742800f00121bac37780471d26405426684ef1d1a01ac220848507a20f1474b8e8b004e50449d2880f1d120a040c8817701da39fc0ca87f4808f3a1400486eb0dde1cc400884cd057a39e408597e72a5e39dc13c8e8104ca1204cad40118dd61bbc2408782801f0c9c008800f001254fc02386eb00f20efc5954079899a1b5436c8501079604947ab8f551e820d2c022894d045e08a47838d190001016678f82291e85015e0c881b502820a0478d4011801e1bac5958057103e019400480110d6a1ccc37586ef0a6616c42e98fa11d92) (q (ReplayFast.packedGroup 6 0x4c1488001045628d2005c009000a1bb436b86d50dd60f541de8f61047a00141ea8f61004e0f247aa83d31eba3d04c6e82911e0e262c11885fb02a21bb437586ef2dbd002624080052a7e0f5ca9f80050e66175ca5685cf01f211549db8f3100163d5c00480010cc606ba005c3c30009002600280f91e823d6c07886b50b6210e423388290fba4f04bc28f06800b0024002800b002a003c240852507b60a4c4ef9230801f003c00a81a500221ccc36d84550e8e0a4c01a9396802b005c3758019002e3d0c00a8f1f04fe3a24074805900121ad437686ef066e0aa43ec8767085647ec0208f09029e3ada00bc0210012002c00286ed0dde005c240852502a20f6c4ef801f03f62334c48806309c202943fa401f802a018400f86db00220bbc5a8401f8dd6337a00bc6db00220bbc3758cdf002d002e0048697003e004400787330db2002c2a980310e8e0694c0340318062002c00486eb068a005435a986d20960b6c0328f5b1e823d4c0008ef1086e08a404140318e661b64008800b0aa6003c0048455000a49149cc85c90d460f6c4ef89988017003c00484550022005400286eb0dde024c018803d0d461d1c2cf800b01b6037401f899b0f0614cc7c68e931e523d347c08f6b1d523b9c114827f08720624589403f801200f4007809308aa00c42cf86a301b6002c00286eb0dde03fcbb38cc8807b004400786db0cfa00f414981a52cb500f601e800f08aa15ac375946d06320d1416981fc807b004433e8c510126003c22a803d018a26640048733068a4dec08c403d801e00c42c6809b001100c6049800f0e62115400886d70db61bbc01097590b4a4e64c038c5f0cfa035401880cf2dde2cda018c0090e661bb43758115068a4dec07140118062003c0088549033e002434b98068063003c008808f00120084b2b869b2461008634b80088023004400a805680230024010803d0022003c0cf86c30dda07ec9a08005001e002436b86eb07b64edc07f85c90d2e086c0dc833105b6005c7a94011804200f41e387330dda1bbc3988031002100f6047800f00121cc43628485051a0382008c009007a18fc00a8061000a003c2b586b5007e3d1c7918f0d04fe010cc608257002100fe00483c70d2e003c0cf8021276e00f440f803f0146011201fc01500c2003c023803f069e012a01fc03f00863a6a025c43d00ee249c3b184cd10225d6429a83ec808f005403080090d6a3d247928f0f1d4a09fc02182653181011600483c70d2e003c0cf8021276e0f2c00a8061007a1ccc37686ef00ba058c1ca85d70692564c2d584cd0a6a01147c380c71e1d011621e8809125100f6010800f033e023c00280090d6a1ccc7468e8f087a0d3c3fa80dd090a54fc74898630806100473b8e8b2682058c1e585d702ce057a018c8cd268210bcc4840218dae1cc433f401580121a5c00480150902121400784470ad61ccc1488031142606641a2807503f9007e0048481001e111c36d86eb0dde137ca36825b068a005c00f90151ed5007e37786ed0dd6097410a80cd02d1005e37686eb02c10056004953f0cc66332008c6ed0dd61bbc00b4005801e15ac00486ed0dd61bbc3988005002a18fc33180111a3208847408273002f2ca4001804a8023001400f8011068a412a008c005002a0efc74983bb1d22007c73f85b90e66175c7428e8304fe01a400b80111d16003c36d874705260694010966f1cf649940c080531d1e56ec01ac67d2cb5007e00f800520960cf4743402180120054331800f09f64bb43ed401f800a1bac66f904a802b0014007845100121ccc37586ef0e621b1474b93b5090a0ee401080311d2639ec74499611d060a5c1628b42802300241d883b52a7d0016007845100121ad43998731008e0014242848107620eec01880151ec63d14766994101d20044013963726a23c843b582910fba416c9538ef4802b00141dd801f1ea20054119822d1e0a278c78d4015808e001400f8ec70e66003c2288009090a12040188f43008a01f43b187912592658478d9463002a083a00fc0450e66003c2288009000a121424083bb006203a4008801f00ed00c63a38293048d004611a8010803f1dac0238005077665843ee8009090a003c35a801f1e5a3c7c01392a7007a3bb200fc04500121ad437696e704ae00d4018801f040202d201ac7dd00121ad4074827f05520cdc242800f006a4a9cb1b8ec1007b06643fa40358dd600661698f52800b002435a953f077e0ed40028f771f1a011400c8f13161218d403c8f8880333d34004953f0cc61ad437681fb2d02095cb738f28800b00d4004953f076a0efc00786ed000a006401e804f09c202340fd4019800a00d426682bd001254fc1da83bf0cc6207c00786ed26921d8c3c8801903f65a0412b806b00fe023402f84e0811b024c1d280ab01422ab42ce87f480ff002435a8eb31d7a4ff47584019800a006403cc0090e6254fc31f800f0ad61bb437586970cfa09cc594804bad7a05fa00cc005006a133415e80092a7e0ed4023800f0e663abc76188f71db656ec0b3980c800b00d426680092a7e0ed4023804b103e0064412876726920024002804e80970024a9f86630e621b5c2cb40198012207c35a86ed003207ec12b800500d6012c00486b51e965d5c7a4406b80121ad40354005857a1bb401e8005008a13847a28f751e42) (ReplayFast.packedGroup 6 0x15ac00483f50aa9013e159803d0ca60cba01ec01f00ba00e40078bcb0d2a1a947388e5d011a386c28a921a804300e4007801f00ba2f2c35286950e2a097401088971c72013c01e8e71011a4a3201ec01f00ba1a9401c8bcb001e1c5412e80211142218c02788971c7200f42dd8457113e1d6c44c88470566194c0f280090a720f94101404f803e0174352869500722f2c007871504ba008444f875b056627bca47865303c900e600f86a50d2a1a1c01c804f00de014402e8d990d0e013c03c85710ce101e602e93c480a3017400f970f056601e4041808900a21c644508863011a023c1878d0d128a3482047c05d1abe25146bb408d9b2a0c3c69b40518566194c5a5830f00a1022602e94952c2e194c71f4083803e0174a548d892c2d01e602e8e711bf6390c730845d070101be037803905be007c352805d0bda1c4424e83ad007e430c31f80790ad65af457d40798bda1c4424e803f075a0ae4285403980de007c02e8a170bda002406c808300721c441d697bf0c7e1a9c3548079243e5af4181856b0ade362429298ab0a064e141a24079803e01743528d988073004c00f86a5142e00e403c40838d52086203cc05d0e2a097403c802080df007c037407d8e2a30a403d40799142218c44b8e3900ba27bc34a96011cc237ec4618e7080eb411c1149054803f1a0c7f185ed2dc6197c0f4801f00ea1a0c0d69693267e013c067401f8d0662fc7f180790cbe5b8ca2685ed00fa393c0ae86c70d2a1a0c7f198bf00f256341b3944d0cbe17b403e8e4f2dc6057400191ed0e362264417801f14d20be42bd8d6e803f1a0c38a865f2b1a007c159865305ae01fe8f083cd1f9901f63418fe30bda197c0d681e92dc64cfc3bf80ce80f35c1c0e787d680ef620c60f4025891e009203ac715016e04ca038c0891b2901be02e8c8c80db15740ac806b925e4f5202ec05d00260332032cd6105f23282031c515015d0176038805c80c3012c004405d819a158c2fb871500b901465af864d17dd00e62b3801d179603cc06c9525053900be2b38bcb1c6a01b401c85f5005d005e028801680bb011c03d40598a52001a02bc31301d204ea002c0050185014e00294dc809f001492f404b800a3fd2024c0052ca9011e00294e2808b0014c2a4043800a1e5a020c00506b100fe00286e8807b2a4469793cd1cc100d61808a4480635bccbad402f83a2033a013c0050e6d0096040800880434a1ccb1401f8d060a9a00ac09715ad002600480152ff203bc29480071b96007c6e3806f138233f437f802104ae009405580271b92190409583672bfe115c440830f2902352a013c021004a02ac00480150cca17b43e697bf013a259a012c009002a14a400380ef2ff2372c00f8dc7004a193c5b4402580120054294800701de5fe46e5801f1b8e00946e28da908ba01bc0108b23153a0db43a98dc90cca33f437f85ed2f7e1aa44408967061e594c6a540258026008600480150a52001cba3401f80125f6c00ac009003e01bc00a94b5000e14c400480070a1a00240818adf15a22b94559845d1a29007e004801f0a62001c0778c8922f6372457080212e762da467e82431b95008600f80090a6202e200fc009002a001c2978ae100de2b4456f8009000e1434561800522f22acc1b6875c802b03bc5504013800a613a004c06f00120054009801f04ae005cbf5401f802a002401096f7003e009400980090d021ce433496931916077c169869519da2d5c10e8d830001008600f8025002a0084661401f85ee007c004801319fa2da434a875f1b91009600a8013002e30fa00ac005003e004c4ac80cc80270054012800919120c0460196930025009617b801505fa0bfc5e48021ad2631da00ac0150042001400f8687309a0332010c00900f5005600480be80275be4004c01f00e2004c5988009003e005404f8ae9002600843798cb31791005600980090042077466240138602002400f814b00424a74012809f15d21bcc58b8bf103ba31044b98653113e1d6c35c94cb187a1a0ca26845708ba30541c3815b251e0054009402580120be4c4480218042007cbb4809f15d25a4ca658025263a227c3ad80b105f20ccc6ad4025ad26008400f865316620be45ab4021801a3314b49809480135d240108d8113fa1a1c126984b011600247324023800a0754b0a402185f2330a004c5f5000a00e4011801f013e2ba403882530916394418180091ca61a043cb80ce803f331c17c8d871886007c0088687049a0364732401f98865a4cc4340198bce1a0ca0080cf06aa0fdc01281ab042d005e2f38268802b11ac1f84013a13e122a008c00522f1003e00292268017309400340098c8e0cba002c125000a3d04004800b1ec2003c1e983c12a7e3d6c35b8f611e82001437686d70daa1bac5d98a350c7a08c4c6e8f06801f3d740058f61000a1bb436a86eb0dde1b643c184cd005e6364085850721420ef4a9f8bb28017001436a86eb0dde1b641e183d71eba1e0c2668507005e042cc6c40098016001439986eb00123d841e183d70bae173c2b58087000a03e47ae86d50dde1b6400196bd297e52cc0d9862a80133d040058f5b01e200242d880050dda1bac35b800f07820f347ab8f55087208342338001104a63749778f070e9e17ec30c80491cdd003e7a0800b1eb61adc0138009000a1ccc2eb85cf01f2))) (q (ReplayFast.packedGroup 6 0x1c28680090ad6005a00cc6fb0dfa2b5a004c001003204741a38059208200540de8011007606e4003850d0012005c8ed86fb2f4d00260008059002a04741a381bd0022069c003850d0ae20424683800f00260024c1986df298d0066000904100b2005408e8347037a004401d81b9000e143437f80170ad615bc030800f0026002433b8018802f069c2de94f710b60c0c71c96db002e5e9c8ed4017805e3344007801305de1b9c00b4015803a00d45658001023a410400a8035030e28d47e69705235d00560009041006a02c43358a35002a1234540832315f900560008035146a410402c80151a4500ee1a381bd006a004422492788073000405880070a1a074a01ac0010cc202c402c866d00863f7c01c830d007a00d401d8128806b007401a80b0807b00040818bb680770004003850d0bb60b9c80e4039821a02c201bc0010cd64c2c8ae8367081100ce00080070a1a4ca4030401d803a0002018c6cf2b4500be3dd80d5251100b62ec98e6805300ec129867f089e5842013c00f00a50066009800f0031007e0ba8000803b14bc00340098a9e002200cc5510011005e2a9800880270564004400f8aba0022006c00d00450016381927a8007019c1054001810e005c0018001000a003c01c8cb6800b0014007cb2300310016007801705f20cfc0018005002650ec44f875b0002005c007976905f2356400e88131add007600780190002005c00696ca802700040078019000a0acc3258653171a00340094001801e006400b800500020cdca65800d003a29a402780170032003c534800500065e8cbb4831103c6095c159943b1146227c3e382f91b3636844d88a9119ea021410497af003e08e41408056803b003c002976906225a0438a803d000a000cbd182b312e6227c3ad8653001e532cbb48017003a019405882f901822a4200ec20903de2a444098ce880030acc009864b000a006400785e72ed20c44b40871505a6005c0008c91009219a4a6486710a2a01fa000c0010566004c3258003000a0064007976906221c54169943b113e1f1c645826b03c6095c150826f0475000600780052ed20c44b40871505a6000415980130412005c093821e8027006400780052ed20c44b40871505a600040018c8b04d6005c19682b300ba0c140d491a720ba08ac8e7860b07aa0f0c8e391cb2a6a4722007c0190d0e000c00b80130196003c008804b05be09b407d80a700be127c891400f801e005c02e80708027017400b8c8c801f00640098003000a0acc329943b113e1d6c35a801700ba007405882f9001e2a4200ec0450033005c02e8bcd00060774a6580050bce006418a943b1132211c0a580171aca002462c83e52f460acc00e8027196607bc548959717f5009e0ee80172d69007600c8017179654f200cc003000a5e8c15980191966005c0ee8c7c8033000c0ee8017000a0acc00c96ad18ba315c5fb40198006532c00280192876227c3ad801d1892030460d401d802e00741998bec803b000c15980771026553a00cc1dd002e5c8a001c09f002e1a2c5918002802f005c01980170006159c023809f0e2a01eca268683029601b400e802e802f0144a65801100520024013850d00a2052c38a9693289a005c2f38683000a00641298251253a501c99f8d430c3a0154556900f17a6114c0d8402980a2052cb49806c804f001438a80512d26513400b8de3113220bc013927d0a6a1f8c0a581e30d06179cb4082b3005200b4035803107162f2cbbd802f0c2a006415b871307a20f5c16b82eb007e0d5c0008d63210d00c600282b316f6192c0188ce518c6016c5e2402d800a378c44c882f24fa225c71c87e30e2a159c66f8b7b158a0c0c39f8031196d00a600280512d26378c44c882f004e49f4341944f2e35009e013800500a25a4ca2680171bc6226441786830296179cb4082b300ba00b499483e506ce0134a008583201e4d0499f8bd3086a01548838029080a100403a4027823e018c0d38027006e0144b49944d029601aca0385671a862b14b1595f10ade604a013c06300a21a0c0b2802680c7018c008853500a2052cb49801904a649a46658567068a5c6a031c05102965a4c01b8062805b047c29a80512d26513400b814b05ba001499483672c5650ec44c88472922510c0a2818b020a05243d087a3005a004400c8bf9268205ca016c03700a25a4c00283672c5650ec44b814b005a01540fc402d800a5e8c3ba805106ce4c2c026848f02965a04b4982b30e2a0b5c000978700d2073403583d1077e04fc016906306d20d2cb024063a5aa05ca028c05100c6004403e405180c601440218c2880a30144031c24d0d0e0204b299595013203ea028c05d180d013e17c925a807b0b5c0004039800a0acc6318c750ebe32c200fc64b041208dca06400f9b2a204c6af40058022001400f8715001e0b7c34a807a801f001400f81fa800b285c007824d00720014a8a808a800b17b4352800f0d5200e410d801f2ca63074b4186e70dc20ad49178005120900e6007824d2772007c2f68021919a25a4126821b0d0e399401b8545004d003e352801f00ba0acc01c8bcb001e008401e804f1a76398470f991f0a2a2264450886300c616ec22b8051142e02a2031c56b1c9a01460318008809f007c02e8021056600f43298039001e1a9498e88971c72013c70c96bd324e) (q (ReplayFast.packedGroup 5 0xe00082b3002202c400e8acb1502000c57b805915b212344718afd0bda0c0417c8a5101d60084b2940038162000c3f087e7106a001400b8110800b000400480111502007456580070e4a02c4c2f8691001e002c019848f15fa0d9c016972a80070004058800900222a044818aef003a2b2c003872506022944c2f8691001e002c57e8003105a24ec01940038e060acc104848f0d2202c415588450fd20064b958005059a048409185e10bc6063400d80030f46090499640178002001c00487250e465134341930b0bce59ec03094e9008206b4a0380288027004455d8001020602c447082f9060203ac0118a42802302c400e801305f203ac00883012d262912008c011002600745578001002600740588017004a01641808c2100260074058801f158a0be46b3845d004e02cc704402781620be40008013003a007c562805913b2359c343824d00c2612c122808b15ad009600080170026007402c8e02802f004c00e8ac70002004c00e801f158a117415980b1000e143417c80eb004a005c2dd40258002004c00e801f158a001c00487230ad615c4bc08ace802f007400f8013158a193c0394013805600bc008801314e629f41b68024802702c40098111003e2bac0088ab708ba00ac013800111fa001c2868687049a02ccc258afb011615bc45d8af480270004015801101620acc00f80070a1a07ac3278013156a5fb40134013800202c400b82b303d60be4075864f055600ac008811f000e143400988e100b22ac4246890d28fe2ae2012c00101620acc0f582f901d6193c01580070a1a18144378835004a12c2009c36d2fda1174009800f2ed6103a015c0010022002405882b3003e001c392803103f600ac1808a4d1496290c327845d06da45341e291408063000400480070e4a1a0c8ae930b01a60182005c00b0001005e00080170162001c28682b3003e011401a803109661b4424695a300b22b52018c001001202c417c80eb05661ad400387230a1a20cc417886d10ba00c45758ab7118615ac02c978101ad00d600b802f81620be4b4980ea8033000400380090e4a02c4b7997272e55005e0008175000202c418080070a1a01641598a47149628f400882ab1486568c01b8a4c802b41040004009868e093c00a80010012016456e40158002005400b800920820d1c0de8011003a069c01a80070a1a2b3c6858abf16021704911885d15f620bc33580bc802f00241a381bd15e500260048017002a00041a381bd00b22b4c0008347037a0074562904101622bb40878aeb060219ac0b78a4a802f0d1c0de80111569002600080592082006400a811d068e06f4008803b0372) (ReplayFast.packedGroup 2 0x1801501de0014159817900022a9a002c00114e1000e1688001800205d400088dd00060074058800511ce0be418080eb001a2912002c0010006040c00982b301620014bc186950d02018401c864502510016000800302064c34058800d0221)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40144 : (runProg 6 (evenMask 217) (s40144,get4 s40144 0) p40144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z6874,(R u1 Z3 1)⟩,⟨(R Z915 u90 90),Z4644,Z7825,(R Z915 u90 90)⟩,⟨Z1925,Z5238,Z1925,Z1925⟩,⟨(R Z2584 u58 58),Z5750,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3826,Z7100,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2073 100),(R Z5339 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z5974,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z387,(R (R Z4031 u12 12) u76 76),Z7418,Z387⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z4897 u12 12) u76 76),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2236,(R Z5438 u91 91),Z2236,Z2236⟩,⟨(R u57 Z3032 57),Z6350,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4319 u91 91),Z7620,(R u7 Z710 7)⟩,⟨Z1743,(R Z5145 u84 84),Z1743,Z1743⟩,⟨Z2425,Z5560,Z2425,Z2425⟩,⟨Z3386,Z6638,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3689,Z6894,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1962,Z5268,Z1962,Z1962⟩,⟨Z2633,Z5780,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z287 78),Z3863,Z7203,(R u78 Z287 78)⟩,⟨Z1200,(R (R Z4830 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u121 Z2125 121),(R Z5368 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u119 Z2859 119),(R Z6058 u88 88),(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z450,(R Z4147 u84 84),Z7496,Z450⟩,⟨Z1583,(R Z5071 u84 84),Z1583,Z1583⟩,⟨(R u100 Z2270 100),(R Z5475 u91 91),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3106,Z6418,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z748 71),Z4379,Z7674,(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),(R Z5165 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2444,Z5585,Z2444,Z2444⟩,⟨Z3445,Z6725,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z6957,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4771 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5289,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2667,Z5805,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3982 u12 12) u76 76),(R Z7253 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4859 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,(R Z5390 u90 90),Z2177,Z2177⟩,⟨(R u119 Z2907 119),Z6174,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4211,Z7544,(R (R Z544 u76 76) u91 91)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5089 u84 84) u91 91),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2323,(R Z5507 u91 91),Z2323,Z2323⟩,⟨(R u119 Z3254 119),(R (R Z6494 u28 28) u88 88),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z809 u76 76),Z4437,(R Z7724 u88 88),(R Z809 u76 76)⟩,⟨(R u100 Z1853 100),(R Z5195 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5619,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,(R Z6796 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z6995 u28 28),(R u65 Z70 65)⟩,⟨Z1082,(R (R (R Z4791 u12 12) u76 76) u90 90),Z1082,Z1082⟩,⟨Z2050,(R (R Z5314 u90 90) u91 91),Z2050,Z2050⟩,⟨Z2697,Z5842,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4008 u12 12) u76 76),Z7287,(R u7 Z336 7)⟩,⟨(R u30 Z1455 30),(R (R Z4877 u12 12) u76 76),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2216,(R Z5415 u90 90),Z2216,Z2216⟩,⟨(R u121 Z2957 121),Z6262,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4259 u90 90),(R Z7588 u28 28),(R u78 Z679 78)⟩,⟨(R u65 Z1703 65),(R Z5113 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),Z5537,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,(R Z6562 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4567,(R Z7764 u28 28),Z859⟩,⟨(R u100 Z1869 100),(R Z5216 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2521 57),Z5651,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z6836 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z6879,(R u1 Z7 1)⟩,⟨Z926,Z4663,Z7837,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),Z5242,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2599,Z5760,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R Z7124 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4815 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,(R Z5344 u90 90),Z2080,Z2080⟩,⟨(R u126 Z2809 126),Z5994,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4040 u12 12) u76 76),(R Z7449 u28 28),(R u1 Z402 1)⟩,⟨Z1557,(R (R Z5057 u84 84) u90 90),Z1557,Z1557⟩,⟨Z2240,(R Z5456 u91 91),Z2240,Z2240⟩,⟨(R u121 Z3046 121),Z6366,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4335 u91 91),Z7627,(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),(R Z5150 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2429,Z5566,Z2429,Z2429⟩,⟨Z3413,Z6658,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,Z6898,(R u65 Z25 65)⟩,⟨Z976,(R (R (R Z4758 u12 12) u76 76) u84 84),Z976,Z976⟩,⟨Z1971,Z5272,Z1971,Z1971⟩,⟨(R u119 Z2640 119),Z5787,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u78 Z291 78),Z3875,Z7211,(R u78 Z291 78)⟩,⟨Z1207,(R (R Z4835 u12 12) u76 76),Z1207,Z1207⟩,⟨Z2136,(R Z5373 u90 90),Z2136,Z2136⟩,⟨(R u119 (R u117 Z2864 117) 119),Z6086,(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4154 u84 84),Z7503,(R u78 Z473 78)⟩,⟨Z1595,(R (R Z5075 u84 84) u90 90),Z1595,Z1595⟩,⟨(R u100 Z2276 100),(R Z5482 u91 91),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3119 u128 128),Z6434,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4395,(R (R Z7690 u28 28) u88 88),(R (R Z779 u12 12) u14 14)⟩,⟨(R u100 Z1796 100),(R Z5177 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2450,Z5600,Z2450,Z2450⟩,⟨Z3469,(R Z6738 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z6968,(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R (R Z4776 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5293,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2673,Z5816,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z3987 u12 12) u76 76) u90 90),Z7261,(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z4863 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,(R Z5397 u90 90),Z2187,Z2187⟩,⟨(R u57 Z2940 57),(R Z6194 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4223,Z7553,(R Z620 u14 14)⟩,⟨Z1659,(R (R Z5096 u84 84) u91 91),Z1659,Z1659⟩,⟨Z2336,Z5512,Z2336,Z2336⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6510 u88 88),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4459,(R Z7734 u28 28),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),(R Z5200 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2487,Z5627,Z2487,Z2487⟩,⟨Z3517,Z6802,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,Z7005,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1099 u54 54),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2056 u36 36),(R (R Z5322 u90 90) u91 91),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u100 Z2704 100),Z5854,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4014 u12 12) u76 76),(R Z7309 u88 88),(R u7 Z340 7)⟩,⟨Z1487,(R (R Z4882 u12 12) u76 76),Z1487,Z1487⟩,⟨Z2221,(R Z5420 u91 91),Z2221,Z2221⟩,⟨(R (R u121 Z2964 121) u125 125),Z6286,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4272 u90 90),(R Z7592 u28 28),(R u78 Z687 78)⟩,⟨Z1717,(R Z5119 u84 84),Z1717,Z1717⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5543,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3355,Z6582,Z3355,Z3355⟩⟩,⟨⟨Z877,Z4584,Z7778,Z877⟩,⟨Z1893,(R Z5221 u91 91),Z1893,Z1893⟩,⟨(R u121 Z2541 121),Z5710,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z6843 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z6886,(R u1 Z13 1)⟩,⟨Z940,Z4683,Z940,Z940⟩,⟨Z1951,Z5258,Z1951,Z1951⟩,⟨Z2608,Z5769,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,Z7158,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z4819 u12 12) u76 76),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 Z2095 57),(R Z5349 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),Z6010,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4044 u12 12) u76 76),Z7475,(R u65 Z422 65)⟩,⟨Z1571,(R Z5062 u84 84),Z1571,Z1571⟩,⟨Z2245,(R Z5463 u91 91),Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z6382,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4350 u91 91),(R Z7639 u88 88),(R u7 Z725 7)⟩,⟨Z1755,(R Z5155 u84 84),Z1755,Z1755⟩,⟨Z2433,Z5571,Z2433,Z2433⟩,⟨Z3422,Z6682,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z6913,(R u65 Z29 65)⟩,⟨Z983,(R (R (R Z4762 u12 12) u76 76) u84 84),Z983,Z983⟩,⟨Z1975,Z5277,Z1975,Z1975⟩,⟨Z2649,Z5793,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7223,(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R (R Z4850 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5377 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u119 Z2869 119),Z6118,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4172 u84 84),(R Z7513 u88 88),(R Z514 u12 12)⟩,⟨Z1603,(R (R Z5080 u84 84) u90 90),Z1603,Z1603⟩,⟨(R u100 Z2285 100),(R Z5489 u91 91),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3204 126),(R Z6454 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),Z4409,(R Z7700 u88 88),(R (R Z784 u12 12) u14 14)⟩,⟨(R u100 Z1845 100),(R Z5182 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2454,Z5607,Z2454,Z2454⟩,⟨Z3475,Z6760,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,Z6980,(R u65 Z62 65)⟩,⟨(R u117 Z1064 117),(R (R Z4781 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2021 71),Z5300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2681,Z5823,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3993 u12 12) u76 76),Z7273,(R u71 Z328 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4868 u12 12) u76 76),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2196,(R Z5402 u90 90),Z2196,Z2196⟩,⟨(R u57 Z2947 57),Z6210,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4232,Z7562,(R u78 Z628 78)⟩,⟨(R u1 Z1675 1),(R Z5102 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2345 u125 125),Z5516,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,(R Z6526 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z4527,(R Z7743 u28 28),(R u65 Z843 65)⟩,⟨(R u100 Z1861 100),(R Z5205 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2503 u128 128),Z5633,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3528,Z6811,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,Z7023,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),(R Z5327 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u119 (R u117 Z2746 117) 119),Z5861,(R u119 (R u117 Z2746 117) 119),(R u119 (R u117 Z2746 117) 119)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4021 u12 12) u76 76),Z7340,(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4887 u12 12) u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2225,(R Z5425 u91 91),Z2225,Z2225⟩,⟨Z3018,(R Z6310 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z696 78),(R Z4291 u90 90),Z7607,(R u78 Z696 78)⟩,⟨(R Z1733 u36 36),(R Z5124 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2407,Z5549,Z2407,Z2407⟩,⟨Z3373,Z6602,Z3373,Z3373⟩⟩,⟨⟨Z885,Z4598,Z7808,Z885⟩,⟨(R u117 Z1900 117),Z5227,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2548 121),Z5735,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6858,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z6890 u88 88),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4724,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1955,Z5262,Z1955,Z1955⟩,⟨Z2613,Z5774,Z2613,Z2613⟩⟩,⟨⟨(R Z269 u14 14),Z3859,Z7179,(R Z269 u14 14)⟩,⟨Z1189,(R (R Z4824 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u121 Z2117 121),(R Z5364 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u119 (R u117 Z2854 117) 119),Z6030,(R u119 (R u117 Z2854 117) 119),(R u119 (R u117 Z2854 117) 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4128 u84 84) u90 90),(R Z7490 u88 88),(R u65 Z430 65)⟩,⟨Z1578,(R Z5066 u84 84),Z1578,Z1578⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5470 u91 91),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6402,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4362 u91 91),Z7663,(R u71 Z740 71)⟩,⟨Z1779,(R Z5159 u84 84),Z1779,Z1779⟩,⟨Z2438,Z5576,Z2438,Z2438⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z6928,(R u65 Z33 65)⟩,⟨(R Z994 u28 28),(R (R (R Z4767 u12 12) u76 76) u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1984 7),Z5283,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2657 119),Z5799,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z3977 u12 12) u76 76) u84 84),Z7233,(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4854 u12 12) u76 76),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2164,(R Z5382 u90 90),Z2164,Z2164⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6138,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z519,Z4199,(R Z7524 u28 28),Z519⟩,⟨Z1614,(R (R Z5085 u84 84) u90 90),Z1614,Z1614⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5497 u91 91),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,Z6474,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z798 78),Z4415,(R Z7716 u88 88),(R u78 Z798 78)⟩,⟨(R u100 Z1849 100),(R Z5190 u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2472,Z5612,Z2472,Z2472⟩,⟨Z3498,(R Z6782 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z6989 u88 88),(R u65 Z66 65)⟩,⟨Z1077,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1077,Z1077⟩,⟨Z2032,Z5306,Z2032,Z2032⟩,⟨(R Z2691 u36 36),Z5837,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3997 u12 12) u76 76),Z7279,(R u71 Z332 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4873 u12 12) u76 76),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2204,(R Z5407 u90 90),Z2204,Z2204⟩,⟨(R u121 Z2952 121),Z6226,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4246,(R Z7583 u88 88),(R u78 Z635 78)⟩,⟨(R u65 Z1695 65),(R Z5108 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),Z5532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R Z6546 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),Z4556,(R Z7759 u28 28),(R u65 Z851 65)⟩,⟨(R u100 Z1865 100),(R Z5209 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2507,Z5642,Z2507,Z2507⟩,⟨Z3547,Z6816,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3795,Z7050,(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z4805 u12 12) u76 76) u91 91),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2069 100),(R Z5333 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z5958,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4026 u12 12) u76 76),Z7378,(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z4892 u12 12) u76 76),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2232,(R Z5432 u91 91),Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z6326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4307 u90 90),Z7614,(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1738 u36 36),(R Z5139 u84 84),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2413,Z5554,Z2413,Z2413⟩,⟨Z3380,Z6618,Z3380,Z3380⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4623,Z7819,(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),Z5233,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2570,Z5741,Z2570,Z2570⟩,⟨Z3613,Z6866,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z6875,(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4646,Z7827,(R (R Z916 u84 84) u90 90)⟩,⟨Z1928,Z5239,Z1928,Z1928⟩,⟨(R (R Z2585 u54 54) u58 58),Z5755,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z194,Z3827,Z7102,Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),(R Z5341 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z5978,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4037 u12 12) u76 76),Z7421,(R u1 Z389 1)⟩,⟨Z1553,(R (R Z4901 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2237,(R Z5441 u91 91),Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z6354,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4327 u91 91),Z7623,(R u7 Z713 7)⟩,⟨Z1746,(R Z5146 u84 84),Z1746,Z1746⟩,⟨Z2426,Z5561,Z2426,Z2426⟩,⟨Z3388,Z6642,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3690,Z6895,(R u65 Z22 65)⟩,⟨Z971,(R (R (R Z4754 u12 12) u76 76) u84 84),Z971,Z971⟩,⟨Z1963,Z5269,Z1963,Z1963⟩,⟨(R Z2634 u55 55),Z5781,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u78 Z288 78),Z3864,(R Z7204 u88 88),(R u78 Z288 78)⟩,⟨Z1203,(R (R Z4831 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z5370 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u119 Z2860 119),Z6074,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z460,(R Z4150 u84 84),Z7497,Z460⟩,⟨Z1588,(R Z5072 u84 84),Z1588,Z1588⟩,⟨Z2271,(R Z5478 u91 91),Z2271,Z2271⟩,⟨Z3107,Z6422,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z749 71),Z4382,Z7678,(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),(R Z5172 u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2446,Z5586,Z2446,Z2446⟩,⟨Z3446,Z6726,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R Z6960 u88 88),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),(R (R Z4773 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z5290,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2668,Z5806,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3983 u12 12) u76 76),(R Z7254 u28 28),(R u71 Z320 71)⟩,⟨Z1355,(R (R Z4860 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2180,(R Z5391 u90 90),Z2180,Z2180⟩,⟨(R u119 Z2910 119),Z6178,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z545 u91 91),Z4212,Z7546,(R Z545 u91 91)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5092 u84 84) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2325,(R Z5508 u91 91),Z2325,Z2325⟩,⟨(R u119 Z3255 119),(R Z6498 u88 88),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z811,Z4439,(R Z7725 u88 88),Z811⟩,⟨(R u100 Z1854 100),(R Z5197 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2481,Z5622,Z2481,Z2481⟩,⟨Z3506,Z6797,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z6996 u28 28),(R u65 Z71 65)⟩,⟨(R u30 Z1087 30),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2052 u36 36),(R (R Z5317 u90 90) u91 91),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u100 Z2698 100),Z5846,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4010 u12 12) u76 76),Z7290,(R u7 Z337 7)⟩,⟨Z1461,(R (R Z4878 u12 12) u76 76),Z1461,Z1461⟩,⟨Z2217,(R Z5416 u90 90),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z6270,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4260 u90 90),(R Z7589 u28 28),(R u78 Z680 78)⟩,⟨(R u65 Z1704 65),(R Z5114 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5539,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3351,Z6570,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4568,(R Z7766 u28 28),Z864⟩,⟨(R u100 Z1870 100),(R Z5217 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2522 57),Z5652,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z6837 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z6881,(R u1 Z9 1)⟩,⟨Z932,Z4667,Z7844,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),Z5244,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2602,Z5765,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,Z7152,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4816 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5345 u90 90),Z2083,Z2083⟩,⟨(R u126 Z2812 126),Z5998,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4041 u12 12) u76 76),(R Z7451 u28 28),(R u65 Z415 65)⟩,⟨Z1560,(R (R Z5058 u84 84) u91 91),Z1560,Z1560⟩,⟨Z2241,(R Z5457 u91 91),Z2241,Z2241⟩,⟨(R u121 Z3047 121),Z6370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4338 u91 91),Z7628,(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),(R Z5151 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2430,Z5567,Z2430,Z2430⟩,⟨Z3415,Z6666,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,Z6899,(R u65 Z26 65)⟩,⟨Z977,(R (R (R Z4759 u12 12) u76 76) u84 84),Z977,Z977⟩,⟨Z1972,Z5274,Z1972,Z1972⟩,⟨(R u119 Z2644 119),Z5789,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u78 Z293 78),Z3880,(R Z7216 u88 88),(R u78 Z293 78)⟩,⟨(R u57 Z1239 57),(R (R Z4836 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z5374 u90 90),Z2140,Z2140⟩,⟨(R u119 (R u117 Z2865 117) 119),Z6094,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4163 u84 84),Z7508,(R u78 Z484 78)⟩,⟨(R Z1600 u91 91),(R (R Z5077 u84 84) u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u100 Z2279 100),(R Z5483 u91 91),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3120 u128 128),Z6438,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4398,(R (R Z7692 u28 28) u88 88),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1797 100),(R Z5178 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2451,Z5601,Z2451,Z2451⟩,⟨Z3470,Z6750,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z6969,(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R (R Z4777 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z5296,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2675,Z5817,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7262,(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R Z4865 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2188,(R Z5398 u90 90),Z2188,Z2188⟩,⟨(R u57 Z2941 57),Z6198,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4227,Z7557,(R Z621 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z5099 u84 84) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z5513,Z2339,Z2339⟩,⟨Z3317,(R Z6514 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z825 1),Z4463,(R Z7736 u28 28),(R u1 Z825 1)⟩,⟨(R u100 Z1858 100),(R Z5201 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2489,Z5629,Z2489,Z2489⟩,⟨Z3519,Z6804,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,Z7012,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1108,Z1108⟩,⟨(R u100 Z2057 100),(R (R Z5324 u90 90) u91 91),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u100 Z2706 100),Z5855,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4015 u12 12) u76 76),(R Z7322 u28 28),(R u7 Z341 7)⟩,⟨Z1490,(R (R Z4883 u12 12) u76 76),Z1490,Z1490⟩,⟨Z2222,(R Z5421 u91 91),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6294,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4274 u90 90),(R Z7593 u28 28),(R u78 Z689 78)⟩,⟨Z1720,(R Z5120 u84 84),Z1720,Z1720⟩,⟨Z2401,Z5544,Z2401,Z2401⟩,⟨Z3357,Z6586,Z3357,Z3357⟩⟩,⟨⟨Z879,Z4590,Z7779,Z879⟩,⟨(R Z1894 u53 53),Z5222,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2542 121),Z5715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z6844 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z6887,(R u1 Z14 1)⟩,⟨Z941,Z4688,Z941,Z941⟩,⟨Z1952,Z5259,Z1952,Z1952⟩,⟨Z2610,Z5771,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,Z7159,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z4820 u12 12) u76 76),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u57 Z2099 57),(R Z5350 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2818 126),Z6014,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4046 u12 12) u76 76),Z7476,(R u65 Z424 65)⟩,⟨Z1572,(R Z5063 u84 84),Z1572,Z1572⟩,⟨Z2248,(R Z5464 u91 91),Z2248,Z2248⟩,⟨(R Z3069 u91 91),Z6386,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4352 u91 91),(R Z7641 u88 88),(R u71 Z733 71)⟩,⟨Z1758,(R Z5156 u84 84),Z1758,Z1758⟩,⟨Z2434,Z5572,Z2434,Z2434⟩,⟨Z3424,Z6690,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z6918,(R u65 Z30 65)⟩,⟨Z986,(R (R (R Z4763 u12 12) u76 76) u84 84),Z986,Z986⟩,⟨Z1976,Z5278,Z1976,Z1976⟩,⟨(R u119 Z2651 119),Z5794,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,Z7224,(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),(R (R Z4851 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5379 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u119 Z2876 119),(R Z6126 u88 88),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4184 u84 84),(R Z7515 u88 88),(R Z515 u12 12)⟩,⟨(R Z1604 u91 91),(R (R Z5081 u84 84) u90 90),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2291 u76 76),(R Z5491 u91 91),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3205 126),Z6462,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z787 78),Z4410,(R Z7709 u88 88),(R u78 Z787 78)⟩,⟨(R u100 Z1846 100),(R Z5184 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2459,Z5608,Z2459,Z2459⟩,⟨Z3489,Z6761,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R (R Z6982 u28 28) u88 88),(R u65 Z63 65)⟩,⟨(R u117 Z1067 117),(R (R Z4782 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5301,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z2684,Z5825,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3994 u12 12) u76 76),Z7274,(R u71 Z329 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4869 u12 12) u76 76),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2197,(R Z5403 u90 90),Z2197,Z2197⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6214,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z629 78),Z4234,(R Z7568 u28 28),(R u78 Z629 78)⟩,⟨(R u65 Z1689 65),(R Z5104 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z5518,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,(R Z6534 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z845 65),Z4531,(R Z7748 u28 28),(R u65 Z845 65)⟩,⟨(R u100 Z1862 100),(R Z5206 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2504 u128 128),Z5635,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3530,Z6813,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,Z7031,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z4802 u12 12) u76 76) u91 91),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2062 100),(R Z5329 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u119 (R u117 Z2748 117) 119),Z5866,(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4022 u12 12) u76 76),Z7365,(R u71 Z361 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4888 u12 12) u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2226,(R Z5426 u91 91),Z2226,Z2226⟩,⟨(R u57 Z3019 57),Z6314,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4292 u90 90),Z7609,(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1734 u36 36),(R Z5125 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2408,Z5550,Z2408,Z2408⟩,⟨Z3375,Z6606,Z3375,Z3375⟩⟩,⟨⟨Z887,Z4602,Z7812,Z887⟩,⟨(R u117 Z1903 117),Z5228,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5736,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3608,Z6860,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z6891 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4727,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z5263,Z1957,Z1957⟩,⟨Z2616,Z5776,Z2616,Z2616⟩⟩,⟨⟨Z270,Z3860,Z7185,Z270⟩,⟨Z1191,(R (R Z4825 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u121 Z2119 121),(R Z5365 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u119 (R u117 Z2855 117) 119),Z6046,(R u119 (R u117 Z2855 117) 119),(R u119 (R u117 Z2855 117) 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4131 u84 84) u91 91),(R Z7491 u28 28),(R u65 Z431 65)⟩,⟨Z1579,(R Z5067 u84 84),Z1579,Z1579⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5471 u91 91),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6406 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4366 u91 91),Z7667,(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),(R Z5162 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2439,Z5578,Z2439,Z2439⟩,⟨Z3430,Z6718,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z6942,(R u65 Z34 65)⟩,⟨(R Z996 u28 28),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),Z5284,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2658 119),Z5800,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7234,(R u7 Z316 7)⟩,⟨(R u30 Z1294 30),(R (R Z4856 u12 12) u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2166,(R Z5383 u90 90),Z2166,Z2166⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6142,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4200,(R Z7527 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R u30 Z1620 30),(R (R Z5086 u84 84) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5498 u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6478,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4425,(R Z7719 u88 88),(R u78 Z799 78)⟩,⟨(R u100 Z1850 100),(R Z5191 u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5614,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z6791,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z6990 u88 88),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2038,Z5310,Z2038,Z2038⟩,⟨(R Z2692 u36 36),Z5838,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3998 u12 12) u76 76),Z7280,(R u71 Z333 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4874 u12 12) u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2207,(R Z5409 u90 90),Z2207,Z2207⟩,⟨(R u121 Z2953 121),Z6238,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,Z4247,(R Z7584 u88 88),Z641⟩,⟨(R u65 Z1698 65),(R Z5109 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),Z5534,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R Z6550 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),Z4562,(R Z7760 u28 28),(R u65 Z853 65)⟩,⟨(R u100 Z1866 100),(R Z5211 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2509 57),Z5644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R (R Z6829 u28 28) u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,Z7093,(R Z164 u36 36)⟩,⟨Z1129,(R (R (R Z4806 u12 12) u76 76) u91 91),Z1129,Z1129⟩,⟨Z2070,(R Z5334 u90 90),Z2070,Z2070⟩,⟨(R u119 (R u117 Z2758 117) 119),Z5962,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4027 u12 12) u76 76),Z7384,(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z4893 u12 12) u76 76),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2233,(R Z5434 u91 91),Z2233,Z2233⟩,⟨(R u57 Z3029 57),Z6334,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4311 u90 90),Z7615,(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1739 100),(R Z5140 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2417,Z5556,Z2417,Z2417⟩,⟨Z3382,Z6622,Z3382,Z3382⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4627,Z7820,(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5234,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2576,Z5742,Z2576,Z2576⟩,⟨Z3632,Z6867,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z6876,(R u1 Z5 1)⟩,⟨Z917,Z4651,Z7833,Z917⟩,⟨Z1931,Z5240,Z1931,Z1931⟩,⟨(R (R Z2586 u54 54) u58 58),Z5758,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,Z7114,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),(R Z5342 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z5986 u88 88),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4038 u12 12) u76 76),(R Z7440 u88 88),(R u1 Z392 1)⟩,⟨Z1554,(R (R Z4902 u12 12) u76 76),Z1554,Z1554⟩,⟨Z2238,(R Z5454 u91 91),Z2238,Z2238⟩,⟨(R u57 Z3034 57),(R Z6358 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4330 u91 91),Z7624,(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),(R Z5147 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2427,Z5563,Z2427,Z2427⟩,⟨Z3390,Z6646,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,Z6896,(R u65 Z23 65)⟩,⟨Z973,(R (R (R Z4755 u12 12) u76 76) u84 84),Z973,Z973⟩,⟨Z1966,Z5270,Z1966,Z1966⟩,⟨(R Z2635 u55 55),Z5782,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z289,Z3866,Z7208,Z289⟩,⟨Z1205,(R (R Z4832 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R Z5371 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u119 (R u117 Z2862 117) 119),Z6078,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4151 u84 84),Z7499,(R (R Z461 u12 12) u14 14)⟩,⟨Z1589,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1589,Z1589⟩,⟨(R u100 Z2273 100),(R Z5479 u91 91),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3117,Z6426,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z751 71),Z4383,Z7683,(R u71 Z751 71)⟩,⟨(R u100 Z1793 100),(R Z5175 u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2448,Z5598,Z2448,Z2448⟩,⟨Z3447,Z6728,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z6961 u28 28),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R (R Z4774 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),Z5291,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2670,Z5810,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7255 u28 28),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z4861 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2183,(R Z5394 u90 90),Z2183,Z2183⟩,⟨(R (R Z2930 u88 88) u128 128),Z6182,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨Z599,Z4213,Z7548,Z599⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5093 u84 84) u91 91),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2330,Z5510,Z2330,Z2330⟩,⟨Z3256,(R Z6502 u88 88),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),Z4443,(R Z7728 u88 88),(R u1 Z814 1)⟩,⟨(R u100 Z1855 100),(R Z5198 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2482,Z5625,Z2482,Z2482⟩,⟨Z3509,Z6799,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R Z6997 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z4793 u12 12) u76 76) u90 90),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R (R Z5320 u90 90) u91 91),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u100 Z2700 100),Z5850,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4011 u12 12) u76 76),Z7295,(R u7 Z338 7)⟩,⟨(R Z1473 u61 61),(R (R Z4880 u12 12) u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2219,(R Z5417 u90 90),Z2219,Z2219⟩,⟨(R u121 Z2962 121),Z6274,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4263 u90 90),(R Z7590 u28 28),(R u78 Z682 78)⟩,⟨Z1706,(R Z5116 u84 84),Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z5541,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6574,Z3352,Z3352⟩⟩,⟨⟨Z873,Z4580,Z7776,Z873⟩,⟨Z1871,(R Z5219 u91 91),Z1871,Z1871⟩,⟨(R u121 Z2535 121),Z5708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z6839 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,Z6884,(R u1 Z11 1)⟩,⟨Z935,Z4668,Z7846,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),Z5245,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2605,Z5766,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,Z7153,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4817 u12 12) u76 76),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2086 57),(R Z5346 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),Z6002,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4042 u12 12) u76 76),Z7468,(R u65 Z418 65)⟩,⟨Z1564,(R Z5059 u84 84),Z1564,Z1564⟩,⟨Z2242,(R Z5458 u91 91),Z2242,Z2242⟩,⟨(R u121 Z3055 121),Z6374,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4347 u91 91),Z7630,(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z5152 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2431,Z5569,Z2431,Z2431⟩,⟨Z3417,Z6674,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,Z6910,(R u65 Z27 65)⟩,⟨Z980,(R (R (R Z4760 u12 12) u76 76) u84 84),Z980,Z980⟩,⟨Z1973,Z5275,Z1973,Z1973⟩,⟨(R u119 Z2645 119),Z5790,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z296,Z3881,(R Z7217 u28 28),Z296⟩,⟨(R u57 Z1242 57),(R (R Z4837 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z5375 u90 90),Z2145,Z2145⟩,⟨(R u119 (R u117 Z2866 117) 119),Z6102,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4167 u84 84),Z7510,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1601 u91 91),(R (R Z5078 u84 84) u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2280,(R Z5485 u91 91),Z2280,Z2280⟩,⟨Z3121,Z6442,Z3121,Z3121⟩⟩,⟨⟨(R Z782 u14 14),Z4399,(R (R Z7693 u28 28) u88 88),(R Z782 u14 14)⟩,⟨(R u100 Z1799 100),(R Z5180 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2452,Z5602,Z2452,Z2452⟩,⟨Z3471,Z6751,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z6972 u28 28),(R u1 Z44 1)⟩,⟨(R u117 Z1058 117),(R (R Z4778 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2018 71),Z5297,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2677,Z5818,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7267,(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z4866 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,(R Z5400 u90 90),Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z6202,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4230,Z7559,(R Z623 u14 14)⟩,⟨(R u1 Z1666 1),(R (R Z5100 u84 84) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z5514,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3318,(R Z6518 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z827 1),Z4467,(R Z7737 u28 28),(R u1 Z827 1)⟩,⟨(R u100 Z1859 100),(R Z5202 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2498,Z5630,Z2498,Z2498⟩,⟨Z3521,(R Z6807 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,Z7016,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,(R (R (R Z4798 u12 12) u76 76) u90 90),Z1112,Z1112⟩,⟨Z2058,(R (R Z5325 u90 90) u91 91),Z2058,Z2058⟩,⟨(R u100 Z2709 100),Z5856,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4018 u12 12) u76 76),Z7338,(R u7 Z342 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4884 u12 12) u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2223,(R Z5423 u91 91),Z2223,Z2223⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6298,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4275 u90 90),(R Z7594 u28 28),(R u78 Z691 78)⟩,⟨Z1729,(R Z5121 u84 84),Z1729,Z1729⟩,⟨Z2402,Z5546,Z2402,Z2402⟩,⟨Z3359,Z6590,Z3359,Z3359⟩⟩,⟨⟨Z882,Z4594,Z7791,Z882⟩,⟨(R Z1897 u53 53),Z5224,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5718,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z6846 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z6888,(R u1 Z15 1)⟩,⟨Z942,Z4691,Z942,Z942⟩,⟨Z1953,Z5260,Z1953,Z1953⟩,⟨Z2611,Z5772,Z2611,Z2611⟩⟩,⟨⟨Z247,Z3854,Z7163,Z247⟩,⟨Z1183,(R (R Z4821 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u121 Z2112 121),(R Z5351 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u119 (R u117 Z2852 117) 119),Z6018,(R u119 (R u117 Z2852 117) 119),(R u119 (R u117 Z2852 117) 119)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4124 u84 84),Z7479,(R u65 Z427 65)⟩,⟨Z1574,(R Z5064 u84 84),Z1574,Z1574⟩,⟨Z2254,(R Z5466 u91 91),Z2254,Z2254⟩,⟨Z3071,Z6390,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),(R Z4358 u91 91),(R Z7645 u28 28),(R u71 Z736 71)⟩,⟨Z1763,(R Z5157 u84 84),Z1763,Z1763⟩,⟨Z2435,Z5574,Z2435,Z2435⟩,⟨Z3425,Z6694,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z6920,(R u65 Z31 65)⟩,⟨Z989,(R (R (R Z4765 u12 12) u76 76) u84 84),Z989,Z989⟩,⟨Z1977,Z5279,Z1977,Z1977⟩,⟨(R u119 Z2652 119),Z5796,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z309 7),Z3885,Z7225,(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R (R Z4852 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5380 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2878,(R Z6130 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z517 u12 12),(R Z4191 u90 90),(R Z7518 u88 88),(R Z517 u12 12)⟩,⟨(R Z1605 u91 91),(R (R Z5082 u84 84) u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2295,(R Z5493 u91 91),Z2295,Z2295⟩,⟨(R u126 Z3207 126),Z6466,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z788 78),Z4411,(R Z7712 u88 88),(R u78 Z788 78)⟩,⟨(R u100 Z1847 100),(R Z5185 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2461,Z5609,Z2461,Z2461⟩,⟨Z3491,Z6762,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R Z6987 u88 88),(R u65 Z64 65)⟩,⟨Z1070,(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),Z1070,Z1070⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5302,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R Z2689 u36 36),Z5827,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3995 u12 12) u76 76),Z7275,(R u71 Z330 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z4870 u12 12) u76 76),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2198,(R Z5405 u90 90),Z2198,Z2198⟩,⟨(R u121 Z2949 121),Z6218,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4243,(R (R Z7578 u28 28) u88 88),(R u78 Z631 78)⟩,⟨(R u65 Z1692 65),(R Z5106 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z5519,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,(R Z6538 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z847 65),Z4551,(R Z7749 u28 28),(R u65 Z847 65)⟩,⟨(R u100 Z1863 100),(R Z5207 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2505 u128 128),Z5637,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z7032,Z141⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z4803 u12 12) u76 76) u91 91),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2067 100),(R Z5330 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u119 (R u117 Z2749 117) 119),Z5868,(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4023 u12 12) u76 76),Z7367,(R u71 Z362 71)⟩,⟨(R Z1499 u125 125),(R (R Z4889 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2228,(R Z5428 u91 91),Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z6318,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4303 u90 90),Z7612,(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1735 u36 36),(R Z5126 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2409,Z5552,Z2409,Z2409⟩,⟨Z3376,Z6610,Z3376,Z3376⟩⟩,⟨⟨Z897,Z4616,Z7813,Z897⟩,⟨(R u117 Z1905 117),Z5229,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5738,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3610,Z6864,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z6892,(R u65 Z19 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1959,Z5266,Z1959,Z1959⟩,⟨Z2623,Z5777,Z2623,Z2623⟩⟩,⟨⟨(R Z271 u14 14),Z3861,Z7195,(R Z271 u14 14)⟩,⟨Z1193,(R (R Z4828 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u121 Z2121 121),(R Z5366 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u119 Z2856 119),Z6050,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z436,(R (R Z4132 u84 84) u91 91),Z7492,Z436⟩,⟨Z1581,(R Z5068 u84 84),Z1581,Z1581⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5472 u91 91),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6410 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4367 u91 91),Z7668,(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),(R Z5163 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2440,Z5580,Z2440,Z2440⟩,⟨Z3441,(R Z6720 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z6949 u28 28),Z35⟩,⟨Z1023,(R (R (R Z4769 u12 12) u76 76) u91 91),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5285,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2663,Z5801,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7241 u88 88),(R u7 Z317 7)⟩,⟨Z1296,(R (R Z4857 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2171,(R Z5384 u90 90),Z2171,Z2171⟩,⟨(R (R Z2904 u54 54) u64 64),Z6150,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4203,(R Z7528 u28 28),(R Z541 u76 76)⟩,⟨Z1638,(R (R Z5087 u84 84) u90 90),Z1638,Z1638⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5502 u91 91),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6482,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z800 78),Z4427,(R Z7720 u88 88),(R u78 Z800 78)⟩,⟨(R u100 Z1851 100),(R (R Z5193 u90 90) u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5616,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,Z6793,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z6992 u28 28),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z4789 u12 12) u76 76) u90 90),Z1079,Z1079⟩,⟨Z2044,Z5311,Z2044,Z2044⟩,⟨Z2694,Z5840,Z2694,Z2694⟩⟩,⟨⟨Z334,(R (R Z4006 u12 12) u76 76),Z7283,Z334⟩,⟨Z1447,(R (R Z4875 u12 12) u76 76),Z1447,Z1447⟩,⟨Z2210,(R Z5410 u90 90),Z2210,Z2210⟩,⟨(R u121 Z2955 121),Z6246,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,(R (R Z4255 u90 90) u91 91),(R Z7585 u88 88),Z644⟩,⟨(R u65 Z1700 65),(R Z5110 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5535,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3337,(R Z6554 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),Z4564,(R Z7761 u28 28),(R u65 Z854 65)⟩,⟨(R u100 Z1867 100),(R Z5212 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2515 57),Z5646,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R Z6832 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3800,(R Z7097 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1132 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5337 u90 90),Z2071,Z2071⟩,⟨(R u119 (R u117 Z2761 117) 119),Z5966,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4028 u12 12) u76 76),(R Z7412 u88 88),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z4895 u12 12) u76 76),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2234,(R Z5435 u91 91),Z2234,Z2234⟩,⟨(R u57 Z3030 57),Z6338,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z705,(R Z4315 u91 91),Z7616,Z705⟩,⟨(R u100 Z1740 100),(R Z5141 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2422,Z5557,Z2422,Z2422⟩,⟨Z3384,Z6630,Z3384,Z3384⟩⟩,⟨⟨(R Z913 u84 84),Z4628,Z7821,(R Z913 u84 84)⟩,⟨Z1919,Z5236,Z1919,Z1919⟩,⟨(R (R Z2581 u54 54) u58 58),Z5744,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,Z6869,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z6878,(R u1 Z6 1)⟩,⟨Z924,Z4656,Z7834,Z924⟩,⟨Z1937,Z5241,Z1937,Z1937⟩,⟨Z2590,Z5759,Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R (R Z7118 u28 28) u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4813 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,(R Z5343 u90 90),Z2076,Z2076⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z5990 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4039 u12 12) u76 76),(R Z7442 u88 88),(R u1 Z398 1)⟩,⟨Z1555,(R (R Z4903 u12 12) u76 76),Z1555,Z1555⟩,⟨Z2239,(R Z5455 u91 91),Z2239,Z2239⟩,⟨(R u121 Z3045 121),(R Z6362 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4331 u91 91),Z7625,(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R Z5148 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2428,Z5564,Z2428,Z2428⟩,⟨Z3412,Z6654,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,Z6897,(R u65 Z24 65)⟩,⟨Z974,(R (R (R Z4757 u12 12) u76 76) u84 84),Z974,Z974⟩,⟨Z1969,Z5271,Z1969,Z1969⟩,⟨Z2637,Z5786,Z2637,Z2637⟩⟩,⟨⟨(R u78 Z290 78),Z3868,Z7210,(R u78 Z290 78)⟩,⟨Z1206,(R (R Z4833 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2131,(R Z5372 u90 90),Z2131,Z2131⟩,⟨(R u119 (R u117 Z2863 117) 119),Z6082,(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4152 u84 84),(R Z7502 u28 28),(R (R Z462 u12 12) u14 14)⟩,⟨Z1594,(R (R Z5074 u84 84) u90 90),Z1594,Z1594⟩,⟨Z2274,(R Z5480 u91 91),Z2274,Z2274⟩,⟨(R Z3118 u128 128),Z6430,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z758,Z4391,(R (R Z7688 u28 28) u88 88),Z758⟩,⟨(R u100 Z1794 100),(R Z5176 u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2449,Z5599,Z2449,Z2449⟩,⟨Z3449,Z6729,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z6966,(R u1 Z40 1)⟩,⟨Z1051,(R (R Z4775 u12 12) u76 76),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z5292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2671,Z5814,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7258,(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R (R Z4862 u12 12) u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2185,(R Z5395 u90 90),Z2185,Z2185⟩,⟨(R u57 Z2939 57),(R Z6190 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,Z4215,Z7549,Z615⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z5095 u84 84) u91 91),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2332,Z5511,Z2332,Z2332⟩,⟨(R u119 Z3257 119),(R Z6506 u88 88),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u1 Z817 1),Z4447,(R Z7733 u28 28),(R u1 Z817 1)⟩,⟨(R u100 Z1856 100),(R Z5199 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2485,Z5626,Z2485,Z2485⟩,⟨Z3512,Z6801,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R Z6999 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1090 30),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),(R (R Z5321 u90 90) u91 91),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2703,Z5852,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4012 u12 12) u76 76),Z7308,(R u7 Z339 7)⟩,⟨Z1485,(R (R Z4881 u12 12) u76 76),Z1485,Z1485⟩,⟨Z2220,(R Z5418 u91 91),Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4271 u90 90),(R Z7591 u28 28),(R u78 Z683 78)⟩,⟨Z1712,(R Z5117 u84 84),Z1712,Z1712⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5542,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3353,Z6578,Z3353,Z3353⟩⟩,⟨⟨Z875,Z4582,Z7777,Z875⟩,⟨Z1873,(R Z5220 u91 91),Z1873,Z1873⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5709,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3569,(R Z6841 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6885,(R u1 Z12 1)⟩,⟨Z938,Z4670,Z7849,Z938⟩,⟨(R (R Z1950 u46 46) u54 54),Z5246,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2607,Z5768,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,Z7155,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4818 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5347 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),Z6006,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4043 u12 12) u76 76),Z7469,(R u65 Z421 65)⟩,⟨Z1566,(R Z5060 u84 84),Z1566,Z1566⟩,⟨Z2243,(R Z5462 u91 91),Z2243,Z2243⟩,⟨(R u121 Z3056 121),Z6378,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4348 u91 91),(R (R Z7633 u28 28) u88 88),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),(R Z5154 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2432,Z5570,Z2432,Z2432⟩,⟨Z3420,Z6678,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z6912,(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z4761 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨Z1974,Z5276,Z1974,Z1974⟩,⟨(R u119 Z2646 119),Z5791,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7222,(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R (R Z4849 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R Z5376 u90 90),Z2151,Z2151⟩,⟨(R u119 Z2868 119),Z6114,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z493,(R Z4170 u84 84),(R (R Z7512 u28 28) u88 88),Z493⟩,⟨(R Z1602 u91 91),(R (R Z5079 u84 84) u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u100 Z2282 100),(R Z5488 u91 91),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3123 u128 128),(R Z6450 u88 88),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z783 u12 12),Z4402,(R (R Z7695 u28 28) u88 88),(R Z783 u12 12)⟩,⟨Z1817,(R Z5181 u84 84),Z1817,Z1817⟩,⟨Z2453,Z5603,Z2453,Z2453⟩,⟨Z3472,(R Z6753 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,Z6978,(R u1 Z45 1)⟩,⟨(R u117 Z1062 117),(R (R Z4779 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5298,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z2679,Z5821,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z3991 u12 12) u76 76) u91 91),Z7272,(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),(R (R Z4867 u12 12) u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2194,(R Z5401 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2946 57),Z6206,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,Z4231,Z7561,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5101 u84 84) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z5515,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R Z6522 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z4523,(R Z7739 u28 28),(R u65 Z840 65)⟩,⟨(R u100 Z1860 100),(R Z5203 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2501 u128 128),Z5632,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3524,(R Z6808 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,Z7018,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R (R Z4799 u12 12) u76 76) u91 91),Z1121,Z1121⟩,⟨Z2059,(R (R Z5326 u90 90) u91 91),Z2059,Z2059⟩,⟨(R Z2714 u84 84),Z5860,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4019 u12 12) u76 76),Z7339,(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4886 u12 12) u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2224,(R Z5424 u91 91),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6306 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4283 u90 90),(R Z7595 u28 28),(R u78 Z693 78)⟩,⟨Z1732,(R Z5122 u84 84),Z1732,Z1732⟩,⟨Z2404,Z5548,Z2404,Z2404⟩,⟨Z3372,Z6594,Z3372,Z3372⟩⟩,⟨⟨Z884,Z4596,Z7797,Z884⟩,⟨Z1899,Z5225,Z1899,Z1899⟩,⟨(R u121 Z2547 121),Z5723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z6857,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,Z6889,(R u1 Z16 1)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨Z1954,Z5261,Z1954,Z1954⟩,⟨Z2612,Z5773,Z2612,Z2612⟩⟩,⟨⟨(R Z268 u14 14),Z3858,Z7167,(R Z268 u14 14)⟩,⟨Z1184,(R (R Z4823 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R Z5363 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u119 (R u117 Z2853 117) 119),Z6022,(R u119 (R u117 Z2853 117) 119),(R u119 (R u117 Z2853 117) 119)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4127 u84 84) u90 90),Z7489,(R u65 Z428 65)⟩,⟨Z1577,(R Z5065 u84 84),Z1577,Z1577⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5467 u91 91),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6394,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4359 u91 91),(R Z7648 u28 28),(R u71 Z739 71)⟩,⟨Z1765,(R Z5158 u84 84),Z1765,Z1765⟩,⟨Z2437,Z5575,Z2437,Z2437⟩,⟨Z3427,Z6702,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z6926,(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),Z5280,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2656 119),Z5797,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),Z7231,(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R (R Z4853 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5381 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2897,Z6134,Z2897,Z2897⟩⟩,⟨⟨(R Z518 u12 12),(R Z4192 u90 90),(R Z7520 u88 88),(R Z518 u12 12)⟩,⟨Z1606,(R (R Z5083 u84 84) u90 90),Z1606,Z1606⟩,⟨Z2310,(R Z5496 u91 91),Z2310,Z2310⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6470,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z794,Z4414,(R Z7714 u88 88),Z794⟩,⟨(R u100 Z1848 100),(R Z5186 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2463,Z5610,Z2463,Z2463⟩,⟨Z3495,Z6780,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z6988 u88 88),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z4785 u12 12) u76 76) u90 90),Z1076,Z1076⟩,⟨Z2030,Z5304,Z2030,Z2030⟩,⟨(R Z2690 u36 36),Z5831,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3996 u12 12) u76 76),Z7278,(R u71 Z331 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4871 u12 12) u76 76),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2200,(R Z5406 u90 90),Z2200,Z2200⟩,⟨(R u121 Z2951 121),Z6222,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4244,(R Z7581 u88 88),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),(R Z5107 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),Z5520,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,(R Z6542 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),Z4554,(R Z7751 u28 28),(R u65 Z849 65)⟩,⟨(R u100 Z1864 100),(R Z5208 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2506 u128 128),Z5640,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3546,Z6815,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,Z7048,(R Z162 u12 12)⟩,⟨(R Z1127 u94 94),(R (R (R Z4804 u12 12) u76 76) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2068 100),(R Z5332 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2755 117),Z5954,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4025 u12 12) u76 76),Z7377,(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z4891 u12 12) u76 76),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2230,(R Z5429 u91 91),Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z6322,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4306 u90 90),Z7613,(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1736 u36 36),(R Z5138 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2411,Z5553,Z2411,Z2411⟩,⟨Z3378,Z6614,Z3378,Z3378⟩⟩,⟨⟨Z909,Z4618,Z7818,Z909⟩,⟨(R u117 Z1909 117),Z5232,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2560,Z5740,Z2560,Z2560⟩,⟨Z3611,Z6865,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z6893,(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1960,Z5267,Z1960,Z1960⟩,⟨Z2629,Z5778,Z2629,Z2629⟩⟩,⟨⟨Z286,Z3862,Z7202,Z286⟩,⟨Z1195,(R (R Z4829 u12 12) u76 76),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5367 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u119 Z2858 119),Z6054,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z440,(R Z4135 u84 84),Z7494,Z440⟩,⟨Z1582,(R Z5070 u84 84),Z1582,Z1582⟩,⟨Z2269,(R Z5474 u91 91),Z2269,Z2269⟩,⟨Z3105,Z6414,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z746 71),Z4371,Z7669,(R u71 Z746 71)⟩,⟨(R Z1789 u36 36),(R Z5164 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2443,Z5584,Z2443,Z2443⟩,⟨Z3443,Z6723,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,Z6955,(R u1 Z36 1)⟩,⟨Z1028,(R (R Z4770 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z5286,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2666,Z5804,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7244 u88 88),(R u71 Z318 71)⟩,⟨(R u30 Z1305 30),(R (R Z4858 u12 12) u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2175,(R Z5388 u90 90),Z2175,Z2175⟩,⟨(R u119 Z2905 119),Z6162,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4209,(R Z7529 u28 28),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5088 u84 84) u91 91),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5506 u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6486,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z804,Z4431,(R Z7723 u88 88),Z804⟩,⟨(R u100 Z1852 100),(R Z5194 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5618,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,(R Z6795 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z6994 u28 28),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2046,(R (R Z5313 u90 90) u91 91),Z2046,Z2046⟩,⟨(R u100 Z2695 100),Z5841,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4007 u12 12) u76 76),Z7285,(R u7 Z335 7)⟩,⟨(R u30 Z1450 30),(R (R Z4876 u12 12) u76 76),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2212,(R Z5411 u90 90),Z2212,Z2212⟩,⟨(R u121 Z2956 121),(R Z6250 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,(R (R Z4256 u90 90) u91 91),(R Z7586 u88 88),Z651⟩,⟨(R u65 Z1701 65),(R Z5112 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),Z5536,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,(R Z6558 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),Z4566,(R Z7763 u28 28),(R u65 Z856 65)⟩,⟨(R u100 Z1868 100),(R Z5215 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2516 57),Z5650,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3551,(R Z6835 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3823,Z7099,(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1135 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R Z5338 u90 90),Z2072,Z2072⟩,⟨(R (R u117 Z2770 117) u125 125),Z5970,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4030 u12 12) u76 76),(R Z7413 u28 28),(R Z386 u88 88)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z4896 u12 12) u76 76),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2235,(R Z5437 u91 91),Z2235,Z2235⟩,⟨(R u57 Z3031 57),Z6342,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4316 u91 91),Z7619,(R u7 Z707 7)⟩,⟨(R u100 Z1741 100),(R Z5143 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2423,Z5559,Z2423,Z2423⟩,⟨Z3385,Z6634,Z3385,Z3385⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4639,Z7823,(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5237,Z1924,Z1924⟩,⟨(R (R Z2582 u54 54) u58 58),Z5745,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3635,Z6870,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40144 ok40144)
