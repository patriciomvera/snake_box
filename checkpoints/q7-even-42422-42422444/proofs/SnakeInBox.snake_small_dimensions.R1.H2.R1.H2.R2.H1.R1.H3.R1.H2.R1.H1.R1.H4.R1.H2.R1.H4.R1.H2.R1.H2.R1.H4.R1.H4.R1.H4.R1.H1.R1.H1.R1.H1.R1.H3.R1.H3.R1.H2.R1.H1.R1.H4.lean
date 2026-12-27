import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995090955) (lf 6125039693076896153626) (lf 57349)) (node (lf 58827831861283) (lf 8486484153190006341676) (lf 58827831861283) (lf 58827831861283)) (node (lf 16107798728) (lf 7896161336625625464904) (lf 16107798728) (lf 16107798728)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 7379562406379015110684) (lf 972881985465417790) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 1117009263874179124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 9150621005030519259220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 134703329247300) (lf 3187075) (lf 3187075))) (node (node (lf 14563942551) (lf 1026920777309929512) (lf 14563942551) (lf 14563942551)) (node (lf 106115624272032) (lf 9371900852629469298742) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862875) (lf 1103472077786349576) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244337) (lf 7010555456314998652936) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 126450951569448) (lf 6375596055) (lf 6375596055)) (node (lf 5973286983) (lf 1144037459110920250) (lf 5973286983) (lf 5973286983)) (node (lf 6913040425) (lf 1130522263658627092) (lf 6913040425) (lf 6913040425)) (node (lf 3342697) (lf 6125039689778361270292) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 1144040757645852683) (lf 6494001601647080685604) (lf 1335443)) (node (lf 97318390243469) (lf 1116992771199516724) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 8412697192288196706376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 8781623061066245931070) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 123152416636980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 8855464093750886432854) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 1130522266477199422) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320429716) (lf 136347495383080) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 1103500665089097736) (lf 15101321377) (lf 15101321377)) (node (lf 3227973) (lf 6493920523659648335884) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 1026915279751774252) (lf 2885984291) (lf 2885984291)) (node (lf 972888033719779464) (lf 7527172407557188288576) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8120770601) (lf 138001058545686) (lf 8120770601) (lf 8120770601)) (node (lf 3506547) (lf 6493974572352735019030) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 7969786164642314584102) (lf 11074084997)) (node (lf 1958055) (lf 954868679756480564) (lf 1958055) (lf 1958055)) (node (lf 9003002018649834291348) (lf 9371981927318366765128) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783959) (lf 1130522264866586662) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161240211) (lf 94561490010152) (lf 14161240211) (lf 14161240211)) (node (lf 483357) (lf 1117024657037197364) (lf 483357) (lf 483357)) (node (lf 122610379350171) (lf 1080983764853407834) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 1130522267014070342) (lf 3162391) (lf 3162391))) (node (node (lf 119857237680274) (lf 1008916274136809512) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377215173) (lf 1144019866924613690) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 6051225687487578062860) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 94565114003500) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8486457142587358347328) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 1103478676064174106) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506559) (lf 7010528442413815775254) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605864921497911300) (lf 1144000075715215388) (lf 7969903260431649685546) (lf 79791760605864921497911300)) (node (lf 11216124835161333628944) (lf 1035937872303685684) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 135804653068439) (lf 8412679184486756958292) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007277) (lf 138001058758704) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856606773254) (lf 116553870114856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719620923899934) (lf 7527136373262611120182) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832803997) (lf 1080990361923174502) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 5682263782215928414216) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682645) (lf 1008923970718318632) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 1008922871206674490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1103469879568367636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 891813890684928012) (lf 3440987) (lf 3440987))) (node (node (lf 10847144912192639614982) (lf 8265042159511796252716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 139654084813030) (lf 1130500274231050272) (lf 139654084813030) (lf 139654084813030)) (node (lf 105557411659787) (lf 8191210135125922136086) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 548869) (lf 125351036928011) (lf 828753601236353050) (lf 548869)) (node (lf 10994736881380117200906) (lf 8486529189186280128556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839167571) (lf 954873079279550536) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 112160656171140) (lf 8412580074508629049372) (lf 972886383511928902) (lf 112160656171140)) (node (lf 105015777091751) (lf 1026938369496236084) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495457864) (lf 9372062998708729348180) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260675) (lf 138002266783818) (lf 3260675) (lf 3260675))) (node (node (lf 10805747849) (lf 1144014369366392872) (lf 10805747849) (lf 10805747849)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373654) (lf 1130496974085505032) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506485) (lf 7305793433487435923464) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 139646433312808) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 1117018059967332410) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 1130488178931875862) (lf 8121016393) (lf 8121016393)) (node (lf 3457387) (lf 828753600833699860) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 864776894657396764) (lf 828755800930730020) (lf 1089541)) (node (lf 1062946280693907620) (lf 116553870164020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522516036) (lf 8412724213885960978504) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147447) (lf 1130500274633703462) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981870487788011548) (lf 8781623064364780814404) (lf 1204243)) (node (lf 12953526455) (lf 1035953265466703924) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 9371981935014948159574) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 1103490773510832196) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 963875879145439272) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 9372062982216054931510) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 1130534357481406472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 7305577262904345001996) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1116987273641361452) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 8412616123096857378880) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605524254760) (lf 1130511268676403222) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3408249) (lf 7453205264187376533526) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 864776894657495068) (lf 909828290939273254) (lf 13221601413)) (node (lf 35737416605737) (lf 1026926274868150324) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 9150666034429723279432) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 1103478677137915946) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122309) (lf 963864884028997672) (lf 46732801122309) (lf 46732801122309)) (node (lf 434221) (lf 900819985864540214) (lf 434221) (lf 434221)) (node (lf 9224371956933029675210) (lf 8486529217773582450784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 1130534361642156102) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 1080973869248479272) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 981894675969933370) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 138001058463756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424597) (lf 6051252709085342334988) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565637) (lf 7379562415175108132908) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 9371900858127027437632) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327)) (node (lf 864776894657298439) (lf 8191120063133374562326) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 13422895236) (lf 900805692213379100) (lf 891813893100847152) (lf 13422895236)) (node (lf 132504104607917) (lf 1144024264971190324) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 9150548947436481200212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 1130511270421233712) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546408279781031942) (lf 125351036878888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114341567) (lf 8412580088802280210486) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 5903651732698609958920) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 1117010363385823272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007083520195) (lf 1144030862041055290) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 1130494775867523092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211615) (lf 5903633724897170210836) (lf 3211615) (lf 3211615))) (node (node (lf 26940786663461) (lf 8855337969871575646252) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 9150611986836148224064) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 1130507970812559392) (lf 16175194289) (lf 16175194289)) (node (lf 117653515960331) (lf 8191237156723686408214) (lf 117653515960331) (lf 117653515960331))))) (node (node (node (node (lf 548875) (lf 136347495383051) (lf 972878685319921696) (lf 548875)) (node (lf 3288703019) (lf 1080958476085968940) (lf 3288703019) (lf 3288703019)) (node (lf 14698586323) (lf 8043744296414825070664) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1103489671851704356) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 9371810766343270563868) (lf 7305793463174249873470) (lf 253969)) (node (lf 135802102669463) (lf 1117010363385823284) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 9150566962934502342742) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 134706147819630) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 116553870164008) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 8191327221019652587528) (lf 3162431) (lf 3162431))) (node (node (lf 10625756967207516225552) (lf 94561892728876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125765) (lf 1117019159478976570) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584129097) (lf 1130493676490096662) (lf 7584129097) (lf 7584129097)) (node (lf 3285391) (lf 8781541973183208931348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1080949679992406044) (lf 855785095276511268) (lf 4630585349)) (node (lf 1450155) (lf 125351036928052) (lf 1450155) (lf 1450155)) (node (lf 119311307530437) (lf 9371954905720602493000) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 8486529180390187106332) (lf 8191327257303536304202) (lf 10134659219)) (node (lf 136352328261814) (lf 1144039658134208564) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 9372062999808240975958) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 1103500669115629636) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1035933474257109032) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 963875879145439290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 1130485979237498892) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 8781316788803793485836) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 8486322023603420708908) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1130522263792844822) (lf 16175177957) (lf 16175177957)) (node (lf 3539321) (lf 828752501456273430) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7231862348606289805445) (lf 963856087936040988) (lf 7969849215037097885734) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 1116998268757737524) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 8265096220299510841420) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708437688) (lf 1130507971483648042) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295408787) (lf 94565113888808) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 981884780365168694) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 9371981940512506298464) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 1130534361910591562) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 1117004865827602472) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 109958276907066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024071) (lf 1130514566540247052) (lf 6913024071) (lf 6913024071)) (node (lf 3408215) (lf 828752500785184780) (lf 3408215) (lf 3408215))) (node (node (lf 125355399856260) (lf 8486367059599694495788) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480331) (lf 8855401031261475225664) (lf 15906480331) (lf 15906480331)) (node (lf 13503521126143666995278) (lf 1130522264061280282) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 112155286634507) (lf 7969786155846221561878) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 614411) (lf 981870486714007580) (lf 8781532981377116962864) (lf 614411)) (node (lf 12282388643) (lf 112157300195380) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1008922871877861460) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 1130514568956166192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 136347495333928) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592305) (lf 7896107283534492270646) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451407) (lf 1130480481410842632) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 6493992579054663139336) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1026943867054456872) (lf 2214846491) (lf 2214846491)) (node (lf 126457260597442) (lf 1144031961552699450) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108016365720846502) (lf 1130500273425743892) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 7010438369321756573716) (lf 3408225) (lf 3408225))) (node (node (lf 3288670247) (lf 8855355984270085161004) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 9371981922920320254016) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1130512368859136032) (lf 974931) (lf 974931)) (node (lf 126450682724363) (lf 8191246163922941165590) (lf 126450682724363) (lf 126450682724363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976068271767563) (lf 8781541979780278698016) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 100059450884148) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 8855401035659521736776) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 8486403079600620503068) (lf 8191246185913173721150) (lf 647199)) (node (lf 135802505322647) (lf 1117012562409111604) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 1008923971389489238) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 1103490773108179006) (lf 3211529) (lf 3211529))) (node (node (lf 14564139169) (lf 125351036928040) (lf 14564139169) (lf 14564139169)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 1130511267736879112) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 5903624713299868942348) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 954857684640104492) (lf 15101075617) (lf 15101075617)) (node (lf 14564270277) (lf 139646433312826) (lf 14564270277) (lf 14564270277)) (node (lf 6778593321) (lf 1130496975025029142) (lf 6778593321) (lf 6778593321)) (node (lf 3359091) (lf 5903651740395191353366) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 7084324429206577840156) (lf 7969903257133114802212) (lf 4630683653)) (node (lf 1400999) (lf 136347495383092) (lf 1400999) (lf 1400999)) (node (lf 9003002018649834406084) (lf 9150611991234194735176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 1130512369261789222) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 9150620974244193681436) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1144040757645852724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1035947768177016922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 1103512763743715396) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 1144019866924613672) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 1035933474257109050) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 828744804203675660) (lf 3342667) (lf 3342667))) (node (node (lf 29139809902627) (lf 981879282807029804) (lf 29139809902627) (lf 29139809902627)) (node (lf 13691871426) (lf 8486421113790339317824) (lf 13691871426) (lf 13691871426)) (node (lf 15906676909) (lf 1130491477735243802) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 828753600967917590) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 1035913683047710748) (lf 7969786166841337839658) (lf 581639)) (node (lf 62125695639569) (lf 963880277192015924) (lf 62125695639569) (lf 62125695639569)) (node (lf 122609976631495) (lf 9150593979034708475980) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089211) (lf 1130522265135022122) (lf 2089211) (lf 2089211))) (node (node (lf 14295408773) (lf 3892740136) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 100062672142390) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 8855473108646722584676) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 1130534363252768862) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 1035944469373550632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1035940071326974010) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663)) (node (lf 3277145) (lf 7969759128750899150860) (lf 3277145) (lf 3277145))) (node (node (lf 56628540153895) (lf 9371810775139363586092) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 9371927879724791709760) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 1103473178908606496) (lf 140203907735783) (lf 140203907735783)) (node (lf 918828887084204043) (lf 972878684648833046) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 42334217805837) (lf 85769020981276) (lf 8191327243009885143088) (lf 42334217805837)) (node (lf 1499191) (lf 1026937269984591924) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8486529211176512684116) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443678910) (lf 1130525564072607792) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416376981) (lf 900819985864507432) (lf 12416376981) (lf 12416376981)) (node (lf 106115691389089) (lf 8486403093894271664182) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658228184424664121374) (lf 1130485978969063432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 828753600028393480) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1035953265466703912) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1144034160575987770) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1130507970007253012) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 6125012668180596998164) (lf 3424613) (lf 3424613))) (node (node (lf 2751766537) (lf 9150539918246993887276) (lf 2751766537) (lf 2751766537)) (node (lf 16175079629) (lf 9150666030031676768320) (lf 16175079629) (lf 16175079629)) (node (lf 1666396739890462770) (lf 1103503965234642976) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136347495333899) (lf 8781559988681230073878) (lf 136347495333899) (lf 136347495333899)))))) (node (node (node (node (node (lf 90117) (lf 116553870163979) (lf 7010483408616565243930) (lf 90117)) (node (lf 10994520700901422022666) (lf 8855419034664868462636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16107962572) (lf 8265096218100487585864) (lf 16107962572) (lf 16107962572)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 7527136358968959959068) (lf 909834889216999492) (lf 112711552835717)) (node (lf 105015777091763) (lf 1144030862041055284) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 9371981933915436531796) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 134703463465030) (lf 3195139) (lf 3195139))) (node (node (lf 12416376969) (lf 1035927976698888232) (lf 12416376969) (lf 12416376969)) (node (lf 106115624206496) (lf 8265105215404137693238) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862871) (lf 1130493675550572552) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260721) (lf 855785093397463048) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 1080990361923141672) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1035953265466703930) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121098343) (lf 1130525562193559572) (lf 8121098343) (lf 8121098343)) (node (lf 3359083) (lf 7305631310497920057364) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 774704900767809564) (lf 828753601907441700) (lf 1597587)) (node (lf 130304007577741) (lf 105557411708980) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 8486484168583169130568) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 1103475378334548006) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 9150539909450900865052) (lf 7969885260326791331908) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 1080987063388209204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 9150611998930776129622) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 1103503967247908926) (lf 3178765) (lf 3178765))) (node (node (lf 972878684649324680) (lf 139646432919592) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1613893) (lf 1080963973644107830) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1130522262853320712) (lf 15101305049) (lf 15101305049)) (node (lf 3260741) (lf 828743704692031500) (lf 3260741) (lf 3260741))) (node (node (lf 2886000675) (lf 1035922479140732972) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 13282160192310947151912) (lf 1103486372377247766) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3539315) (lf 7010483406417541988374) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 855785095410728998) (lf 13221568645)) (node (lf 1958079) (lf 963875879145439284) (lf 1958079) (lf 1958079)) (node (lf 1761367) (lf 1080973869248757832) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1130525563401519142) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 819749693805658152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532533) (lf 1144046255204073524) (lf 532533) (lf 532533)) (node (lf 122610245066907) (lf 1144034160576118874) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 1103503967784779846) (lf 3211543) (lf 3211543))) (node (node (lf 14631010459) (lf 1026930672914726952) (lf 14631010459) (lf 14631010459)) (node (lf 117111478853765) (lf 918844280247222330) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497435301) (lf 1103478675124649996) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 6125012663782550487052) (lf 3490125) (lf 3490125))) (node (node (lf 88253503491431971867082756) (lf 1080958476085575724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 954868681233039424) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 1130500273828397082) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539327) (lf 7305676347593705472022) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205152082650513412) (lf 819740897981153308) (lf 8191327239711350259754) (lf 9740205152082650513412)) (node (lf 12953460909) (lf 109958276907060) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 8486466160781729382484) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007261) (lf 1103486374122078256) (lf 2007261) (lf 2007261))) (node (node (lf 10256777031044682629126) (lf 117653515960360) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719070832541726) (lf 7822284278442500816950) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14832738461) (lf 1117019159479009382) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 5903624711100845686792) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682637) (lf 1026938369496236072) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 116555346772026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526567) (lf 1130491477332590612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 972878683977744396) (lf 3473755) (lf 3473755))) (node (node (lf 127005875298467) (lf 8412616112101741101100) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480269) (lf 9371954901322555981888) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 134702523744288) (lf 1974385) (lf 1974385)) (node (lf 109955995041803) (lf 8781505945485701529622) (lf 109955995041803) (lf 109955995041803))))) (node (node (node (node (lf 155655) (lf 126450682773515) (lf 7969903251635556663322) (lf 155655)) (node (lf 11544125602) (lf 9150611975841031946284) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 8855392028460266979400) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 112161729912964) (lf 8486367050803601473564) (lf 1071965575314260038) (lf 112161729912964)) (node (lf 105015777091735) (lf 1035945568885194804) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498056) (lf 8412697199984778100822) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3285391) (lf 134704671424600) (lf 3285391) (lf 3285391))) (node (node (lf 12416458901) (lf 105557411708968) (lf 12416458901) (lf 12416458901)) (node (lf 5033730115) (lf 9371909859828724056118) (lf 5033730115) (lf 5033730115)) (node (lf 139653010940122) (lf 1103478674856214536) (lf 139653010940122) (lf 139653010940122)) (node (lf 3359031) (lf 7969876220142187741192) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 1117024657037197352) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899512329) (lf 1144039658134208570) (lf 4899512329) (lf 4899512329)) (node (lf 8121016361) (lf 1103469879702585366) (lf 8121016361) (lf 8121016361)) (node (lf 3506539) (lf 7969759133148945661972) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 900805692213231644) (lf 7969759141945038684196) (lf 872488965)) (node (lf 1062946280693907596) (lf 117653516009524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 8486511190180933402696) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 134702523793446) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 7969903275824812474438) (lf 1543675923)) (node (lf 136902151184567) (lf 125351439925300) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 1144031961552863318) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 1130512371275055172) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 981890277923356712) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042086981) (lf 900825483422728250) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1144008871808237612) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 8486403099391829803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1103490770423824406) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 7969714098252183502870) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 900805692213329948) (lf 972878685722574886) (lf 11074183301)) (node (lf 26941055115281) (lf 1035933474257109044) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232641372183) (lf 9372026963314640552008) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 1130500274902138922) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 981879282806915112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434205) (lf 918834384642457654) (lf 434205) (lf 434205)) (node (lf 9224371956933029675162) (lf 9150612004428334268512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 1103500669518282826) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 1117002666804314152) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1008916274136809530) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 1130507969470382092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473749) (lf 6125039685380314759180) (lf 3473749) (lf 3473749))) (node (node (lf 94569074278532) (lf 7527136367765052981292) (lf 94569074278532) (lf 94569074278532)) (node (lf 182524098150412) (lf 8043744292016778559552) (lf 182524098150412) (lf 182524098150412)) (node (lf 61030076833871) (lf 1130511268944838682) (lf 61030076833871) (lf 61030076833871)) (node (lf 94560953106439) (lf 7231916392896497319958) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 106507) (lf 918820090991296540) (lf 972878686393663536) (lf 106507)) (node (lf 131954281685164) (lf 954875276826345524) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076770979996205891734) (lf 8265123246295321624660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826438225983) (lf 1103490772168654896) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282159251) (lf 126450682724392) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 8486367065097252634678) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 1117024657037197418) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 7969687068957837836296) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 1035947767908483112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 1035945568885194810) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 1103475377126588436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 6272568606372032331796) (lf 3277151) (lf 3277151))) (node (node (lf 22542605918217) (lf 9150485875051465343020) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 9371972915721065496640) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 1103489671583268896) (lf 16175177905) (lf 16175177905)) (node (lf 119852807651339) (lf 8781532967083465801750) (lf 119852807651339) (lf 119852807651339))))) (node (node (node (node (lf 286739) (lf 105560230330375) (lf 7969876233336327274528) (lf 286739)) (node (lf 26941055131661) (lf 1116987273641803820) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 8265105225299742343240) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1103490771363348516) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 8043681221830785957916) (lf 7969876249829001691198) (lf 647185)) (node (lf 105015642841239) (lf 1144031961552699444) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 9371927891819419615318) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 117653516009512) (lf 14564139157) (lf 14564139157)) (node (lf 14161584323) (lf 1026920777712959542) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1103486371437723656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 8781623031379431981064) (lf 3244351) (lf 3244351))) (node (node (lf 12953329821) (lf 864785690750517292) (lf 12953329821) (lf 12953329821)) (node (lf 110514274869385) (lf 1144040757645852730) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584129065) (lf 1103473178237517846) (lf 7584129065) (lf 7584129065)) (node (lf 3309935) (lf 7969903248337021779988) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 1116978477548240924) (lf 882806693040783396) (lf 1409392645)) (node (lf 1450151) (lf 126450682773556) (lf 1450151) (lf 1450151)) (node (lf 117112149942421) (lf 8486529204579442917448) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 1103489671985922086) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 9150611967044938924060) (lf 8781623067663315697738) (lf 10403094675)) (node (lf 4228341803) (lf 126450951569460) (lf 4228341803) (lf 4228341803)) (node (lf 9150593986187843240136) (lf 8412724223781565628506) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293455) (lf 1130522266879852612) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 105560230330408) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 981890277923356730) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 1130488178260787212) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 5903633720499123699724) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 9371765739143089799212) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 9371846814931498893376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 1130525562327777302) (lf 16175177933) (lf 16175177933)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 981870486713958428) (lf 7969903258232626429990) (lf 73735)) (node (lf 62125695672337) (lf 1144019866924613684) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 9150539935839179931724) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121531563521802424) (lf 1130511270018580522) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670547) (lf 1080958476085461032) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 1008906378532044854) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1117015860944126048) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 1103503968992739416) (lf 3277083) (lf 3277083))) (node (node (lf 1946329101) (lf 963886874261880872) (lf 1946329101) (lf 1946329101)) (node (lf 8412670170696942895236) (lf 1080973869248479290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1103500665357533196) (lf 7986864231) (lf 7986864231)) (node (lf 3424599) (lf 7969732107153134878732) (lf 3424599) (lf 3424599))) (node (node (lf 125355869642884) (lf 864785693569187884) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980237) (lf 9150548936441364922432) (lf 13758980237) (lf 13758980237)) (node (lf 13503584177088541573198) (lf 1130525562596212762) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 139646432772107) (lf 8191147084731138834454) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 1155085) (lf 1008892084880883740) (lf 7969885249331675054128) (lf 1155085)) (node (lf 12282388627) (lf 1117004865827602484) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 8855446078252865290324) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 1103500667773452336) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117659959222418) (lf 139646432870440) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356162593) (lf 8043681236124437119030) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 1103463281693196296) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 828752500516749320) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1035951066443415592) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575462789314) (lf 1035947767908483130) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1071983720075411622) (lf 134702523645972) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 7969669061156398088212) (lf 3440993) (lf 3440993))) (node (node (lf 2751782921) (lf 9150503889449974857772) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 1080969471202246720) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1103492970118201376) (lf 811091) (lf 811091)) (node (lf 7113965575) (lf 8781541974282720559126) (lf 7113965575) (lf 7113965575))))) (node (node (node (node (lf 1204357) (lf 963886874261880843) (lf 7969903254934091546656) (lf 1204357)) (node (lf 97318390292621) (lf 864791188308672564) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 1103500666968145956) (lf 2040053) (lf 2040053))) (node (node (lf 9961593097067841011718) (lf 9150485866255372320796) (lf 8781541996272953114686) (lf 9961593097067841011718)) (node (lf 135801968320663) (lf 1144034160575987764) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 8855446079352376918102) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 1130512370872401982) (lf 3227913) (lf 3227913))) (node (node (lf 14564139145) (lf 126450682773544) (lf 14564139145) (lf 14564139145)) (node (lf 15235342531) (lf 1035927976967716918) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212065) (lf 1103490769484300296) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 123158188531868) (lf 963864884029063212) (lf 123158188531868) (lf 123158188531868)) (node (lf 13490495625) (lf 1117024657037197370) (lf 13490495625) (lf 13490495625)) (node (lf 8121098313) (lf 1103478675795738646) (lf 8121098313) (lf 8121098313)) (node (lf 3391859) (lf 7010456384819777716246) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 7379472334386467536924) (lf 828755801064947750) (lf 4630814725)) (node (lf 1564843) (lf 139646432919604) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406036) (lf 1035937872572366920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130775) (lf 1103492970520854566) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 1116978477548781596) (lf 12013723795) (lf 12013723795)) (node (lf 532539) (lf 131948912394292) (lf 532539) (lf 532539)) (node (lf 1558297154224275482) (lf 8855473103149164445786) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 1130534361507938372) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 954873077803057192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 105560230330426) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 7305586270103599759372) (lf 3375437) (lf 3375437))) (node (node (lf 29140078370853) (lf 1008900880973905964) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631403723) (lf 9371864829330008408128) (lf 14631403723) (lf 14631403723)) (node (lf 15906480301) (lf 1130493676758532122) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 85769020932124) (lf 891813892698193962) (lf 1122313)) (node (lf 11215908654132547092496) (lf 981894675969933364) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609976631447) (lf 9150611993433217990732) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 105557411659816) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705567) (lf 1116992771199549494) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 9150621013826612281444) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 5460866824533992112136) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230805) (lf 1080980466318344232) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630151028807) (lf 112157300195386) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365639) (lf 1103464382010146836) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342681) (lf 828759097855049740) (lf 3342681) (lf 3342681))) (node (node (lf 10846928731713944436742) (lf 7527172396562072010796) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14832738501) (lf 8412724209487914467392) (lf 14832738501) (lf 14832738501)) (node (lf 16175194343) (lf 1130494776672829472) (lf 16175194343) (lf 16175194343)) (node (lf 1026915279751708683) (lf 7231979443291280621590) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 80999653353768227677749252) (lf 1080949679992553500) (lf 8781623053369664536624) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 1035944469373550644) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 8855464092651374805076) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443547838) (lf 1130534360165761072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563860629) (lf 954863182198259752) (lf 14563860629) (lf 14563860629)) (node (lf 106115288670369) (lf 9150485880549023481910) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 1130488177992351752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326251) (lf 7010510420318724866056) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 1080989262411497512) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1035951066443415610) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584145509) (lf 1103489670777962516) (lf 7584145509) (lf 7584145509)) (node (lf 3457381) (lf 7305604288900155785236) (lf 3457381) (lf 3457381))) (node (node (lf 3288670217) (lf 8265105209906579554348) (lf 3288670217) (lf 3288670217)) (node (lf 16175079625) (lf 9372026958916594040896) (lf 16175079625) (lf 16175079625)) (node (lf 2023669) (lf 1130525562998865952) (lf 2023669) (lf 2023669)) (node (lf 100059450884103) (lf 8781623039076013375510) (lf 100059450884103) (lf 100059450884103)))))) (node (node (node (node (node (lf 155653) (lf 117653516009483) (lf 7305631313796454940698) (lf 155653)) (node (lf 10994736873683535806474) (lf 9150566939844758159404) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16107962568) (lf 8412670170690432434248) (lf 16107962568) (lf 16107962568)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 7822284264148849655836) (lf 972885284000301124) (lf 112711552966797)) (node (lf 101717107957927) (lf 981902372551442484) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 1117009263874359380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 138001998348358) (lf 3219847) (lf 3219847))) (node (node (lf 14563860617) (lf 100062672109608) (lf 14563860617) (lf 14563860617)) (node (lf 106115221553312) (lf 8486466144289054965814) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699612375) (lf 1103473177297993736) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309873) (lf 972878683709308936) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 1117019159478976552) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 125351439925306) (lf 4899528713) (lf 4899528713)) (node (lf 7584145481) (lf 1103512760522489876) (lf 7584145481) (lf 7584145481)) (node (lf 3391851) (lf 7969714097152671875092) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 85765396955164) (lf 7305658340891777351716) (lf 1597603)) (node (lf 130303739076749) (lf 109955995090996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 9150566955237920948296) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1130496976098770982) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 8265105201110486532124) (lf 8781541999571487998020) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 1117015860944044084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 9371972927815693402198) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 972878685320429704) (lf 900825483422728232) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 46734412161093) (lf 1144014369366818870) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1103503963624030216) (lf 15101304993) (lf 15101304993)) (node (lf 3342661) (lf 7010429357724455305228) (lf 3342661) (lf 3342661))) (node (node (lf 3422871587) (lf 94565113954348) (lf 3422871587) (lf 3422871587)) (node (lf 50033081294923) (lf 8043681241621995257920) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196221107966115880) (lf 1130507970141470742) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3252619) (lf 7231844335302459260950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 819740897712701468) (lf 882806693175001126) (lf 10000375941)) (node (lf 1071961176731369638) (lf 981890277923356724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232775721031) (lf 1117002666804592712) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 1103512761730449446) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 94561892663336) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 1144050653250650164) (lf 532525) (lf 532525)) (node (lf 122610245001371) (lf 9372026973210245202010) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 1130525565549002822) (lf 3227927) (lf 3227927))) (node (node (lf 119857237680274) (lf 1035937872303685672) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907571875973) (lf 954873077803057210) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260036) (lf 1130500272888872972) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375445) (lf 7305604284502109274124) (lf 3375445) (lf 3375445))) (node (node (lf 88255274378863047984037892) (lf 1116987273641410604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182524098199620) (lf 8855392024062220468288) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826572574823) (lf 134702523695130) (lf 69826572574823) (lf 69826572574823)) (node (lf 85765396856843) (lf 7453250300183650320406) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 9740205152083120300038) (lf 9150404801462079504412) (lf 8781623050071129653290) (lf 9740205152083120300038)) (node (lf 16174686381) (lf 1080973869248479284) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 963886875604074580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941725) (lf 1130507971886301232) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044238822162438) (lf 119852807651368) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 7896071254737473241142) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1144040757645885542) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6124985639985762959368) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 1035945568885194792) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 1080980466318344250) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 1103472078591655956) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 7969885229540465754124) (lf 3490139) (lf 3490139))) (node (node (lf 15503646887) (lf 8486403088396713525292) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 8486529200181396406336) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 138001058627616) (lf 7584210993) (lf 7584210993)) (node (lf 112155286732811) (lf 7453367393773962166294) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 155659) (lf 7114014727) (lf 828753601639006240) (lf 155659)) (node (lf 1417261) (lf 1035922479409578028) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 138001058660388) (lf 2056419) (lf 2056419))) (node (node (lf 112161730035853) (lf 864776897476165660) (lf 972888582535184458) (lf 112161730035853)) (node (lf 101717107859607) (lf 117654858416180) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 8486484176279750525014) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 134705074077790) (lf 3318163) (lf 3318163))) (node (node (lf 14563942549) (lf 109955995090984) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 981884781439172662) (lf 5033746499) (lf 5033746499)) (node (lf 139653010940118) (lf 1130500272620437512) (lf 139653010940118) (lf 139653010940118)) (node (lf 3408183) (lf 7969885227341442498568) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 1144050653250650152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973286921) (lf 126450951569466) (lf 5973286921) (lf 5973286921)) (node (lf 6912811049) (lf 1130491477466808342) (lf 6912811049) (lf 6912811049)) (node (lf 3162479) (lf 7969786154746709934100) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409359877) (lf 1026906483658653724) (lf 828759099465662500) (lf 1409359877)) (node (lf 1062944631225090188) (lf 119852807700532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 1008916274808094792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 138001058676774) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 9371927859933582409756) (lf 8191327255104513048646) (lf 1812111379)) (node (lf 16711622839) (lf 1080989262411497524) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 9150666042126304673878) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 1103492972534120516) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 1008911876090232872) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 918839882200645690) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 900825485704495168) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098570) (lf 1130512368188047382) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 8191075027137100775446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 918820090991247388) (lf 999900283486847014) (lf 13221666949)) (node (lf 62125695672361) (lf 105560230330420) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 9372062992111659581512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 138001058709546) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981046450943836164) (lf 1026915279751708712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 368669) (lf 954863182198292534) (lf 368669) (lf 368669)) (node (lf 9224371956933029609626) (lf 9371972933313251541088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 1130522267282505802) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 1144024264971190312) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167502018) (lf 1026930672914726970) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820014244) (lf 1103489670241091596) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490133) (lf 7305631306099873546252) (lf 3490133) (lf 3490133))) (node (node (lf 125355869642914) (lf 7822284272944942678060) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980293) (lf 8265105220901695832128) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324303) (lf 1130512368456482842) (lf 69826438324303) (lf 69826438324303)) (node (lf 94560953106443) (lf 7305703369191469744150) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 221195) (lf 954848888547131420) (lf 7969849220534656024624) (lf 221195)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8412724220483030745172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640414) (lf 1130512369932877872) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429642899) (lf 7113965608) (lf 14429642899) (lf 14429642899)) (node (lf 139650863194294) (lf 864791191127326774) (lf 139650863194294) (lf 139650863194294)) (node (lf 52232909938767) (lf 1144050653250650218) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 7969714090555602108424) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 119853881704488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 117654858416186) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1130496974890811412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))) (node (node (lf 2751782949) (lf 9371846803936382615596) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 8855473088855513284672) (lf 7449731147) (lf 7449731147)) (node (lf 132507124990128) (lf 1130511269347491872) (lf 132507124990128) (lf 132507124990128)) (node (lf 123151745187851) (lf 7453376400973216923670) (lf 123151745187851) (lf 123151745187851))))) (node (node (node (node (lf 548883) (lf 954873077803057159) (lf 8781532972581023940640) (lf 548883)) (node (lf 24741897609229) (lf 1144008871808679980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 8412679177889687191624) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1130512369127571492) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 8265042150715703230492) (lf 8781532989073698357310) (lf 253963)) (node (lf 100617327796375) (lf 1008926169741606964) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 8412724221582542372950) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 1103489673596534846) (lf 3383707) (lf 3383707))) (node (node (lf 12416458889) (lf 119852807700520) (lf 12416458889) (lf 12416458889)) (node (lf 15235326147) (lf 8855464076158700388406) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818520) (lf 1130507969201946632) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 15100813469) (lf 900814488306352172) (lf 15100813469) (lf 15100813469)) (node (lf 14564270279) (lf 131948912394298) (lf 14564270279) (lf 14564270279)) (node (lf 8121000009) (lf 1130494776001740822) (lf 8121000009) (lf 8121000009)) (node (lf 3342703) (lf 8781559987581718446100) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 774704901304713244) (lf 891813892295540772) (lf 2483134469)) (node (lf 1564849) (lf 7114014772) (lf 1564849) (lf 1564849)) (node (lf 119311307415701) (lf 1026930673317609544) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1130511269750145062) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1035913683316555804) (lf 8781650096957661364312) (lf 12013707411)) (node (lf 4228341787) (lf 1080990361923141684) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 1103503967650562116) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1080969471201902632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1008911876090232890) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1103469879031496716) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 6124994649384040972300) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 864785690750566444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1103512760656707606) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 7969732112650693017622) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 1008892084880834588) (lf 8191327237512327004198) (lf 188423)) (node (lf 35737416572945) (lf 918844280247222324) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881943) (lf 8265105227498765598796) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 1130512369530224682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537312389) (lf 1116987273641295912) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956087) (lf 1026920777309962294) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1144037459111002208) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 1103512765085892696) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 1008922871206674472) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 1117002666804314170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 1103503963892465676) (lf 7449927751) (lf 7449927751)) (node (lf 3178841) (lf 828753600296828940) (lf 3178841) (lf 3178841))) (node (node (lf 1368103) (lf 8855301941074556616748) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9371909865326282195008) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541540430) (lf 1130534358689366042) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 94561490010123) (lf 8781442895090918227990) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 24740152582149) (lf 1026906483658801180) (lf 8781541988576371720240) (lf 24740152582149)) (node (lf 100067571941522) (lf 963886874261880884) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603593) (lf 9150593983432754987092) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 1130522265537675312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805764245) (lf 100059450884136) (lf 10805764245) (lf 10805764245)) (node (lf 4362477601) (lf 8265042165009354391606) (lf 4362477601) (lf 4362477601)) (node (lf 69825364418639) (lf 1130484879457419272) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 8191093033839028895752) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1117015860944044072) (lf 4228128799) (lf 4228128799)) (node (lf 126458200129735) (lf 119853881704506) (lf 126458200129735) (lf 126458200129735)) (node (lf 1108012517094375590) (lf 138001058529300) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 8781325800401094754324) (lf 3490145) (lf 3490145))) (node (node (lf 26940786647049) (lf 7896161321232462676012) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101173961) (lf 1116998268758081600) (lf 15101173961) (lf 15101173961)) (node (lf 811059) (lf 1130514567882424352) (lf 811059) (lf 811059)) (node (lf 7113965579) (lf 7969903249436533407766) (lf 7113965579) (lf 7113965579))))) (node (node (node (node (lf 1335429) (lf 1035945568885194763) (lf 8191327234213792120864) (lf 1335429)) (node (lf 95119232770189) (lf 100062672109620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 9371909869724328706120) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1103503965503078436) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 9150503880653881835548) (lf 7969903271426765963326) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1026943867054456884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 9150593984532266614870) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 1130514569895690302) (lf 3260681) (lf 3260681))) (node (node (lf 828750302433935496) (lf 7114014760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14161633475) (lf 8855473083357955145782) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 1130512367248523272) (lf 15101321433) (lf 15101321433)) (node (lf 3178821) (lf 6124985642184786214924) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 981879282806980652) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1144046255204073530) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098281) (lf 1130500273559961622) (lf 8121098281) (lf 8121098281)) (node (lf 3424627) (lf 6125039690877872898070) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 8043555121041219354652) (lf 828759099599880230) (lf 9463472261)) (node (lf 1958059) (lf 900825483422728244) (lf 1958059) (lf 1958059)) (node (lf 9002984002601856041108) (lf 8855473093253559795784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 1130514568285077542) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 9150666010240467468316) (lf 14161207443) (lf 14161207443)) (node (lf 483381) (lf 136347495776308) (lf 483381) (lf 483381)) (node (lf 1558297154224209946) (lf 9150621008329054142554) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277077) (lf 1130514570432561222) (lf 3277077) (lf 3277077))) (node (node (lf 120407060603027) (lf 963880277192015912) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 1080969471201902650) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549)) (node (lf 3391821) (lf 7453160222693544607756) (lf 3391821) (lf 3391821))) (node (node (lf 55528357437477) (lf 1026915279751823404) (lf 55528357437477) (lf 55528357437477)) (node (lf 119860459299010) (lf 7896161332227578953792) (lf 119860459299010) (lf 119860459299010)) (node (lf 1957999) (lf 1130494776270176282) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 6494019608349008805910) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061023700435124228) (lf 1080949679992504348) (lf 972878685991010346) (lf 9740061023700435124228)) (node (lf 11216124826914660876304) (lf 1008916274136809524) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 8043744303011894837332) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 1130534359763107882) (lf 2056429) (lf 2056429))) (node (node (lf 954848892909928580) (lf 109955995041832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935570974) (lf 1144014369366425654) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101304989) (lf 9371981942711529554020) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 5682227753418909384712) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 1117009263874179112) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 1117004865827602490) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1130485979774369812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 7969786150348663422988) (lf 3359067) (lf 3359067))) (node (node (lf 10847144904496058220550) (lf 7822320301741961707564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906480325) (lf 8486511185782886891584) (lf 15906480325) (lf 15906480325)) (node (lf 17114734831) (lf 1130496975696117792) (lf 17114734831) (lf 17114734831)) (node (lf 1080958476085461003) (lf 7305766419586253045782) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548388380) (lf 882809992917844030) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 116555346772020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 9150611997831264501844) (lf 66526426882121) (lf 66526426882121)) (node (lf 9408965512754617893054) (lf 134702926594110) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805764233) (lf 981884780365135912) (lf 10805764233) (lf 10805764233)) (node (lf 869299194036617376) (lf 9371846809433940754486) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 105785658223678075989245982) (lf 1103469878763061256) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 8191102041038283653128) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1117018059967332392) (lf 6375596059) (lf 6375596059)) (node (lf 4899528773) (lf 123152416636986) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 1130514567077117972) (lf 8121016421) (lf 8121016421)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533))) (node (node (lf 1400875) (lf 8486466138791496826924) (lf 1400875) (lf 1400875)) (node (lf 131956429390024) (lf 9372062987713613070400) (lf 131956429390024) (lf 131956429390024)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437)) (node (lf 105557411708935) (lf 8781650060673777647638) (lf 105557411708935) (lf 105557411708935)))))) (node (node (node (node (node (lf 286725) (lf 119852807700491) (lf 7969714100451206758426) (lf 286725)) (node (lf 10994736881380184383498) (lf 9150593961442522431532) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 94568470126724) (lf 8043645193033766928412) (lf 909835988728627270) (lf 94568470126724)) (node (lf 101717107957911) (lf 1008923970718318644) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 9150666041026793046100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3252619) (lf 134703731900490) (lf 3252619) (lf 3252619))) (node (node (lf 14564139159) (lf 1116992771199516712) (lf 14564139159) (lf 14564139159)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479638) (lf 1130494775062216712) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3473717) (lf 7969849198544423469064) (lf 3473717) (lf 3473717))) (node (node (lf 35736342732817) (lf 1144040757645852712) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973286981) (lf 1080989262411497530) (lf 5973286981) (lf 5973286981)) (node (lf 7584145449) (lf 1130534358286712852) (lf 7584145449) (lf 7584145449)) (node (lf 3441003) (lf 6494001592850987663380) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106663500726404) (lf 85765799608348) (lf 8191102056431446442020) (lf 106663500726404)) (node (lf 792728653582860428) (lf 112155286782004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 9371927884122838220872) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1103478676869480486) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 9150548916650155622428) (lf 8191327254005001420868) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 1144037459110920244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 9150621006130030886998) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320413320) (lf 954868679756480552) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55530505183301) (lf 9372026953419035902006) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272225) (lf 1130525561388253192) (lf 15101272225) (lf 15101272225)) (node (lf 3162439) (lf 7231790286609372577804) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 1080958476085526572) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 8265042170506912530496) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605658472488) (lf 1103489670912180246) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3375481) (lf 7305631311597431685142) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 85765799706652) (lf 891813892429758502) (lf 11074117765)) (node (lf 1450033) (lf 1008911876090232884) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1144024264971468872) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 1130534359494672422) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 900814488306286632) (lf 46732801187861) (lf 46732801187861)) (node (lf 532509) (lf 864791188308705334) (lf 532509) (lf 532509)) (node (lf 120410684874907) (lf 9372063002007264231514) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 1103512763877933126) (lf 3277079) (lf 3277079))) (node (node (lf 14631002258) (lf 109958276907048) (lf 14631002258) (lf 14631002258)) (node (lf 125908377247941) (lf 963880277192015930) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 134702523580428) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391829) (lf 7969687071156861091852) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565667) (lf 1144008871808286764) (lf 125905692565667) (lf 125905692565667)) (node (lf 182524098199564) (lf 9150539929242110165056) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574799) (lf 138001058578458) (lf 69826572574799) (lf 69826572574799)) (node (lf 85765799510027) (lf 7969759134248457289750) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 13490004101) (lf 864776894657544220) (lf 855785096081817648) (lf 13490004101)) (node (lf 16174817457) (lf 1117002666804314164) (lf 16174817457) (lf 16174817457)) (node (lf 8191327264458147414166) (lf 8855401042256591503444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 137455329968348) (lf 1103489672657010736) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10256777044239291965446) (lf 123151745187880) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200686117047) (lf 8043645207327418089526) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034775) (lf 9150666050922397696102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 6493920521460625080328) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 1080981565829988392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 1117009263874179130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1103473178103300116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 7969903243938975268876) (lf 3162463) (lf 3162463))) (node (node (lf 126456052375714) (lf 900814490588217388) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 8855464081656258527296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 1103486373048336416) (lf 16175194349) (lf 16175194349)) (node (lf 116553870114827) (lf 7969876227838769135638) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 286731) (lf 7114014731) (lf 7969759139746015428640) (lf 286731)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 9371900862525073948744) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453707908) (lf 9150449837458353291292) (lf 1071967774337515594) (lf 918828892453707908)) (node (lf 135802102669479) (lf 1080981565829988404) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 8855419057754612645974) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 138003608961118) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 112155286781992) (lf 12416360585) (lf 12416360585)) (node (lf 13356277955) (lf 9371927874227233570870) (lf 13356277955) (lf 13356277955)) (node (lf 139652943790294) (lf 134702523547656) (lf 139652943790294) (lf 139652943790294)) (node (lf 3522871) (lf 7969903241739952013320) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 819749693805723692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512069) (lf 1080990361923141690) (lf 13490512069) (lf 13490512069)) (node (lf 8121098341) (lf 1103472078725873686) (lf 8121098341) (lf 8121098341)) (node (lf 3244399) (lf 8781442893991406600212) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483101701) (lf 1035913683047612444) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 1062946280693858444) (lf 123151745237044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 9150593976835685220424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 1103486373450989606) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 9150593952646429409308) (lf 8781623065464292442182) (lf 1812127763)) (node (lf 16711688377) (lf 1117018059967332404) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 9372026971011221946454) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 1130514570298343492) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 1026926274868150312) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 954868679756480570) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1103464381473275916) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8191020978444014092300) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 8412535047308448284716) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8855337980866691924032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 1130514567211335702) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 8781370837496880168982) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 954848888547082268) (lf 1071957877524906022) (lf 13221798021)) (node (lf 35737416605713) (lf 1080969471201902644) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 7896161338824648720460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437720) (lf 1103486373719425066) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537312403) (lf 1035922479140667432) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 963870381587251254) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 9150621011627589025888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 1130525565817438282) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1035940071326973992) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 1035937872303685690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7969714092754625363980) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 8265006130714777223212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738507) (lf 8412679173491640680512) (lf 14832738507) (lf 14832738507)) (node (lf 69826438291535) (lf 1130514567479771162) (lf 69826438291535) (lf 69826438291535)) (node (lf 3489988619) (lf 7453277321781414592534) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 352267) (lf 963856087936090140) (lf 7969876242132420296752) (lf 352267)) (node (lf 3959873587) (lf 1026932871938015284) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8486511196778003169364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640382) (lf 1103492971191943216) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429905047) (lf 131948911951912) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 9372063014101892137072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 6125057697579801018376) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 1144034160575987752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117661167575234) (lf 1117010363385823290) (lf 117661167575234) (lf 117661167575234)) (node (lf 1108016365720846534) (lf 1103478675661520916) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375457) (lf 828744804740546580) (lf 3375457) (lf 3375457))) (node (node (lf 26940786663433) (lf 8486421102795223040044) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1103490771094913056) (lf 974947) (lf 974947)) (node (lf 125351036878859) (lf 7969885235038023893014) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 548899) (lf 1026932871938015243) (lf 7969885240535582031904) (lf 548899)) (node (lf 26941055082509) (lf 9150666019036560490540) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 963880278534307912) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1103492970386636836) (lf 1728691) (lf 1728691))) (node (node (lf 253959) (lf 8412616103305648078876) (lf 7969885257028256448574) (lf 253959)) (node (lf 105015642742935) (lf 119853881704500) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 8486511197877514797142) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 14563942537) (lf 123151745237032) (lf 14563942537) (lf 14563942537)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1103489669972656136) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454621) (lf 918828887084269612) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512009) (lf 136347495776314) (lf 13490512009) (lf 13490512009)) (node (lf 8120999977) (lf 1103475377260806166) (lf 8120999977) (lf 8120999977)) (node (lf 3482023) (lf 8781650059574266019860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 774704901707366428) (lf 972878685588357156) (lf 4630618117)) (node (lf 1958065) (lf 131948912001076) (lf 1958065) (lf 1958065)) (node (lf 121510330671253) (lf 8855464086054305038408) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 1103490771497566246) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 8855473069064303984668) (lf 14161191059) (lf 14161191059)) (node (lf 3959775259) (lf 1117019159478976564) (lf 3959775259) (lf 3959775259)) (node (lf 52232909840411) (lf 9371972930014716657754) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 1130525565414785092) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1116998268757737512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 1026926274868150330) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 6272568601973985820684) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 900814488306401324) (lf 1351717) (lf 1351717)) (node (lf 119860459299010) (lf 8412634137495366893632) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906676941) (lf 1130534358420930582) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 6494001593950499291158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 1026906483658752028) (lf 828759099868315690) (lf 319495)) (node (lf 62126769446953) (lf 954873077803057204) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 9150548943038434689100) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905573990584) (lf 1130514568553513002) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14295474325) (lf 1144008871808172072) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956063) (lf 1035927976698921014) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853149) (lf 9372063005305799114848) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 1130534362850115672) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 1026937269984591912) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 1144024264971190330) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449927719) (lf 1130525561656688652) (lf 7449927719) (lf 7449927719)) (node (lf 3227993) (lf 828755799320117260) (lf 3227993) (lf 3227993))) (node (node (lf 30239321546787) (lf 9150449846254446313516) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849485) (lf 981890278997311552) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538450182222) (lf 1103472079396962336) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 94561892663307) (lf 855785094336987158) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 42334217707533) (lf 1035913683047759900) (lf 7969903263730184568880) (lf 42334217707533)) (node (lf 1387137825643986964) (lf 1008922871206674484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 9371954912317672259668) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 1103503966308384816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134659209) (lf 864791188308672552) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 8412616117599299239990) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 1103464381204840456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 6494001586253917896712) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 1144037459110920232) (lf 6375612447) (lf 6375612447)) (node (lf 126458200121538) (lf 1117012562409111610) (lf 126458200121538) (lf 126458200121538)) (node (lf 1108016365720617126) (lf 1103486372243030036) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 6051225691885624573972) (lf 3514795) (lf 3514795))) (node (node (lf 3288670245) (lf 8265096202707324796972) (lf 3288670245) (lf 3288670245)) (node (lf 16174915785) (lf 1144019866924957760) (lf 16174915785) (lf 16174915785)) (node (lf 679987) (lf 1130522264463933472) (lf 679987) (lf 679987)) (node (lf 131948911951883) (lf 8191264178321450680342) (lf 131948911951883) (lf 131948911951883))))) (node (node (node (node (lf 1597573) (lf 1117015860944044043) (lf 8781623044573571514400) (lf 1597573)) (node (lf 130303739125901) (lf 1080963973643681844) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1103512761596231716) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 7896161312436369653788) (lf 8191327250706466537534) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 1035951066443415604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 8486529212276024311894) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1103500668712976446) (lf 3293449) (lf 3293449))) (node (node (lf 972865490509791368) (lf 131948912001064) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15235375299) (lf 9150620988537844842550) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 1130514566271811592) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 6272559594774731063308) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 1008900880973856812) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 1144050653250650170) (lf 14564270217) (lf 14564270217)) (node (lf 7583899689) (lf 134702523662358) (lf 7583899689) (lf 7583899689)) (node (lf 3473779) (lf 6272613643467817746454) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000343173) (lf 8412490002516081475612) (lf 7010555472807673069606) (lf 10000343173)) (node (lf 1564839) (lf 918839882200645684) (lf 1564839) (lf 1564839)) (node (lf 9003002017000365523092) (lf 9150620998433449492552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 1103500667102363686) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 9372062967922403770396) (lf 12013756563) (lf 12013756563)) (node (lf 483373) (lf 139646433312820) (lf 483373) (lf 483373)) (node (lf 1558295504352788506) (lf 9371981937213971415130) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326229) (lf 1103500669249847366) (lf 3326229) (lf 3326229))) (node (node (lf 10470252690) (lf 981894675969933352) (lf 10470252690) (lf 10470252690)) (node (lf 125907840344261) (lf 1116998268757737530) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 1103475376589717516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 7969669056758351577100) (lf 3440973) (lf 3440973))) (node (node (lf 55528894308389) (lf 1035922479140782124) (lf 55528894308389) (lf 55528894308389)) (node (lf 14631395522) (lf 8265096213702441074752) (lf 14631395522) (lf 14631395522)) (node (lf 62129856929895) (lf 1130496975293464602) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441023) (lf 828755799991205910) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548339228) (lf 7969885246033140170794) (lf 9740205138888510980100)) (node (lf 11216124835161333661712) (lf 1026930672914726964) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 134702523875376) (lf 2056413) (lf 2056413))) (node (node (lf 1237015) (lf 112155286732840) (lf 1237015) (lf 1237015)) (node (lf 11732696719620923932702) (lf 7379562420672666271798) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 14832804045) (lf 9150666049822886068324) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 5903588682303826657288) (lf 3293473) (lf 3293473))) (node (node (lf 88521223348365) (lf 1144030862041055272) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 963886874261880890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 1130488178797658132) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391835) (lf 855785093665898508) (lf 3391835) (lf 3391835))) (node (node (lf 10847144912192706764806) (lf 8043681230626878980140) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13758931085) (lf 1008911876761583680) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 1103478676466827296) (lf 17114718439) (lf 17114718439)) (node (lf 3892740107) (lf 7969849206241004863510) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 81000834017446539126980612) (lf 1144000075715264540) (lf 891817192172601406) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 1080980466318344244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 8855473099850629562452) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 138001461477438) (lf 3162371) (lf 3162371))) (node (node (lf 12416458903) (lf 1008906378532012072) (lf 12416458903) (lf 12416458903)) (node (lf 106115624272048) (lf 9371864823832450269238) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195735) (lf 1130491476527284232) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 828759097586614280) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 1144039658134208552) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1117015860944044090) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040457) (lf 1103500665894404116) (lf 6913040457) (lf 6913040457)) (node (lf 3309929) (lf 6051252713483388846100) (lf 3309929) (lf 3309929))) (node (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034056904) (lf 9150503904843137646664) (lf 15034056904) (lf 15034056904)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267)) (node (lf 105557411708939) (lf 6051252716781923729434) (lf 105557411708939) (lf 105557411708939)))))))
set_option maxRecDepth 524288 in
private def p38149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c38186810d561b0404d80e311a6110c8a0435ba2d2025c10e8e5d047e391c0d182211cf601bc32c883d05da0bbc1ad483da2d2025c1108e7b03de087472e81a304f2453441e516b8f661b928b4c09722cf08d48b151658f6a1b3a8b1c65d22c308ec115515f8f661c9a8aec09b0d9e456e3da86ac812f025c74951598dae06328abc18b22ab026c4ef86d6a2a7196c0a151518cb20bb48a7c235060944ee340869700b9025e04b823b1cba01bc32f8659047e08d47238e7b0346083c1098e211ab2011c043814922760bb417782f91bfa0d6c69481cb021e00848a2816886b707bc05389ef00ae062c36b86db0d021a1c35586e50d36026c0ee806500ba153c1ad80311d92435475d513b8476397404b82351cf6083c71082131ab2011c043823f1c8e068c13c828b227636da8a6c05703b61b943408697014a27bc8a6800500b944ee02381cb004245146ea8179015e44ec8a6810f1a51453602b81ef01c2076c89ec6c70f221baa89dcdd5015e05e402b865f1b0e05a408a8d29005a07bc052912b81c20174883c6c114271ecc34b4a118db20ef63da86b8812f025c1de823f046a391c73d81e9039a3882465c3c1075d208e17c8e928f970f4c1dd46738ce61c0e05480af142519ce02a865905da09e411f80e91c8e1b240d181db04031a34376409790462344462823b1cba08041de912b0a5a1f2c3e6865b1196196446b80970c221814167870305da09e411f82351c8e0a8c73d81db0dd21a1c35786730136029c0528dfd140b0454694467391a60eac33985ad13fb1ef43db87848e073a4c17787cb0f9a025c17c82f71bfa1c0c73d4823918a196c465865f1406375409889fd104605a4502823501f20c12506c6ed01361a343594a058cb244f41764a038cb627b204bc9ef1bfa025c6ea81791b6e27f64f98e92839b073400e81d293e7196414582f905d9025e4f78dfd012a02441de912b0cb6050c0a381550292055c00d80210152361c6ac803300f61a9c34386bb012e073c71081bf019527be32d817102e627ba4f8c1a303b504ae2858ed8812f025c32d8659047e08d411d89f11c8e39ec72e8ed90346143c285844302560bb413c81db0dd61a2c36389f31baa051c05480b901ca36da4f9c179107b44f46db412b812a024432d82ef13e6096c6ea86fd02e21a046fe86f1032e080c099812b107927ce32d8143028e065c05c8dfd02e636da4f8c65b030205f44f7cdb71baa27b605c814693d3096c4f3c09b0dfa277e3d986aa8e07196c32c80a704b61bf438186810d161aac36e809b11a63b642858511031e05244ef81431ba9277e0a4814b029a361c6ac89db808a021a469c65b07de0fac34acec921f63b421dec3bd0cba1834302823f046a391c73d81f111aa17b42b888d30b06233a1ded13b077a18142fe82ad0ca10ef64fe84710cba196c32c860d0bfa0b3c2a3854513e628144f483bd0732432c4ef89ed13ce3b4431183a90cde276c3dc83f90d2a27843b784e90a2927a62fe865d0c1a1514302858313de15bc1c89106877b196c4f48a1114060cfc19a83bd13e127be32d89e5141a280419f8335077a27ba502c04f229a183430283851d92281486a49f38c1a17f432e85450c0a27cc4f588d50b1a283c502d13f0ae127ce32d89f293fb197430686050bfa3b5c4fe8a050a8e1514327804f13d60e348a6d0d11a51452e00f9149804a072a8a3c04321a1284e8a28dd4940b197432d860d0c0a17f42a2864f13e70cfc19a8a13140a27cc1dec3bd07523b424fed13d13f9451632d814693fb44fc76b865d0c1e183430285fd1b6e15142b889fd21aa11aa4fec65b0cb227f48a1c4472283143c76c49fd93fa162c464513f85123a4a89ec28b1d2544ee32c82ed055e3a4a89cc5d90cf144de30f833d09be10e2349c6930e1d44d630d84a50c9d1a463a6864d0d221eba897d12f0f7144ce07782a2a263188c338512f8d2a1e9c326512d8c620d74226512b937a0af44d051298c461932893c1ad004d44963178670a2471eec38551218a2a1d1c3db8770a23f035c0b4511d8c3e103c24984e101ae10ea88dc40b0855446626a8666a22f18ec88ac49d221d1e763ce85f88e931eb43a451138cb218dc33c51118e8a1d763dd875ca21f186c327510d889a1d143a7c7bb0e9d442e28a87ab0f5a1dca884c61d0a8a199421c51078b361674463510588ea440e2048428a203006c011834ea1ff117c22c80c2a1fb0c5c1db50fb862e0efa87ccb8f0b16247a000c0070002077487bc25d21eb1b943d986fca1e7117c28447118f661c42878c6590ccd43be1b8864506dd43b639690eb8f221b1a0d6c1ab035a1862874c6070c2611a232ac6390ca9439e01180dc8ecf1ecc3b350e58b76199a32bc61b0cad438e30d86370ca543862908404a1bf19645cc446d8c0a11a45b6446788da182423350dd8a4a199a86dc5190ccd436668f84b71a4d435e23484670c8a4352865c311219543561c790d3861e0dc2868c39b00d1433e290850aa19b0e5c1b850cb879a0eda864c39706dd431e1cb8404a18b138c33350c389b6199a860c3a9097d42fe33790bd8f4e42ee3dd87b8a173184c3048c9b8aea31ce120856e98cf319c63984771935319e23d848118cd42de314864c9607104c20a802695eb139c20684b895e32bd4578848516052bd623d847d15e9) (ReplayFast.packedGroup 6 0x357a6c0cd81012e075402b865b0c1a181433f88d10f9a15e42e085cd21f6279c8f791db014e04542d58df48b8f015c03792070b82171c904c20522b7026c8ad86f2a40f01bc02b916d04be173437e8205240b1ecc3784d818cb2271c15e89aa964736045918d40a4070fc41f691df22863544900c3970d0f00f403446818cb6395c87d8e54825b015c04d86af0d0e1ba435586810dfa19640d1919313e204b42a782790d160bb44c482ef0b8a09828ffc65b0776477c1e0802b00f947f60d1855d03c147ee02b89f103be157472a51f98f4a1ba28fbc0a5014233c28f7c0a523b616ac68f4d8383d207bc6814d81842e084c70245cf8cb20a2c4f982ed05de08ec2e7810323b9173e501913f0b9e37745018dbf020603e40838d091ada36048ea8a138db61a6e3d2869a8b9f280c6c1810301f233ec2e78d5f142647526c1c10301f2041c2e786810d2e1b5c6c08cff23aa358a6c0c65b0cb2062c0c8814b0a22360428585131b05173e02b86590d561b9404d83ed07e247a40f791930b96173c4c451e98cb6347c87d8d1ca3ab015c0f791d4a3c3025c11f865923e647a48fb91e114060a2c4f98dbd05da376c1778171020603e46838d6900a6052c8ab51e1847e47dc8f4865b0cb236548f08173030247bc6ed51f780de47da8f4c0a723d2376a8f0c23f1b2a478402a809723e6196404d86ab0d5e1a0434386d70d8a08ec71291f91bb60be4176827901c147e68f080550cb6196407080e304f2110c17682ef032214442838e430896139c2758e39198643ec2d58e3ca3ef08ec71251f58292062a8f9c65b07da0fc48f8ce3d21f638e28f7d0cf1c8547b60ca850aa3d7015404d917101d147a605291e7822a341a8f0c0a9015e47828f2c65b0cb2110c225850f1c85478e05280a10f9633c28f0d1451b79477e32d90fb07760f4c6a74ce18aaa33828eec0a7014a33fa69dc65d0c1a18142f685711a75476e11d80a7014a37748ecc1151a111a1611d9145016635b48a9814900ae196417c914105da350413c803300f61a8c35286810d0a1b9437f81df04ba16fc2e28a14a3af05cc0bc8db8a2eb1bcc8ba825c9a7717942ab8ce09647083c69d4b1b8cb22c9459185c516354756016805ca3a738f42ae8ebca3a345dc03f51cf8f6a1a924f3c9e704b947363e58d3ca397196c6de8dcf0aba43ec6e651c99a9e460c6ab51c7808e021a8e2c071238e015c8c18e5b0cb205f48e2809b13d21abc177868705da1ba413c81dea38f029c0528ddd01fa34228e2d1831cb612dc0be807100ae280c10691c1013602940508d091a82470e8d391aaa383083403880570d5a1abc34286870d9e1cd437481dd0026005c09b83af02920f0403c808d1a8146fe03780570346464c10291bd8dce46ee3da86f2a2df45bc37451b980ae464a8dbc5c1197d46d671e8d1f2326029487b51b382e205348d8c09b00fa46be35587b30d4546b6050821704b946ae01e8086a35319645c985c11719469e32f80fd234b03dc0b451a38cbe00f401f816ca2870fb41f88ebc8d1f1cc404d868f0d691a3637286ed0d021a3434b872f22854686343919f8d5e026a8cec09b0d561abc34086870d2e1cac8a1d14300c1466e3d2872aa3331bb43b6872ea32f015c02c8e38a32b37ec4f98e8ea327068c0ee51919cda463e2ae830d06cd1f2e32d87caa31b1964308860505460c1417651838cb619648c1518b80de462611d8e4aa30f45046f0518582e205cc6e18a031b39460e22f850ea303196c1f683f122ff39c487d8e6ca2fb43ec762517b9b9a43ec6e7517980ba0014070516da2da026a8bbc6a522eb1ed437f412b8256026a8b9c7a50d892fce32c8bfb17e617245f651718d8a45be3d286ae825704ac358516d8d66097c382c68d0e0945a60bc817d1b65450e0048360a27f01b40378dbe93df36fc0bc8d9893bf1ecc360483d80ba1c0e04d89df0d2d1b4e3c886d28d1719640ff89230b92246a33fc65911a2235c2e488ce8ce70e3c1a8435ba2be1b5a04bc097046a39ea095c68b0d8e038204bc12b012e1974123823b045104b602b8659013627a435782ef0d0e0bb4374827903b504ae11f8703025605248a98dd522d2025c10e8e5d0cb61964749812d1bfa0be44f98db7023205e43398ed70886450a096d169012e088473d835b1a52029410e8e5d1c8e068c02b8703025605248a98dd5008e0224037820d0cb220f417682ef04b61bf434083df07a619fc3788ebb1da2080c018830b025a0062411ca130dc90d6e095814922a60d6c6ea4703825605248a98dd522d2025c1108e7b047e391c0f78d2906b73a4c08a810f1bfa052c6c3412ba2d2025c1108e7b06b634a4411812b03de44fc723412ba2d204ac6fe91411baa208c13c835b1a52014c04b821d1cba27bc34086c10dca27c472382971b6e1c0c0bc80e093df208c8b48097044239ec1ad8d29014a014c0958dfd0c22181434b805d13de00b46c3810b229b08fc151514182ae454a411c12b1bfa196441182ec93df014c07a805d005a361a1adc12b1bfa0454749412ba2d2025c1108e7b0cb619644f780a7047e391c02b835b1a52450413c8e930516046c6db8ed70e06038436086810dae063428885130255450611f8e4706b634a402b9169012e088473d80a713de061410e8e5d00de196c32c82ed22a20bbc081818b1b6e)) (q (ReplayFast.packedGroup 6 0x45565e18b7c9b63223415d88789787197c06281691786216c6d4c2bd10f12f0e6dc865f018a075c6e382a9245e17f43078da908762f0c1798dc9051207c46de4bc3978629326d4c0c51ac636e405381d71b8e0ab41548279245e041c08d8d8913e633ec02a91db005a07d40f786c11b7636f43d980470512069c34b86fd1b92072c02f82f3041a097c2cd8bf49787031c5e14d3b8442471a5bec2351b852db60c9816896c736f40f78dc28ebf36cc3358db68e1f006c01e870b82de05122e3d155031d11b63c886b083af11b4387846d03ae196416c923c88db075c914922b059e11b42e38d890e161d1e07c80f506011c2e2e381d7245248ac32d86591abe1c2c6e9850b0cbe17f4307874716c6128c21d47478cbe06640b48879018e28d2385c5c70cb62dd486f81d7245248ac167866b09d237545be8199046e0c0a2e3c65b028648342368a0315b2437c317865f0bfa183c2e3843b0e16462c5cb470b8cb62dd486f8659092212845b685072421171e501846d1aba075c914922b059e48bc32f8b630b8e48d451a8193055e0c0c0b78b970e1611c42418427023e2d441cd8da88e1736c408d8cf903d6364411082c91381171e5b18a03146a11b456c90df0c5e075c914922b059e09b414092350e160abc3dd8b970f4e4614326446d95b2437c317865b16ea075c914922b059e183c06f827b0b8e1d1c1578b971a76454c8c58b630816461432687a90f6e1d7c23684baa317437c32d8b750cbe17f4307843b223a11c45b6864d081a13bc3d4871b097534ee0eb922924560b3c2e38ad90e8e34ec181827b046636f269dc2af172e197c2fe865b0c1e064c0cc811902862df421d8d3b1ba11d1e32d8dc724860c022e3c1d7245248ac32d85c7172e0abc90c8dc68b8f075c56c827b01be437c317922924560b3c3a391850b8e2d8a8c2c47121be18143078481090611dc5be8b5116da0664235830307f60dac5ca8237171a08cc2e28e468e8f031432d8b750c9a1ea43db87470b8e446c5b145c781ae28d4165887883af48bc0eb85c7246e372432d80df241a35e40a3801b0286197c2fe860f230a3a8421d8b63084e3a5c8c58b7d032a434408f518b8bfa1814240864f172d461632d8b7521be19648c28b7d09d2142c7525185895e12b45cb85a116a1171e917823f046a46142e38e2d1cc207a4706518583ae2b649178235048608fc306860523c207648a8c571171934ee2408b6291a3196417b82ec88db139427784e916da11b424b8b7c83af075c387c2bd1439075e15d87c30e1e075c73f85c7a2a2371c11a91452282008400d91630395075e387923f057648bc92082f905ee08ec11f824323c2025c0eb88d114064514010801b0152072c10685c71a7637822e3d1e100ae025c922918523ba07bc6848cf902e6171a8c2d18b230a392c8c08d0d040a028c8ad5245a3c2015c32d8659023607c46ce918b230a392c73a82050dea1e9436280e30886111c2878e7891a3025c32f8db91b8636fc05381ef19f6234402085c7021e08341098169010e34ca920c70f1b92491473282fb0cb6051c0a1865f0042006c05992410395491632d82470606490e0c981429933144c22384e508d214a464c5241844205ba8f0d1e11c511c3e15d870f0f870af4526471b8f6e1d7a387c2bd247e490455e862f04de48bc387827d03e207b47068e0f05ee3822387c65b152e18bc32f870f0e361f0c33882c109ca13bc274885b151a2a840cb84950a51490691782bd0bfa183432e85970a8e2aaa91fc659247b0af455f523ba2e61bd23d5c7ad0f5548e6359809aa46f37245018da4a46b36845018dc6a4671edc3a35231892e14a2917c91d057a23b2916c3bf1d392e165cb8b850afa2e32914c2ef15da48a486f4a158cb2270450a82d313a548ae5768b3a964b36f46e486110c0a3624153827b15b22bb632c8aed05a20b645fb4aed8cb22c941698aeca4530b5456c5227832e0c0a912c2090dea1bcc3d287b50dd21bfc4f8919305aa153c911c2610bc61782910c62d09d619c290fce9d07da3a9a90ec20b243700848a252198166051a90bc38b00620182905c65b016605640a247b98f761ee489846b98d721ed434c4095812a482a90acdbf0b56373a04ac23f012a07c471650d9a1b233ea279c13309e6374a909c65b0cb2433a8f8c3ef07d647c2908c4ef1b65483e0fa8e00a41b02cc8a2520b918a0af44604095812a090c8f05207834e072a8f7c2bd106d358e6b191ef1a5a052c69951ef82a205346af4d639ac636e40a78d36812b090c04a4d818cb20abc15682ec812b025408a8d81012a23448a280230cb6280c33f809704761a142d583bf11af37d40b98dae91a3045408189f28cff270415e89a4812b02540f888d0812b360404b81d500ae08ec32d860d0c0a196404a86850b5619fc4f991450042006c0e58d8311ad27ce8eb8d8902e2363233fc0970476360404a86850b56075432d860d0c0a196450189f302fa05c46fd8cff0a1e117c0f7867e93e7075432d860d0c0a33ec6e781ef21f619fe2bc867e8d0b37740b881731b7e280c6cc40959b0202540488097047627cc8f789ef1a1207bc34251ef83aa015c32d860d0c0a19642d591ef03de235e33f88d70a9e15e42e090fb236947be32d8cf91a3e05e41df8cfb004645126c0c1f11b01476e07080af0156) (q (ReplayFast.packedGroup 6 0x4b6c76292e30756489486f52e380a6026c50686ab0a9e1ecc86a8697242e3ada96dc3e90ab22832108c5e10bc608444f350f583de098487a89f08de301b40be82370482090c37892af1cca4a5471846f1847a090411b84b702fa46c4036865b0de243ec1dd87cb079a0efc18392e125ce4b8c1fc83f725b60e141c58eaaa5c7014c32c85e10a9e468471c8e6d03de4b8a8d0c05307de468497252e7814a02746a252e580a61cac374836106fe38d473481a303de0772970c4b702fa01b4029926b1c961a047128e53013a00ac1f781ef25c11bc611e8241046e014c72b8e711c7a02940d181ef25c6176c94a8ebd21aa3abc018838b00c21a5c3d986f10422080a94ac0a507de156494a52e3834619642f0854f03ba283437484f10f4a2e7437a87130406094416f52e186fe4b3e967809aa5bf0dfc8ce52dd83de283296dc65916ae13a45a552d9846a39c296bcd5104564b56109928aa5a7001402f52d1841e02528d8d1b125a2090c75252d1857208f472d51b1a5a246c412192aea3634b4425b8131026601b4029865b07de090c94691b11d394b4615c92d1047a4ab2968c2b9096e04c4099806d00a6196c1f7823d1cae49ac8d8c3bb013a00ac1e091b0a59f1abc34d8060a59b110c07152cb9db2112c6db4c938c1e18141ac846f0cb619647288d991cb63974225866b19254b263e58d56a51b3a946a584b7251949ae72d8d41096e49aa958cdf12562450a963c00900bd4b166d28daf25874a5c95152a98d621e443b586ad0f6a1cd47288e550d02377472d8e5d075e19ac1e084f90a22144c72c839507fd49a633592688e8f196c32c8e511bba4aa472d8e5d0cd613e40c4874717b14b0635a809aa57f0ae42d582cd040d4af66d984b71b5d4aee76c84b70d294ae66db83ed1b5d4ade1bc92b588860dba959c68107da3972958c14d23bd1a5632d8694a55f196c74d8ea521f612dc74e52ad8d0212dc72d475fa27e196c32c92ad16f204ec057875ea55b495415c8d991cb619ac22584fca5570f041dd52a99bba052c6b652a780a6038a952c67f242b48546ea52a38b560ed2456c65b0cb219ac25b88aca543372c018837f00bd4a7e221929d815e038a94dc14d10d14a662d58209040e004c1668134a52f0ae400a801702760eb4104529583f60e148cec05323394a4e87d8ecea52316ac9165143a2863b241f48ed0a51f1aac04d528d8f963a72945c2f3057226d2944c09b13ce1aac3d986fd24ca39441078e0ea50f44fc6df81a3141945ee32d83eb07de45ea942c1f314194a0e32d83eb07de3a7487d8e9aa5031f2c6ac517da2fa3b3a93fc57106e949f632d86591ca2395c33584b7197d498e2ae9262a4f716ac5ba4a0d941a077215bc5ab056e2dd293cc2d51245497e32d83ed07e2497a92ed25d01351e6e3db879b0bf123d616988f4a4c3196c32c926105a20b545bc4ae78cb619645738bd905b22cca93bc05303d600bc02e527585720b72939c69b0e0149c60f9912aa4df028c0f7912aa4db397410c8e20a4d71f2c72b52698b563b3a6b4c02b005a34f49058d68a4cf014c018838b00bd47c632d91f0a4cb0bcc130526386fe0d82895c05322f21db437681db0026001c895517980a61a7c364917891a70fcc469516fa2de077a930c65b0cb22c3c1698ad0a4bf37d487d8df0a4bb1ac492dc7910e294966732827b1b3948be057817900de0ae413d8135245e495e8b986d08df31db437c5255a4aa375210cc1a90431495615c8e5c8e431e943905253835208aa928c2311c491cc638c8730a49f1db436a51afa35e026a926c047043a492e0d481caa4931ab404d52479c960ae473242198432082a922ca1303152e1e15e8b86a40f012c903524380a6027403d805f247f1a6c353522f815e03828edc2b90405462e20684e70975459e2738ccc9c0b102c21447c380de080a33fc1d7164a19fc702805b23160aa43e14e0d85762eb23e1c7c305860aec51a4e0995760af45ca446d88da026a3e1c7c31675381650186110c0a19748a09167054e285611c8233045519fe33f8b2503ae48bc02d91db1c1a462c154923f243a381450186110c0a0a9c7078a15046608447045241a28a02cc0b74e0d964a280c33f91db243a48bc0eb865b0c2218140a191411c1a064c91f82a71c1e285459182331c1148fe11a82891c1207bc70051db964a476c90d81caa3b7196c00d81468cff2c940eb805b0cfe476c8c582a9241b483451a467fa45e19fc0dd923d857e28d233fcb25036e450433f92358cba484611782310459483615d8a4ca3b7075c592805b23160aa48ebc2bd05862cea8c5ca03241a04728c2c053014605cc0c580e116c745cc36d4b25964a357c5b1918519f52d8e9178b6303f6370a8c2c10f1b8d2d8e5928d5f03ae18443028b63021e03dc11a82a0a2ab32646d8c39708d5326632d86590a1d2f0e32f86050c1e32625b1ccfb16c62c946af81131b8d2d8e6e8838d00a62c946af81d704f248bc0fc81f31b8e36ec6de804b034e0a340e58d8902160834110821923ae36e46998dbf227e028c015805f0d2e1ecc36086f101c2004c1024b2583ae48bc6e382a9178603fc08a8cfb16c62c940fd82331b852d8e144823516c52f0e5e18dc30cbe03140b48dc703ae0aa46d88d631a7636ec8aa823303ae371c154922f1b7a2c940f5810319f5) (ReplayFast.packedGroup 6 0x17297bc06d00a6026c35787a50e56196c32c830d25be143c285844306be0e0c720c51d1c814b7e186805301361abc3d2872b0cb6196496f52f580da05ec029809b0d5e1e94395865b0cb2395c71292f71caa460c97a8d98a5ef014c32d8659061a4b7e2ae92c9a5920d9a8c2c4f322d20b3c32d86110c0a196472e8ed10472391c96f91430756460c1538db7219e48a4057827b1bfa2b640989184a5bf397411c8e4702f601b4029865b0cb2026c35787a50e564b7c76491831b6e4bd628780af04f64bb622191eaa5bf196c32c830d25be0e0c76b92e18a3a142a96fc0530cb619641af92c98886143a936c6ab0f661a5c72e82391c8e49dc9365169848205ec11b9169232a460c11e8e251c963664963c1ef257f09ec8955195a32a437e1f490dea2d305ec036805301361abc3d2872b22d24654946c65b0cb2143c221817b00da460c11e8e250de236628cac23d1ca945a632d86590a1e110c285805321be0c341af8383047a454628e8e58a1bf08f472b46f1815e1ace13d91ea89e7196c37886b309e643ec762928d257e3adc75290df22d205c48ca50df9db2437c1f8806d00a6068c11a855d22a2283275bd2bf00da05ec75b52bf813a4b2275bced90cb643ec76283f100a6026c35587b30d463adc73c87cb24c6355a955c5c917293ade32d90fb1d6e3b6476283f100a6026c35587b30d2e1abc3d2872b04663b6476283f100a6390c2ae92c706c14a3637886b31db2196c27990fb1d8a0fc40368e5b0472390c2ae92ab04763a940bd928ca5571acc72d80a5046239e2946c2391c863adc32d90fb1d8a08c48ce915183de39e275bc65b21f63b141bf90cb1d6d13ce37886b31db23b3c27980a51cf208d475282311cb616ac15c82331db2390c2ab860d0c0a45428d0ce431db218343028ec50af22e062ae8b8c89e71bc43598ed91d9e0fb45c08ea50476396c2d584f321bf08fc72144f38de21acc76c823b1cb601b40948659046a39e40f78989025a13cc48e4b818de21acc76c83ed00da014c0bd809b0d5a1ed436786f3170208e472d85ab05724afc104801302692e0637886b31db20fb4036817b00a6026c35687b50de6390c5c08e5b0b560ae40d1820897031acc72186f11db20fb4036817b00a608c473c81ef0bca026c35587b30dfa0bc413046b38de2437c5c091a10d664aac04e823f25194aae5c086f121be468435988d302fa01b4029865b01361aac3d986a3255608fc732926325194aae11991a08d6705f403682b904664bb432d83bf06220c1c012823303fa43ec46980530cb2197404d92ab0d5e1ac4359866b0f4a1e443b6872b0e2a1e4c17182df0f9608ac4e392e10baa4b7c1288e6ca5c309e42a781e6a5bf014c2ea836104a20dfc73452ab91a6014c04d86ab0f661a8c73d865b2502498e10992ab25c947360178060a3432e0486f86f1239a468404e928d046a4bb28d0c6f121be2e048e68ea70cb60efc188830721f6234c0be806d00a6026c35787a50e56498c11a92e12342157497852638de23a9c02992af1c62498c74b51cd8cb60efc18883070c0a43ec306857911a605f403680530cb20ae496f809b013a477c940866b172615748e652df8c0a18342bc817d0cb21ac43c8871525be19ac1718b9312460764979c5551c714b7e35887910e2a1abc3d2872b0c0a18342bc88d300a6391c7648ebb25be0dfc277835ea5e3478471652e19d4e3a6c71c92e31cd94b7e32c8b9305c607644914b8197024b7c11c823f1ca14b7e3788b811d4e437c469817d00da196c970823b04620efc9578e311cca0c442ae80a503de4b7c74b52ef8b8217148d4813111693a9e04b8ea6a5c32e0472890df0cb608d41df831125c12e0686f86f111a605f403680530cb619741dd83bf0782009400f830706222e0411c8233255a394c725803106fe0294935809b00e61aac11587b30d461c7403f832f164646c629d81ce9703437c8d8823117024bb63e592e697031bc4302865b21be43ec3068579077e0c441dd88d302fa01b409480530cbe1964307809b0d561ecc34b92eb0cd61f2c15a8b99172616fc5ce83f91702139c5b8846f08ca040407d816b1ac621fa975c0531c8e3b2473d8ebb03de00c41bf8060a3631bc48d88e5ca5cb00ac03f51b18cd61bc4302865b21be43ec30685790cb24ab4712855d056a2e4a86fc4b70de2234c0be806d1da246c472b90df1d3a08fc11a92d925c9437e25b91b11cae1bc476888d302fa01b402982b90cd6437c1198e71014a026c35887910e2a0bc416f50df8de212dc768866b2362395c15c88d302fa01b40298e3d244a026c0518df525d609ec86f52eb859e1844302865915ba4ba615380ff053d489625b8e3d034619ac15c817d00da1ab435887b50f221bcc38a9224a3631bc425b8ed111a605f40368053047608e41188e9d1c7a39c433580a501361ac43c8871525d20b8c16f827b05e646c2974c4b704760ad474e52d9814a4b6296dced10c1a181432c92daa5cb38f473892e383de04b296dc57923a62e4a912c203058a0b7a8d8cdf521bf4af407f8e888de301b4029865b23621bc486f90fb047a0efc7628e5b06223adc018837f0f96355c04e8237048239e47218213034607bc10180610d361bd286fc6f1236201b402986591d9e08dc1208243047a39e47218ea51cb602940d181ef02f6)))) (q (q (ReplayFast.packedGroup 6 0x433c6f45281846604bc279806d00a608dc75383f11c821cac3d286af013605c490982351bd139061f883590cb6196428784430a16014c7208307061a47fc8e9929906c947fe32d83be9c830fc432d86590a1e110c285805306be0d9c1c1855d1c8144ae2f18659173217144e3d1a9171d04be279865b0c22181432c82cf025e028c052809d0f0a157c15c89c70466477c8678df51be2376c8c18237054e36346fe8b5b84f616ac56c49c789e604bc051809d16b602943c2855f057208cc3e589c696b7196c32c90cf1a6d271e1ac865b0c1a181432c82370af2433c6fa8dfd1bb616ac5c047858cb619648678de08abf196c32c90cf046237721d2c2311cb90bc636786f30f0904be279865b0cb2197417881fd05720e941d190fb025e157c5ad82331cda477c12092f900e6084c34a85cd0456271a5adc65b09e643ec32c850b03fa04a432f865d16b608dc73691df00e6084c867822b1be205ac0a6883696b7196c1dd90fb074604a432f860d0c0a196434a857923be01cc86783f9256205ac43d92ef10fd157e09784f3074a0bc415c83f10abe094632d83bf0622196428583bb057207f4167865d046e1f2c867851d07f20fd4115830316b63acc5a989b704a22caa759c38306fe3aca5adc65f025205ac7348d451bc20dfc94d455f8cb613cc1df83110cb2142c1dd81290cbe3aec1e9928106fe433c1fa8dfd02d64a6a097c65b09e619641d2850b0a1e110c1df8311060e0eec1e090fb05e205ec036805301361aac35787b30f4a1a8c39586c50abe3aac018812f253e08cc73691df042601fa097c3a50cb613cc1df831121f6196428583070a1e110c178806d02f6014c04d86ab0f661abc3d2872b0abe3aac01886ad0f6a1a0c35181a3003204bc8ff455f80a60d7c1c1837f0a3a3aca1d2c2f1057205ec279806d00a6196c32c855f0a1e142c2218511239a0e9475e91831b5e02bc07186c10d8e1ecc3c886d70dee2d6c8678df503220bcc1198e7096b736bc16786110c0a196471e82a7034609ec1048add225617340f78ed1046e39c21d2c4f305e2157c8e6865b0cb2142c28882b902f601b41f683a507562d6c97d824125ee1b0436390cf07f21ecc3c88dfd172a1b5c37b82330322081c1288e7aa5f7196c32c850b059e184430292fb046e450c8e88e47230609ec1538ad8a5f70b3c308860525f2460c15392291676066418152f9859e196c32c8e6d219e37c418192f585e62cea8e6c65b0cb2142c288817b00a60d641f491432532433c6fa8237048239c471e81ef05e6019450981908abf0bc40bd84f300da014c32d865901361ab435787b50f4a1b3c37986c50abe4bd43c28ebd230647346d752f58abe01b40bd805301361abc3d286c509e6196c32c850f08864bdc120929f25ea1bc475e91831b5d4bde32d86590a1e110c029929d23a14bd632d84f30cb2142c287844305e201b40bd805301361abc3d286c50d5a1ed437982b90bfa181494f81a304120ea437891d1250a178428e83f907f6193c5ac8b430b122d72942c0530a9e4a128e8cec9230636da378c17b00da1bc22afc2f100da05ec029809b0d5e1e9439586ad0f6a1bcc36782b909e6196c32c855f0f0a143c2858443253247441af52998706147476651d18de61b3c0368015002e04d48c2c2cd04051e1615c817b00da4a622afc55f0f0a0904768478585e201b40bd805301361abc3d2872b0d5a1ed437986cf09e6196c32c92970482143c8c2850a8abf4744178806d02f6014c04d86af0f4a1ba435687b50de60ae427984e50cb24bd471e8e71034607bc10491930a5e16b42af87850f6e1ef43368922a5eb0bc4036817b00a6026c35787a50e561ab43da86f30d9e13cc32d8659252e143c221838506bd47468e882371da14746178806d02f6014c04d86af0f4a1cac35687b50de61b3c279865b0cb24a5c287850b046e4616221835f0a3a38d61c18ed685e305ec279806d0cb60bc487d83bb077e0f0401283111c6a454411c823d041608c410691851c7239b475581ef0062477c8e892f8a30b196c87d83f11d764a049758031247e01fa8a8c65b077e0c4432c850b07760e8c16781290cbe1a0472983f106fe39743e590cf07ea35040b582371bba0c0c0a68e4b05e6220271ac65b0cb2143c22183bf06220c1c87d805322a208e411e823101361aac35787b30f4a1a5c39592eb1c6a4bec71c4e3580a60d7c1b3837f0aba38d28a8c65b077e0c1c1d180530d021a3c8a842f182f613cc32d865922d2461417883f122860fb4959918304724ae486791f304f637d493782311ce10bc60bd84f300da014c32d865901361abc3d2872b0d8a0bc411c8e5725ea39548c191cd1b314bd611c830d22a3014c32d86590a1e142c221835f07064542178d18509e64bd411892f709e605ec036805301361abc3d286c505e24a7e029865b0cb238e48c18d95239b4a7c28742f180a6026c35787a50d8a1aac3d986fd059e196c32c850f08864bec8c192fd03de4734105820d05e2096a8e6c6af0f4a1ba435587b30d2e014c012819d035207740ed854f04f60dc46c8837923994bf6029925901ce367297dc6ab0f661bf434b8e6d03de4be4106820b035249dc70a52f98cb6196412d82f3219e37c297bc06d02f6014c04d86af0f4a1ba435587b30d2e0d6497b8e3d23a639c40f781dd000e) (q (ReplayFast.packedGroup 6 0x2c32500ca01056e04b4036805301361ab43da86cf0de6462471882b9027604e4009814904060834109820f1c0334f48e38e00a3131abc3d286e900a607bc8c2c5592325280615b823d1ca205ec1c2927a856f01e4096865b230a49fc73d8a0122fe08ec15b8e4a940308fc7148e7b0cb61834302865d06b215742bc8cb916e646240fe85ab03fe39c450087cb045549fe1219184a31b1a5c032518580f204b403680531cca05ec8c28e7b01361ab435787b50f4a1b3c37987350d8a4634736917f24fe08e49618e4aa4ff399473d817b025a197471492931cf2491e33585ed0cb61964661860d0c0a33142df8571197d463603c8e6502f601b4029918501361abc3d2872b0d5a1ed439a812d0cb6196492382391c96463492a83831d564b8473a52479cf6390493f5185848201e4732817b025a01b40298e2901361ab43da86cf0de608f4725924723094bbe15c827b15a145fe32d917ea56307bc978529d8b5607cc4b652978886115c3788db6811f01b4029809b0d5a1ed439a86cf025a00a40048005000e00ac1d78137252e35641e08149041a023a94bc06d00a6026c35787a50dd204b40f789e903b609e493052938cb61964287845f08864bf28dbd1b7197149fe1ac86050c1a15e432d86591cca38a473d8e790cd6157465f518d80da014c03c809b0d5a1ed436786ab0f661a5c0fe812d248e463293dc06d00a6026c35787a50dd21ab43da86cf0d561ecc37e8697025a19647128e5103de20ec030854f000a001c2f0813b03b6178c1688260a4d339e42258d9c99831cc41af4cbb8cb619646628cc10b9232ea92ace6522de39ea03cc23300f145be32d8659057219ac5bc4ec18886014c72a845f253a366275bc65b1d8a396c76c90fb057249ec7674eab825a01b476c8e5b1d6e38d47674b6396c6064271ac30d2545385622580e2961b05ec0be8ea480f308d403c49f3a2de026a03cc079025a196c11b8ea709f23a6c87d8e9d04620adc72844f99d4e38c432d860d0c0a19641ac855d0af232e45b98cbf0b8208c465d8e5104ca07fc5004079825a196c30886050cb205ec03c84f90a1608dc28889f31a9e43ec8c182a72572498470a91f304f62c3c2e68b0c9c2b196c32c92f7219e1b046fe87b31d09353e32d86590a1604b4094865f22860eec3e590cb219e14741fa816b1d564ac47608389112527ce32d86590a1604b4094835907e2450c1dd90cb0a3a0fd41188eb324aa2d2227cc65b046e234c76c83f107da4a4c4f9407982f601b40298079046e026c35787a50e561b142798e41253e01e40bd806d00a604b411b809b0d5e1e9439586c509e6390435587b30dae1a5c32d86590a16144428784430c22181437890cf09f2460c1538d8d24c2064227ccdf1031a49dc0a4814d1c2a34ec6a744f38cb6196428784430a16014c97b851d1c6a13ca03cc12d0cb6196411b80791c86391c3358b790572494203cc17b00da014c11b809b0d621e443b5812d0cb61964977835921f601e427c82b916ea49a45bc44f9a5f605ec11b812d0c1a181433584fd09f2110c118929706f249fa94bc12d0cb6181432c8c27072a3964887847b198d49b60a688ac80f305ec036805301361ab43da87350de61b3c096926d0d2a0ae40d19297075e04e410183c100f20524106808d1ab14bbe096865b0c1a181432c857913e64bbc2ae8b73197e0ae497fc66b25f708c472d52ef8d5a1ed437986cf02f604b403692eea5f319ac2aa8cbea5df49b415c91858346461409c52d38e5247863da8734a31b4b4c09d49f38cb619647628ec90cd62de415c82311ca920ee029809b0d561ecc34b8061000e283227ec66b09f9173e2ac8e4689e70d641af8365060e0c348ff91d31da104be1188e50825b13cc097812d0146029494d82350f0904b6096823f025a20ec097865b1d3643ec120921f25dd04b641d865b09e6196428585110a1e110c09492f90b7a4bec97f90cf0a3a173c87d918313e646348f0812d24be460495c80af24de4a9c13c86c105da1ecc1778e858dae0642096c06d00a6026c35586af0f661e9434b86c504763a140f7812d00ba366400280e29d0b367405792a68b9f18143078e391be239b423581710b9e3a1297fc23525f74be42de883b025e196c74d92ef21f6487a97cc12f1d4e4be41218ea6a5f313cc097865b0cb2143c285883b0a22110c0368e311d364a6c87d9183047a05c474e8da51ca24bbc1d580af03464a9c36086c70f661e4436b86f7031a04c410452ef907613cc32d86590a1e110c097806d00a63a6c8c18da5015e05e48b8c09b22e2038a41dc4f30cb6196428784430a1604bc036805310760904753823f07e24be494d838302e24a0604d86ab0d5e1ecc3d286970e56017c004835e90774a041ac812f09e601b4029865b0c1a181432c883b1d4e15e41f88e410e561e94357809b02e204cc3c290cf1bb615740f7891aa537196c32c929a9077196c27986590a1604bc97d928125de0fa4279865b0cb2142c09781290cbe1974121823d1cca3a7472887cb219e0eec6a5822b02d637a41fa814d042620ea977c4f30cb61964285812f25de4bee1c1824325f3147475052efa50213cc32d86590a1e110c036805325de026c35586af0f661e9434b872b06be0c1c004830d23fe018473881ef1c794bbe09784f30cb619640b882432537) (ReplayFast.packedGroup 6 0x245409c865b025a2dd432c8b790b92391c03c80a31bfa184430281d91d262b4427ec0ff054d0e960968079014a04e4051865b0cb20e943c28e651cf6392c73c82390cd613f471443a5825e08cc03c92510146157c09c83a5025a196c32c92fb0cd613f60f9896e84a3196c30686050cb20d642ae857925fe32fa09cc079014a04b432d82370272399415c82411c52023e0f9891480f304b403c808f04a2232c04b823f07660fc48f9823b256607bc27e48cb84860942279c05321e90ade73883eb1cf109460478079025a196c32c82b704a2234c1d984f305722dd45bc85cd1db2433c1818dfd11270bcc59944f3811e0944469865b243e3a9c75290fb07e2353a128c24111960adc047809900a6196c32c825111264a0c7188ea51d3607bc287845f0886369405792a70d821b1c3d987910d2e1bac02e91930062153c279489384a2232c15b8079025a196c30886050cb20ae444990cf060625b459982a705e6460c6f848939126196c09682b70572232c72181ef1229224e04788cb23e207bc15b82b9025a196c48a425191960adc047812d0252197c32d865907d20fbc1288ea51d3a142c94d90cf0f96432c1dd851d07ea05ac6a58eb3029a224a128c08f07de0fa403c812d057227bc12891cc93df07f432d865d1d9e1f2c1158d57042626e2465c24100f2399415b808f025a196c30886050cb2232c736917f07d639e4867918306060a9c4b6d26115cd232e047807907d20fbc73882511cf10ade0478079025a196c30886050cb20adc46983b30d2a0fc41f692b304721cd48678d4f0606497c87d9183054e3a743afc2f315cd1cd632d917c8d2b196c32c8ea71cba3b6411c90cf1c8e0c0c6fe81ef05e624aa1d9d1811cf50ade047823d1ca20adc34083a307d645a472d42b787de437c8a88e5a827308f4725408f80f204b415b808f0272025c11f83b3256213f6029805b0cb618343028659122a25bc4b685c903fe16ac2e0896b236a43ec2bc43b3811e04e411f8097056e04b4036812900a6196c30686050cb208ec71281ef12de25b42e485c112d615e41ac8681238a27bc04d91c113cd04e6121808f856e04b403680530cb64624047823901361ab43da86cf0de61cd434a84fd119604e47538e9b21f63a742d592a30766005400b83c1026e08140a4820d042602346a54139a31201b432d82b916ea04ec09c8013015a02bc0a48203041a084c10791df0ebe4b148b785ab1d6e460c75e48cb89fa1a548c4806d00a60adc04d86ad0f6a1cd435587b30d4604b432d88cb1d4e38d474e87cb24c6352a465c4fd0d2a46240368053056e023c11c809b0d5e1e9439586ad0f6a1cd437986cf025a196c32c82b916ea2de409d8139002a004c056814904060834109820f0ebe45bc2e492c91d551d7e6c38d591c42012c04344fd8d2a46240368053056e01e4047823901361ac43c8876b0d5e1e94362812d0cb6196432e8e5d1ca239343af84fd0a1e3adc33585ed0bca331227ece5d025a110c76084fd1d6d1d7e04782391ca21a548c4806d00a601e404d86b10f221dac35687b50d9e04b4094865b0cb2232c9308ae70606433c07f875e919708e4036865b0cb209e41468c931b32143c05792ec8d2b090404744f3a1aa3a5a047c4f3231201b402988cb01361ac43c8876b0d5a1ed439a86ab0f661a5c15b812d0cb6023c74d8e3121f607bc74e869521aa3a5c018830b00c20ebc1bc838907820dd475083ff0886114c28884f71d491a5630686050ae1023e279918900da014c465809b0d5e1e943628079025a19740478e47253e491c721408f89e6462403680531196026c35587b30dfa0adc096865b0cb207bc7208e010a9e023c4b7865b0b9217145ba82d304c1023e15b81ef00da014c04d86ab0f661a5c34a8ec9011e43540308ebb06f20e241ba92971dad390646580790489380604d86ab0f661bf44f98a0d04f20674930820b041a096a279d18900da014c465809b0d5e1e9437486ad0f6a1bcc36786ab0f661a5c15b835909e6380415c8e311d4e07bc2ae91929c031814306857900f204b4036865b0cb22dd45bc813b02722dcc00980ad029217241018d8725d60834109804d1977021c6ac44f38c0a232c30683590af2462415b812d00da014c32d865909e638c47288ea703de157465c8a0d197e06742e08a01841608344f344f3825a232c302860d06b215e48c4806d00a6026c35787a50e56196c32c84f31c8e390497c8e4289e704b446586050c1a0d642bc918900da014c04d86af0f4a1ba435587b30dfa0adc0f78a0109e6178c4f38261041a49841058279033a076a279c6050c1a0d642bc812d0cb61964279855d236e32ea279c06d00a6026c35787a50d8a1cac15b84f3252a3b62500c3590cb6196472e91fb0aba2dcc16c8cbe9197462415b806d00a62804465809b0d561ecc34b8e011d3638c40f781a3250a435490b8e969c0301b4029809b0d5a1ed437986cf056e04b432d865905722de409d813900260524101820d0426083c700805301361abc3d286e90d561ecc37e865903de27c494282d52445232e465823d1ca1232e8c48a01056e04b403680530c22181404d86ab0f661bf411e86811c4a49ec0f783791196178c130926524c24ba46ee48cb80da014c04d86ad0f6a1cd409686590bc24a142008017119546260bd81712536))) (q (ReplayFast.packedGroup 6 0x866108812f00f219fc10c82391a9e280c6e88c931a9e196c0a380b306b2450c02986590e4e279c72b8d7d00de00b404d86ab0f661a5c02f92990a15279e32d81470152280c03c867f00a61964038881d01361abc3d286c5259a143a410c2f303151c9e6a7865b028e02a45018359228601e433f80530e4e01c404d86af0f4a1b1440e88210b564b2c071482180a6385472d481d95ce36da393c0531cae36bc767806f089645c215bce711c9616ac73d421986b2084409782191406380409782110432196c3028a0306b2196430789b3042204bc10c8a031ba2196c0a380a906b2450c029881d01361abc3d286c51ae2084409782191406207432d81470152184430282a71ba20d648a182b70e4e48741068820903b183c302835908de18342bc80711da236bc76791d308962072410c1ef06b21814306857900a639044f489e70aba46a416889f28e4f39c492c8d9d24d201c48f542b78432280c6e883592286014c6ae83a5104239c403781a323a64b7210cc3590c0a18342bc914300f2196c32c8dd51b9e36f4393855d00e201e46e181ef014a196496f8dd30cd6261a108c241043204bc03c865b0cb2084450182b702fe05d404790cf1b190ade09782190422280c6e8865b028e08f405480530cb20adc28784431b5a38946ca8e3d00de038c36387910d623aec04d4dad8cb6196415b850b025e08641088a031ba2051c0118db30bc244ec0f78ec11b5944ee7368ec187f60dc26d9c65b0cb20adc2878443025e08641088a031ba2051c11e80a900a6153c6d981ef1d82464c03781a30dda4a143b686c91d7636bc87ac27b01d13aee3088605054e04bc03c867f0cb619641d5896d219e0c0a6d9c12f24b249c46ce42b7825e08641088dd1047a014c15b8e291c4a35a4721806f23e2026c35581fb22750ade09782190422280c6e8865b028e08f40548023056e07bc7608dad1d7636cc95f8dae9b5b4afc6d64ebb8c0a183c1b88377072a11a26d9c1a300de014c2a7928523260fac3768db30eda09ec8bc42b7825e39c473692591b3a0adc03891eb1d76110c1bb50dfa58e36b2760d2bf1b313aee72582b703464a12108c0790cb619646e18dcf1b9a36f405281ef0422143c22f8d891d6f05fc95f421180f208f46df81a300e2370c0f780a500a619640478dd322f64a14108421984820d6410c8a031c0204bc6e8823d1aba39c4755ce3d258e36ba700c0790cb6181432c860f02fe05d40478d8d0a1e142c28f846a9ba3028c052918725cd357618683e900e2196c0a380a91406014c04d86ab0d5a1abc3d987b50f4a1a5c34186c50dd232fc6ae8d719b2a47940714d5d8cb6051c05980a91406014c0d18019005a35c46ae81ef04f627c265fc65b028e02cc7258d6d23aa38924d9c50f197e142a10cc0791b9e090410c472782ea023c8678db884330c341f4812f00f2370c052865b0cb236f40f782190a161c9c28e8dd08e4f196c32c850f0886014c1c1835f0e4e1ecc8c6421980f236f4038808f252a374a097c0790cfe196c11b82191b923a9c0a38023252204bc10cc23300f2196c10c89b321f634ce1df8dcd0046051a4d9c219046e01e433f80530cb6184430286591c02280c0a382a7015208c44d9850f08862c9c69985ab1c7a36bc0d1827b01ca1b1c3c886eb0aae0782699ca031cae36640bf88ca964f014c6db8e5d1c8e05fc13d8cb90d8e1e4437581f313e126ce118865b028e02a450180790cfe014c32c808f1042232c34087351c7a36bc0d1866b04f62b7407081ff0d8e26cc3c882650dd62c9c2df81e09197196c0a380a9140601e433f805300e20fb42d58e251b3209ec07086c70f221ac404d80a3013a37748a08d40904301e4047865b028e02a450180531cba3b6465c806f11a61b1c3c886b11196026a10cc23700f2014c32d86591042143c221821907460efc0118307228a37546de91cb07e20d9c397876d0dda08c403c80531b7e07cc8c942198cb61964410850f0886142c1ac82370c0a183c10c8a03197f125c235421986b2450c03c80531baa36f46e78d4f0aba0c3410c83671b761cbc0cf81eb0eda1bb40ee48218c0a08dc30683590af201e4029865b0cb2023c65f83a3077e008c1838311228a372c6ea8dd323960dfc1f8866b06c2208439587a50d5e026c04e87cb1a6532fe30282370c1a0d642bc80790cfe184432c860f2286380450182a708de08c41d2806f1c8216ac8e98ecf1b5e19ac65f4e418cb6051c0548a0300f2023c6db92cb1c8e09ec8f588cb814602744654e018462353e03c92a4998b01bc8f54cbf889632a21d2c6050c1a0d642bc8e5b0f0a0e9265cc0531b6e27bc7234c9382fe36dc6d78ae78b5636624f7c27b01c1232e6fe91411ab11e1672e855d1c490e9632c8e5d1c4a3664335827b164104e61af812da2be1a5a047c17f030636cc5018dd280f3196c0968079014a023c09c92e70f964b641218097047e38a411d929d1c9504e611a808f80f20294051812d02720e94047878524aa39e2047c233074a04b403c809d0272196c0478d4b1d4e38c43e5929d1d39157e7188ea70cb6183430285791d36157465c408f874a07f409680790272028c32d865905722dd42af835921f6023c8b785ab1d6e433c6fa408f8cb604b41d282b90272023c723455f8cb604b41d282b902721834302857916e6) (q (ReplayFast.packedGroup 6 0x15e427c85cb0c2204e415382b904a238f46d78ed123a609ec56b425189f208dc2e5813904a2196c30286590c1e26ca33fc0791a0e33e45ad8d2889f308dc2e586110c0a04e415380790cb619646848e511cae38946cc8e5d04f60fb427c83590cfe143c22186f1219e0e5c6ee809f0d0e350233fc65b0cb2396c95685cf8cd62c3a27cc60d0c0a39542bc8785056a2b5a108c6110c0a0a9c03c865b1a0e33e468a90d925dd04e609c82370b96084407e8139046e172c27c918306b2084432d85cf1d3a37a49578ea70b560e5c8d38687115205346a545cfa3060d642e5913f0b9e19fc71e8df50e6a015c469916f244a0e5c04d8687013e354233fc2b92306196c1f685ab101a2dd425b82f11bf61ed4356809b013e48046ab45cf8572460c1ac865b1bfa4aec1cb91a70d0e21c40a68d5889f3084407e86050c1a15e4108865f0b9e3a747188e9b1d4e13e42ae85ab171a04c48d288b48b9f181430685790cb6196415c85cf1c7a3af476892db0aba19ac4e38ecf04ce143c59c82d501de2b5a2e7c2b90c0a18342bc865b0cb20944285850f08aa173c2d58b8d0aae4bca2e7c6050c1a15e432d8e471d923b5c1c0855916e62e345a783a907ea2d62128c2b90cb209442d58b990cd64682128c6050c1a15e47648ed9096e09422e5d2151649170e2d5912b1729094632d82b922de173c5b9421180f2196c30686051a0e345468f8d29057216ac5ba90d9230615e45c08d1c83fb040c747413980f2342407e8e57046e39741f68e2500ae01e46848dbf227e197c32d860d0c0a19646ee81390136027c6a0803d0d0e15c42ab927d1cb6142c1fa91a5011104e672e83ed1c4a015c32d86590d5e1e9439581392306143c72a8443061a1e141b341398d621e443b586ad0f6a1b3c72e83ed1c4a394472d84b70e8e04dc1288015255104be74484b71d1d01e6097823f0cb607f434a812f00f204e411d8dbe827304e403c8dc31b7a07bc32d81fd21f60e8c097867f0c1a181437280970af2472c34588cf0f96458a0fec12f0476196c0fe8147003600845018139025e01e433f86e5012e0adc108914122c602540e58b2284331e4435e4211842201e433f86850b56235a108c12f043208fc10842198b8604ba108c2190cb61a5410c81390cb643ec097807900a636f46e68dc303de084404b83f10aba08ec9434219825e08fc09782190b87170c11a8dd08b870294097807916f90866097823b043204e409780790cfe014c02d86590dca025c15b83f107da47cc2e585c30b9a1a040f7892303fe46d2372c243025d0866097823b043201bc0388e56843301e433f8139025e07f411d8243056e025c029809b0d561ecc34b8cbf0b564b8c71e41fd825e08ec1218d4e827308d4097c0790cb604e46e48147004648b403c81390cfe04bc71882391ca216ac1208ea6825f01e409c9237025e06040b9929b1d4904be09781391cca01e491b8dc90cb6051c0598d791ba2475434b87b30d821aac03880a900a6196404d80e307d6110c2878ea4827304bc03c865b0cb207f487d81390472090410c8175011e142c7008a030a4236e210cc65b21f601e4699865b04321a5403c80530cb619646e18d89227e375405283f101361abc3d2872b23fe0c1c1888dcb06fe0d7c221844b0a1e374a10cc07900a6280c6e1913f1baa02941f8809b0d561ecc34b91ff06224a8209cc65b03fa43ec097807900a6196410c80910132023c28791ff1c02110c1838311140611546e58dc31b9a36f4759803103de04e40304219825e196c0fe90fb074601e410c917f1b9a38e40528a0321bd086609781fd0cb6086434ac14700460efa10cc211074601e40298dd51b8636f48e583f1014a07bc8ff83111b960dfc41d868d001e0772108c65b21f601e4029823d23fe008c18891451b96370c6e68dbd1b7e00c41bf80a503de018434b87b30dca46120fec0790cfe08440fe82391a9e280c649821103fa08e46a7865b028e02cc0548023025e3744501821900a6016c32c86951d7a36bc6be8e57005a01bc393809b11a6232c767472780a61aac35787b30f4a1a5c36287268d2b08440fe82391a9e196c0a380b30152008c0978dd1140601e433f82b70432014c02d865900e21a5404d914307d60fb476c88cb8a1e433c229811e8d2b01e433f8239103a014c35586af0f661e9434b86c50d2a16ac72a8d6d005a1c9e02f92b701c51a5635587b30d2e014c6c3802d03f601720fec219042204bc03c865b0cb21c9c501915303fa05fc0ba808f23da36320fec12f042208643938dd1140607f4755917e83fb084409782190e4e280c3088605054e01e433f88cb03fa279c1d983eb07da0eac34a49e7a43a0834038865b028e02a48a981491ba2280c029809b0d561abc3d987a50d461a5c3628cb913ce27bc6b4807b1a7a017410e920e93df01c4029809b0d5e1e9437486ab0f661bf4351820d00f219fc0f7825d13d216fc9308a0d03be0ea4003819f04f601fc6c8821d1a61279e0298d9d13de38a2465c65b028e02a450188cb164d1c9e03c8dd51a9e370c6e78dcd1b7a01c41f6872702fe023c8c18d888e4f07bc05280790cfe014c04d86ab0d5e1ecc3d286970dd21c9c6c4827b13e6076c2df819d14011c9e0f780a500f21c9c05891d51abd1c9e03c805324ee01746dd8029006206a4013830f1b95) (ReplayFast.packedGroup 6 0x1d4181818700f2196c32c83b3045a0ad43408cff007a3794285850f040601e467f84970c0a183c081846a8d0305ec036865b0cb20bcc05386811c8e47cc285846d0dba1e44358809b00aa465c8c18d948d03029c179817b00da196c32c80570d020fb40fec1fd01351af6236850a8d03015c05382f302f601b432d86590a16143c221846d0db61b743d287910d8a1ac404d83e923a202bc87a446d8a22064215ac4e502f601b432f865b0cb205ac285850f0a22110c15a8ddb1bfa497c69b80570142026c37886af1b1a1e948c1872b231e37c215ac17b00da0bcc053846d1a7a05343e482b488db05ec0368057056a05346ac83ed0de2026c69886af23921e94186855d0e560d9a15ac65b08d908b603a8303030e08b437986bd056a1a0472146bd8606184430286f71bf50ad601e83030d7a0c0c34082f30406183430285791d8a157415a8b388d7b18443028ed9096e1af2379c0790cb619646948cff21b2349c17986e58cd62f62116c3030cbe05ac11686e50cbe05ac1168dfd1bf612dc456855f021e358a372c2f30d02355c367c14d056a219a116c0791a5233fc1168d2687670c0c03c865b0cb234347148de1076639ec3408e790d9e00f4285850f092e080c302860f08d601e468681031cc11b3e02b817b00da196c32c8d45013e026c35787a50e56143c22186f11b3a460c8c846818c22181437b467f80f234a46848cff0b560ae497a42118422347a0c3c23d030d080e1cb8068830f01d403c81871a3e080c108c1151d11080e72b82b900f2347c738865b0cb20c0c6fa82f3040600f4108850b00d2173e30686050cb20e5c1fd867e8423196c59986591682197c76784ef09d22cc49188b348407395c738865d25ad061e03a8187040608442e7865b0cb2433c25b8255822a3a3a127c11505fd084632d8659219e01d403c821121b203fc2af42038cb619648678e5b096e157c03c91d8830f01d40bd806d0cb6196418181871c4a38a46ed82b905e6029c3fe8b3b16660eac25b809b1c8607f6355850b0f661444742418780ea0c0c036865b0cb2015c0fe850b0a1e144428e84430d021b3c15c81a3030e1c9c01e86e50e8e37dc39a86f30f0a093c12a82030dea1e94374927903b51e1659d83a9165a0f7c1fa87851bd91cd6308860507d20eac39a8df08de7068c15c805702f601b404d86f10d5a1bcc6c6474785e62cec1d48b2d07ea01a2393c51d00f2196c67f8d2323ba0bcc59d8b3307520eac59686f107be0fd467c8d191656460c1bd8d1c830f01d402b81fd0606196c32c850f0a16144434086cf0572110c28e80791a1a378473a86e50e8e1c9c3fd81871cc248bc0818d9c8ff72cec1d48b2d07be0fd47348785870e2caa3a3c6110c0a0fa41d58e6d0e6b2cec8c182a724511c9e03c8d0d03460ae402b817b00da026c37886ad1b3a1bce3da86f3040608348e146cf8cb61964285851d0a22143c1818e4b1bba396417980a70dca1b3c59d83a907562cb494683df07ea3954729837b16551b96308860512da03bc15346cf82f601b430886050262063c36e87910d62026c1d5919515da1a568c182a68d03110c02b817b00da197c32e822b02d61a0415c81a30d9e1a543728d37042602844e082030756456a372c6e505721a5432f816b05e6029c9458b3b10ce084c1d58d630de203dc69846e580f233fc96a8cf08d9f0ae4221865b0cb237846a2809f029a21e443f887110ce0eac16a86f110c603bc6ce468182f601b432d8e4b1a8237740a680a105e611b60c7888d110e1b741d5846c875b1ac404d41fd80ae01d4181817b00da1a0434286cf05721c9c37284b71bf60bcc0538b3b0756026c35887910e2a49d40fe83ac8dcb0c0c30886050dc91c9e30886051cf21bde25b86e58abe1a2c4b646cf80e60c0c30886051c96377493586bd8ebe157c345c103054d1a1632f865d045605ac34282b90d161a5425b8dfb25aa355a34ac65b166626e417982131a6d1a2e32d8de11a8a39e40a684b710e11a1632d8e4b1a82377472d814d05e612dc443468180f2196c6848d0d19fe436415c88928cff15d42f045cf822a157e3088605053e0bfc4b644f980f20bc668a81151cfd094603c865b0cb2341c67c8d2921b2349c13d85ce845b49b467841398cb62b6456883a9159501d61188074826746bc03f40758c1a181403a82370b9605ec0bc8b0d1d3a38c47288ea71b4a460c2d585791d36157c2ae8133171901d689f80790cba04e411b85cb09f2094403a8d151d3a3a9c2d58e7f022a0e5c034803f008200f48d18d63045a383c6a58215108101d63088605054e196c32c82b900ea38f46d78ed100ae068c057827b15ba2b6433585c91d9e078428786ed08861db436480e880eb0ae43088605054e196c03a82f116ea20742d582fb84f6391a178c2b90cfe01d432d8659075a143c22182fb1c8e36541788055015e1ed436180e285f70ae402b827b1b6e207495c8da105e248a43da8b3b0d5a0bec04d8d8d072e027c034803d1a610eb625b92bd04f6390a03ac2b90cb619643fd8ad115b20eac25b881d0b560eb40578e471db2068c28784430de203a436386c50f221e9434486f70da200641018135005201d410681491975094627c82370b96181409c80790c1e094468a8e9d1d4e16ac2af84b71d4a39fc08d846b1931094630282370c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4178865b028e006c0109153228204a40eb8a030cbe17f430686050cb219740e9821100d2064c1168237219e43441cb854507ce15c412b81d1027248d470c8ed11aa2474c10a89b084a309544b6422d84a23682108c0791a21074e08a80791a3e34242d582371a5104be03a812f1d3a08c40948a030c22181415381d71ca216ac11b8ea6836b39342d58e92825f08c403a8a030c221814153812f04d601a411b860d0c1e074c1808211036a43441cb839f02420c840598026842304bc13580690252075c501821107ee08b2135c03f05c108b609c8e888423196c90c826a83a704bc2fe86110c1a181432e810f0236074c0da82e121a2151432782b105de0844134822c85c3197c32d870e845b04a40eb8a030cb6183430286590c1e01a4868839707f60c842358507004e023c054825705c238f46d7827b04590b8612b881d0b560bec1164257874a3952108c12f05de183430881d3036a043c50181fd0252075c30783b3007a01a486883970642009c05482571c7a36bc13d821084af07f440e8257042305fc30686050ae2038436386c50f221e94375871305c208447238e5d1c4207b44f842118b8208421d9c65f0765074e097810f0bfa183432e804121a215140e9413992da20741d482570271074e32f865b03a2074c01082210e1509ae32f826b04420ece0b7915284af09ec71285ab1c8d09561d4813884a309ec716413982722b82127c64f056108b630686050aea07f407086c50f4a1c4c16e81ff1362230c2c089ae83fb015402b8d94825f04a40eb80791a3e08dc69485ab0462342203ac075047204bc12085ca825f04bc73f812f04aa07f2097c1fd04a208b408a80fd0c221814150896d242604ba116c1fd04a208b4127425183fa01d411c824100f2196c32c8d29219e09420fec075047201e432e822d03fa345474e8e651ca2090475385ab04ae01a401f8041007a468c1148b231ac6210212bcea71cca01e468a860d0c0a19741cb85ed0ade3a6c2f28ce083fb08b418180750472196432e81fd1ce237d472b82f305722d0459d82411da217042f68b3c83fb08b4181807504ae171c0fe82b90abe080c03a822d0606095c2e381fd0572157c27c82570572157c11c865f0bfa196c30686050cb2197430790d100d20e7c2b785450766173c114808b23560fd40b4850701ee11aa2e7c1a703a1170e07580c2876718142fe864f05720ecc5c282b70b560bcc6fe44f984721a1411c865d04560ae42fe860d0c0a434427c856f0a8a173c2e1865d045639ec6fe8b232515173e0d381ce83fb0c0c11c8e4b1cba377417981fd072e1a1c6ee865f02d61b3c6a041fd8472392c6ee82f30b9e396c05383ed02f644fc32d86591caa01640fe45cf8cb6196425b86e48b8f090403a455f8cbe196c32e803f007a468c0218d6307ce21c443c83a910d513e632d865900d20fec2854257847201e468682410cfd08b61198074830f0dac235407580ea061c6e38079022a33ea03ac1871b7a015c6e7807100ea37246e18b25060636e40ba82f3014e095c11685cb1baa0fb404d86ab0f661bf40f889e924ca08342df820b033a2832116cdc91b7a2c943088605045a0fa41d58dcd0d2a1d7a116c0a702ea01c427c85e303e208b227cc0a702ea015c04d86ab0f661bf40f8926484af01d40c38dc91b7a370c6dc80a71b9e01c40ba80571ba645ec04d86ab0f661bf40f892650bc608b42f28dd4845b015c32c85e1047a153c9434187830e13e4116425580f2045468a422d830e01d474e83031bd208b47538e650c1a181432e85ed0ae2179417a8bf2845b39946f48e3100ae01e468a822d0b8e095c27e8e0f033e09541f48e9b0abe178c2e74255847a09522e7c0a702e201e468a865b0cb2142c28791830a22110c6d280af01c61b043d986d70dfa063412e8149029a08348d58d4a8abf05c402b865b0cb217842a7850f230607742218da50dda02bc3b686c901c5095672880a702e2015c036809b04aa157a2e3c65b0cb2173c285455f814e015c03c8d1504ae4a2427ec04100d1095e03c8d1503d201a40208e0e84ab1abc3d286e90d561ecc36b80a702e2196c32c82550d7908b66f48171060601b475283eb096e08f403c8d151cca029c02b809b0d5e1e943748e51045a09540f891932512156402082031d35095602b86590bc6095c2f0854f232508b67288e6500ae196c5998bd703fe07c44f441878cb6196411690cf030d04e632c813905a62bfa108c21105b24aac4e34211963a172458d4187845a061c03c8210830f061c116807500f213f412a8d2689fb184430284b70abe13f44b6425180f2342486c916f1a4d061e116807500f20bfc0c381151a3d061e03a82ff045a061c03c868123ce171c37882ef00ae094408a807921b2349c335865b0cb225bc9268d8284a30fb4378817b00da045403c8d2723ee19ac04d86b10f221c54170827901fe0942378c079022a3432340c18700ea09122e3c07914090ece32d8b33167612dc2d58ed8845b01d4181818702f601b403c865b0cb208b468f8e3d1ce23b446fa805705e6029c1d98ecf0b8e01cc285846d0dba1e4435892030135171e7388df5014e01b432f865b0cb235440b5814d1122223428585cd0a22171a1d9cdf51da205ec036865b0cb2234c335809b17b22d0435581310f660ad636b818a845b) (ReplayFast.packedGroup 6 0x1fee0b283e101111f26187834e8f77186c33347b78aae179487b81dc8f6b277c35b47b3889603a23d6c73322b1071629e81c48f4b109c06647a381c6495c09b47a18886153c1bb479f844a199a3cec3e301151e668ba82048f2f0e5c27e479587c2199a3c0c07b0f021a9a3c9c69b00c91e460b8814b005a0ada2fcc6930bf11e361ef808a8f130c3c1a9478582c6199a18ac315062618623c1c6410a0619da3c0c69b00b91dfe3928514854b0af4065429d853a182c152477ba3320d820fec18303f904ce03581328ef3015c506477780ae27ca3bac09f23651db602690e68d1b0164346476b80de476a3b2c07125451d7e0388e348eb701648fe475980d6490a3abc173254d1d4e0b9926e8e9b01ac972474780f24362030c05300c10176029805c80c7014c031405f80a6017a032c05300c904d6036813483b7015c0ed407f80d601fa102c06f040904de0368136827701b409d436380b20d8a1b0c05906c101ee035807a876301c41d8435f80b20d7a1b3c05906cd0d9602c836483c3015c0f041dd80ae07720efc05703bd03a602a80e881c7015407140e580aa0392073c05501cd038602a80e0875f01c41d7407d80d601f2104c06f04110ed603883b4840f01bc10342518c3609423a1c7ad0f391d063d687528e7b1eb43bc47398f6e1cf239ac7a50ead1b8e3d286e28d771e9435d47338f664a3a395c7b30f191c9e3d987328e4b1ddc3ba471f8eee1d9238cc7770e991c5e3bb87428e2b1e5c3c4470f8f2e1d02385c7970ef51a263dd86888def1eec3c146f38e321e52378c7190f011bb638c875a8dd31c6439246e58eda1e4a370c76d0efd1b763c8876a8d9f1e443ac46cd8f221b72341c7b50d051b1e3da871e8d8b1ed437045f98f4617e2360c7a10bf11af63cf85f88d131e642fc40198d120062341c68300310ade0518053056d1ad615c817b05b91ac602b89f0856705c415946afa45248aa356c6592271195630d86548a8f18742a3467d8cb219f233cc6590cf119de32c86768cf7196433d443b8c3e10ea265c65b0995133632d84cc899f196c26744c98cb613222a2c61d0a89153630e854c8a9318742a4454b8c3a152a220c61f088110f630f843c8873187c21c443f8c3e10fa328c61b0ca1194e30d86528d570e8c09746a580f247a234ac639221d1a1618b836e8d0301e4694467f80f2349a327c0791a45184603c8d1e8bfb01e468e45cb80f234622e3c0791a19157e03c8d0889f301e468344f180f2340a276c07919fd0ece03c8cf8874b01e467a432180f233c217dc07919f50bc603c8d1485c30f8c33342b7a48a0172159c06d015a052c09a426b814a475212bc3e321b909562db866684a3126431d864e849f029c179825a845b148428441fd83fa47ac07484f10d9206d417141fd89de13b492e82e283a7142c2868417099d06d63b687168273493c376412f846a01d204dc7190e71023e3d986cc80eb074c744807503a639fa03ac0751406074c09486110c0a0a840eb808f047209040da408f80ea04a430886051406074c15081d7025e0bfc4b683ab0272093c32d81470152454c8a080710cbe17f432c865d0c1e07f4116825107ce433c08b839b011e194c23481951b42038436387910d62026c12a80a11a91095673c8e75088e2bc4584413983a6084403a826b03a6280c32d8147016604e20e9c12f00ea01e40e981151a3e3454127c07122a605540a49141140601e432d86591a1a33e48fb8cf119ea01540bf8033049e01ec35287b50d5a026c1f590cf1a4d093e03c820d0426487468441d380f2074c1278d1502363a8403a8129246e37a40978e65014e3a7403880791a2a09ac0b9805500d243441cb837905663a5c74d809b0616112466086b4849f04bc03a8079049e347c7388df5021e029c179811b1d9a280c6d78d7d015601546fa88d722a605240c586db0f4a1b140718443088e3264767424f825e074c11c830300ea093c08d8075025e0c0c11c824f04aa05fc02a826b0cb6051c054806906f20acc12b82b701c61b1c3c8872d21a20e5c6f68df106160d7a15bcdf70886111c64c8dfa856709041cb914284af01d48a98149025e0c0c11c824f04aa05fc02a807104ae029c179915684af01d41358069025e08e450186050c1e39d412082b71786455473c425580e204bc1818075140636346ce82f304ae095412092b884af08e440982411039093e50180791a1a477467c8cff02fe0bcc1278cf5015601e45018cf900aa01c432d865922a605240c586db0dba1e943c886c50d62038c04d844307d6143c693424f80f23424686865d241633c41158213056626d20e9c075140604a403c81d3246e3454135810f023617f432f860f08763a846bc8e3100f23454306860500d243441cb8e971d3615d423584270ab2112463141d380ea280c3088605054e04bc18180790cbe17f430781d31a3e38f47388df51b5e09ac087827b05e635f408d843b1d9a2b8c21390d11d5d074e03a812f1406184430282a70606074c08d85fd049d09565018d8d1b3a05d405382f301361aac3d986d7031605248a941d392da04a40eb83ab00e2280c0fe80790cb6341c68691dd19f233fc13d817f05e6026c35586af0f661e9436b86c503a633d405991f50289074e05580e0827301a41cf8120825f08cc1188075025e280c3088605054e)) (q (ReplayFast.packedGroup 6 0xaf441b86890c4236846ac88548c430af416082bb0c7a18ec31c86210c12292c52188491436291c26e82d904de12bc0ca8529087613945209125081229343de852f0f351a2631b863d0856156c15d82c1057a0afc41b863b0c7217ec3028609109e292c52188491436264c27582d924421f043928d8709c21a24520484f857e0af416082af109e35b441a484f855e0aec16082bd106e356442c8851108a13ac16c92210f821c94436830505fe06146be8517109e11c423c823b087a10ec425866509be35a2436c26910ba161c412483794a63564430455b8c6e156c43782cb10da20dc6ac887e90df18dc2ad8da1147620dc517486d8ab60b2c6ac8da110e50d5e0cc8356906f156c1578a2705960b244368d6d106d21b651382cb0ab60abc31d8d5910de098c18282ff030a0b3c6be886c944f156c15786390856357431d86091456289c3328b3b108e0b344c88d711abe0bfa6b8c847059a264427582cf24421f043928d5f060a061428b8d7d08e211e4514823b144a10f489b8d6984560d0c0444d5f84d228dc2c388d8967713ac0c98301059e48843e087251abd289e2ad82af0c7235742fd86050cce289c4c882cd1ada211a2adc6391aba18f431d86370bf618146cc855b058a0b1c1618991108e28ac50c82d5167628bc27592210f821c9451386671abf13843448a289677156c16182c7108e0b144c886391aba17ec30284dd0cce289e2da85b9146e15ec518455b8c6e36645118a270ab62cd2513c2c9136a0b2c433863b166218e46ae86210bf618142758b3b0cda1f043928d5f0cce16d42dc8a2716792cee2e48b3a9abf1384597868988e614522adca23059226d416588670c7235742fd860509ba199c2da8d68885718ec31b8621018a357c6c48d711b32156c34482cb0586219c5988b3d01ae1714597842b1b3a2cd2215c42b09d61d146d2d0bb0cd936766af8d891ae2156c34482c31ad32cf416489b50596219c2fd860509ba199c2dc8a278af62cda344c55b0c6e36246b88d991abe031431e863b0c4217ec3028a2b143228dc51182d50b8a0b14163866f1322211c3de80d7246628a42158409145e10b426e86670b7616e4513832b1461156e31b8d891ae23664062863d0c7617ec302855b1456286451182d5058a0b1c4c888470b6a035c3338a2909ba35a4517455b8c6e36246b88d991abe031431e863b0c4217ec30282cb05920b0c43389b5158e2cc406b85b504da2cbc333840909ae13745998b3509ce10ac239874521761d3c344866d0ab611326cccb41058628ea6b8c2af1ada0abc6c480c50c7618dc6ce82cb10de21fc6d088731ae221b66cc886c9b430abc6ca4d9d855e3624062863b0c6e28ec5158d91145235c46ca8a2e9b230abc6cc4d899abe36241578d911b3312a432b4d919abe362415782bd0582031431e863b0c6e36444308851108a213c16c8d6910aa365625786569b23357c6ac8d889b1b161c4734d89857e0af416082bb018a18f431d86370bf618144c98a1b1092294c52182d901ae29046b48a4709ba361e33385b50b72293c2bd8a489b0721b41638b2e9ae335a423984eb08560b3c91983010ee2061428b442b881211cc2154d69881235a26afc6391ae2357a6bec47309d6488428b8d798e4a1f026b8c2bd05820aec5258d5910b135b60c983569ad311cc910842b1ac71d243df4d5f8c72357651982cb058621dc59c8d5983260abc1ab4d5789b210e26a8c4170995353e059813e9a97151419184289a93184c2a24d45882210e26a0c2af0ca534f618b83709a6f18248874357860a08d4180434d869a007c1ab43d580920f54699c311069d34c62698411087534a620492330851349e30e86669a47104421f4d1f8c920a8268ec40f087934661a084408627184c2a38545009e0c4c1a74d15881e10ea688c64901de0a82686c1970601342629985449a0f48cc681c4eb19ff1dc428a4cfb8682442267cc535004d33d63d4864c99e3135430e825499c314d429980269983035c21d4cbf84d20c0a405c11302d11fc63f882bd101532ee387876297e701c40378bf29973462c649c7610f5619325f9c52d0b5d2f6620584be97af015c397919b0402467c00781dc978701c41f687329733006c0e54b9589aa133a5c6c30f07220dba5c2c04901112e0602581d096fb07ec186838516eb0d845b9c12d00c12d6e4ef86a296b3054403d4b2785e60b72592c61d03a12c8e01880a503f60e2c0304b1b89ba05ba587c03106fe0d84586c12d00bd2bfe01e808895e302e409f4aed8b760f9a449c07b11260632573c2f302ea0ada570c17f04f6038256ec41709a213fc2644ad98166055409f4acb861e117c1b74799841e06843cc4a0d888613ea502c5230ccd28062b085670c3127ce26f89f18c3e199a4f7c4e10ccd27a618d83190c31279e1c2855900c6271e41181dc93830f840b1808893730c541a7422384461e724d9d23b041126c620584b8935f115c1b7496f8c3a07324b6c05f11af48fc03e48d393be4562465c5eb0ccd230e290819a826b0ae40479205026a004c1044135857205ec09a48b586120d7a456c0b101e522a60c6807d1127473c36c48878aae17942e8487988be0dd2435c6bb0d4d218e509818c908342cc1f990b0903b137c21d481380560172406c02503a11ff6071913d03c1006607190eb0031) (q (ReplayFast.packedGroup 6 0x1c4035806f0f9a16bc3c58717078d1f3629688088e3f08fc2b844bf897e16e42db87cc897f12fc40b85bb05921f6a25fc4bf0e3e1f3c2d982c90fb91f3e38f87cd85921f6238fc5b50b76206225fc2c9097e16ec2c987d0897f164c3e643c987921f3c3fb43c98cca01b4038806b0b6616c43fa87e50fde2fcc3c587170e3e0f24191832706561f8c3f387d50fda46643f584bf15ea101c3f4848f891e10e28ccc6650fea16c43f78bf30f161c5c038806b0b661f941e483270fc60cac3f383230f0e1eac208843908e2129424787f91e9a1fa23eac06d00e20c8c19587e7093e10e42038411097e1faa3e7c7cf23321f542dc85930fdd466615f87dea32f0b9c72a51958936119a8c9c021003607426c4d281000600446c45191850a079a8c7c1a703cd463630a8574a31302943464ae7805a2b9a5bac30906c522b64568126849f083c127468d96ea1a32803c1a303c1360e02580dc910b360c15d82c111093d1e16582cd1351371e7a38dc7200d461e31886270c5a33a28bfc59122fd461661d8c410b7e311a61dc5c50b8230ea8c1d1830b0616744a251839296161c61f489794be30140638896a30345fc61c859d128545fe2cf859b12f91e06015878088b3116428744c38182130a8bed13d01cd45ee0d481cea2f3186418a91758a72009a8b8caaf22df0af45c45169861e0dba3c0c09d0f01456e262850aa2b31374770429b8ae615bc14d864501e5455e2ae81dca2ab138c0b7446f8c0217ec237515182ae02228a1c157028144be897866ca16700cc8594edf833e3b7a8a0c51d096a142289fc4c5028144ee23784b2a273072c2a551378a46349a129c4b704a53d1e0a8814b1e8d44b60c0844b01c544ae1e690cb1a620d3a851c32908ea428a884c423019943de1c58ea8a1cf054487350f580de068c34150e7813e01f286fc649054d4366019814f0199434635d86d0a167054445450b1878601f2435c033013e21aa6a4c4df068e352421f475384f61d4a431c86300b94016322846e80ff085c03f4f578422199a7a6c6270c993d1634b805c9e1b193c3334f0987020e1c7844f0b87160e348514ee9870a3afc1c48ea89dcf068c3bc4ee38c8e0ac2770c5b50ccd3b5e76b8f0c9dbf07a43bc4133806e084c0994edda5a2157a76cc6ab0c213b5e1be8f0a892b18ec24a910e9da31cb48cd90eb233e00340714ecf8cd23b36221850c9d9314c42a34ec58c26181c235477580da1dd22bbd1e10dcd15ce2bb86070ae53b0626f8d149d7b416c109906890d705444354ebb9d7640140a78f4c9d7705440a58f449d67188c3364eaf861a0eba6dcc1791b713aae26986669d4f3a9c7718edb029a3b82753cea71dbe053c7744ea782a2052c76e486b80fa21ac0664ea58b660ee25bac017000e2dd2750c6370ca13a762d885449d3700c402f8e97865e3a4e36386989d1f10248964e8984d20c12155c63d05561942587c309161d3a16939825c9cff18dc8874da58a2a16f46d2876e9cf719c473cc77f0f8139d626b86669ce33b9c0f98f869cdb14c42ba4b2782ea2c9a346c68d03b939a626b816e9ccb0c241bd835e9cc3067c0ee4e5d89c210e272dc01f004a2c0c21e4e5986220eda72bc0ad029e04da72ac6430cf1130e26181469ca712dc09d4dd582f202bc07447a3898a43f237dc1591a9d09660bf80e884a705e4057814b0f45093602c855d049701c42d581a304961de40ee91bf0dde094c37985d08497092c10286fb23761bcc92482590ba1092e126824b1baa17426fac2c3146d287e1618a1e9b9f12346ee8dcf01ea37d2728c7150ec539362ec863f0ced392e32486189c8f0ddc1d04e438c7a443a720c4a5226d17c632182e70cf517be27485ef0be617c42d689fd0cd917be27485ef1c5138f6332816b02d238e6022808a9c6b14c42a24d338a8e15140278d329c5313a425c4e258b7602141154e21866a0d140134e19894634c270acef9208a0dfc8234e0fa07641242d5904e9c0312a432949c7938e0182356c63f0d5937f610b8f56893312646e54dfb8c7219426fbc4951b9537d620785030c8211a26f8c199060937b63608719085137a62d886669bcb126c2344de1893e10e26eec4d9091a34526edc3ed0baa375637292389ba73dfc0a68f1a9ba30ea425c449189221ec631d910e8d2714b40ff83a90b5d09fe314827f0c9a1a4c3d84dcf8a0614a26e6c02b00be48fc3a6430183260c026e5c63b0ca5372631d849d0ca5371e0a78f4e8367012404541b1836206cc30c4dc380de48e21dac3e9061a0d9c96983b49b7f147c2864dbd87da0c342ae83669b7715741b24db9815e357a6dbc3b9077e13546a84db380e20fac3994daf8306467a10dc21b011536b610691b08f731ee43d34d9d881612ea6ccc52d0a7d3626586835e9b0f12dc1d74d7d8b560ec26b8c6d30d5201f23d2c0390f4935b62d585d28d730e2421386b900bd35a605f81470a0a0bb235cc6b901991e761f1808b0b6a100a28dc79d0ccd058e28d81630335357e02a91709abb013c0134b3b8a6e289e323861890ff0684107820490df0fc42aa836090db02e4079484f88a60dd22f7c71f0f821d8c38a85c10b5a17bc336483789c602140b746898a5212b4200455b8ab6188631088f10b262aba310c59d0b1e23a22adcac111de165c556442b8c6e10ac2ad82bb0582) (ReplayFast.packedGroup 6 0xdda95dc50b08d14ae62a2804f03954ade2588e7ea17f42fc3264cb98c4e32e238fc5310e3d487e2de84e5243d4ace20c8618a5630ef4394510588fe341c88252af858a2652890d1211c091d263b087491c094ab61578ea0a55712c493e50c189d6469a25ec3a9218212f42f984e50b5a16f490f52a99c4215128a4c04f22920d3a405c11910154a9e20b9272a54b09048f652a38a621522950c5b11d914a7e2d8854ca53b102c1d4847f064a10a41e2929b8e1e1d2a94cd10b0c994a5e65d83c4a1bf03bc86f523b803a00941a74a278c3a14c45134c938752324a63bcc770b12162c49d49d793ae48ea63bcc070b422562607cc77090a303a94ac26d0c5209f2617cc2f177d48d65338ab70b1a23c25accb5914ce2a9423f8a8096b348d45ac848514ad48d652e848314ed30be2428ba29837162c9234c01985e306c6009234985f4a5c94a8c2ea52f317c63a847d18054a5623b848318254a4e1b78572985f30bc23a8c9ca46b31a423c8c0ca317188c3148625164133fe1d489d893fb13a44fe41b389c2035c0d9816c9527462c2738cfe931f0b144c74997a46a265a4cdc99b058a290a542ca851536139c5494a8589d613a4542529191b60b14460528f858a293a946d28d0b36167446e528d91de1684532528b8b3a162c55a5289875249ea943c3bf07cd28460668a11031937a630e8de8a50b16dc2a25283868e4a0618883b8a4ff0ea42f7527d855e195a935c4e124d549ee2738cff15e949e6270847124c949de27080d7094e1102922c0d724892f2e2758bca93fb0ea44fe44318c1210c4887527583c649ce1b78574a4e309042ba51b58b6e46d2937c5b7068e1512936c1ad0395273e16482c3139d476e20691daa4d712a493252698b6e4312907c2c3241d499606b8440991713a46455263846617b291dd23b14a1498632385390c31497e0e081bf11a9497627784e919391c5e2708716a4b3165449252578592272292ac2c913a149462778c949e8f3d1c42f52178596485a912c5b11c69484e253843aa417191c8bc51398b6244e24fed21313fa490a424d225134920e641c920b109120e616182cb107120fe165883ea49f1b94397524794960b144d15245832605ba4ebc2c313ad291e0278352948b291452352438b9218ac3364cf584da1e6c67a49d78592275a91dc2c513512916162899e93b32914162899c935726ac16182c913b126ae4d582c514a548de2fd85ff0add48d61628a3ea35318e48d45231846615ca917c4eb0cd9215e166885699f315342a3834919f148b62758514a45728f42d088daa4530b0c42b5225858a2932911c64901de11a26f2c64901de3792900d20114a5487e31b867690730b2441c4849906a0b14424521d8956443a90bc2c91085485623b8481192944e6012801f2271484e29785c90b59482e163920a939b0b244e6483f859220fa907c2c913a5482e1668992a2730c7c1889138a407011c04452018b92292a8fec2c31115213642682c7147d38a671483b8a3f70aa417f51f78b7a17b28fac6430cf547ce6658473194547c61959102a3db19142b751e9862e0ee2452c47711491f1e16582bd0f8d1f163e282c10fbd479e26f83cd0872104c20883bea3cb16842c4897890970b0442551df81a6009a8edc4ef0971322e2758c8a90c7218c16182bd1655476615e8b3c99ff1c6c67f51d5857628ca8e9ca2f0576291a8e8c2bd16cd473615e8b3e96830af45a04b3385860af45994b79857a2de28e5ca2d057629128e4c1930605471e1618bc497d30b0c5f4519581de46528e2c62f05aa19ba8e1c31f077d214e16088528efb1c643be51a5877e38a618f91a49927188c2408c931c51470642c82c7149546fe2c5895a985b12042418c2ca36f184c3038464a36b0cfc71a51b3817205028d8c3231c6946be2cd8a62a34b0c442a2488f85960b0c4474861a34a21828d5c5311e1546a61578650a34f18ac2e2866c9e1718e42b74daf9b5e3c2a8d2c2cb058622428d0c5c10b9230f262ec4e909d631728ccd07920f619ac8364c0188f612146004e29881638a28c8c41b0c3143d62778c969b5312c48874c43803e0742456c8ad024928a651482bd05862cba514ca290576290251dc2bb14751ee63dc864c93cf36a44f34c3b9876310a430c861058e294a873c3490392152a86cc7430f0d42ce23f84811871224e43388929e17216c1638a4c9ca70e542b94de1857a2dba6e4ca37058221726ddc0b301b9306e23f848108e6306a439cdbb05960af44394dbb945e0b0442a4da9859636a2433c2c305960af44334daf85860b2c4464bf394620b0442b489396fa224a5c6c48108e62a425bec2c70576211a5acc47f0902299a4f3ca350582216a449c8490582288a431ca3d0576289240cc0a310c5205e1f48b7c901f027c449480983e6279a3ffc09f21651fee02b8dae8fef028c0c647b783e21eda279c0a509e501fe05690d8806b00d403f47f580ae43d23f7c3851e1517be2e085ee8fdb05f472947e587e236ea3eec03316b11f6e05392648ecb0fb43b2475f87d21d7a3acc02b0eb11f6626c8de0835f06bc8c847d78066439a3eac2d522491d3604e874c8fa30abc6e447cf808a1fea3e6c55d0d191e2e2298b8c8e2f035c21f44bf85860af43ff43c787920f1c15e880e878f0af416483c70b721f5a1e3c2bd097e)))) (q (q (ReplayFast.packedGroup 6 0x471457985a111f91fd626e87f496ef063c2d88b7709ba065c9265139a2720efa04ac23b012a084c2af524d8c3a49065b68666a0a706a410541ab8c2a06ac95c4b9980422e62787d0531e1e07bc83b511f809e15125bbc18f0b6218743fa866703262db6920816a96970c440134ad395a62d2c2418b6095a7120499449bb859226ea54cca99057a2dda3cfc0ab01c50e96134822e831f2b4c30e85b1031e138433386870f3e065c1d28b6d15a60bdc2d890d3848617b25b6c3050f963b623cfcad30c3a16c40c784e10cce1a1c10883a505f2447c30784e102b210fc36fc34707fd0e9630e85b109c2199c3e58074831f2b4c2d883a5031e138c94f804926250f5611d8302831f16c476482ef0d0e178c0a4861d0cce183410884f10a960f5403a82f705f2171c27691dd0f3e05a417d80f902e22db4288818f0dbe1c1476e820d04bd3b7611d8edc96db181430781130c9e3004869846a8f3f0f5403a914524364404042820b1db90e962d8861d074a1374632879f0c1a1512102c5ab04090e961d287f50f3f1e7c3c643a58d0e16c430e83a502ca056433382110cb6181430781132586193c95d8c00874b2b4c34383a50feb138c1ff46ffa6022a921d2d24d008e0bbc2d885e30c3a199c32d85cb0422157c1d2803916da072c106808504d20eec2e380750c2208fc17c830b09f205a48ee914504be02a43fa86fe96db486c5b6533da3fe01d218ec31d076d2d06023808a94772d041618a3aa6773c1483581ef2095202e26e8c650422202c32753218cb6319298cc0ef226608fc68f51bd8cb637a2831c61d1ce9342659c858916552b4e99d80471a122b4c2d881cb0a6a1512594cb9f05a22ca26cec47108ce3002568c2d50cd62b446ce8acc89e73c44831907909e64152684cad3244a1a1c2d8861d041a0214684931909ba3194306865b0a960edc10e93210c2201d42af868105da08fc1b885ab04f213e42fe81a30eb646f4102533b95a64a7a99cc0ed01854cde26b93369ceb196c73a5337883e04f41dc84ce9a132b4c2d88d08901745144055335941e231a98ac58b13c924ae2ed85ec8f3f0f542d8861d04424c543cf466d8c4644a43d390bb0cde0b3c153866d12552cfe323931b0c312b6e56d8b3ea6670b4c564492b8c46193464887a90f4e139491990bb263a19bc5718e05174a1684495466d8c46193464887a709ca42ec98e866ca4570af49155331805a017a997cc410b162532996c2bf12414c5e484892305a224e247ad31711ea23da995c41126054ca62428b44a64b29dc15e8b60a06f41ac81b820f20b9283e50785a126494c9e324919095a72b4c3c653258b12233a507ca0f0b1a23524eec9e109022772991c2bd13254c6e138931a8f1b01243c64a0793d6281c23f89f893770af44dd5321a25e199a98fc0750ccd4c7620b930295a72b4c94183d4a63709cc013531785aa0b644854ad38c3a16c45698221262e4c6604283fea62f319498ac5ed225f090c03a50bf8c4642fa648c623225d2cfe59f82d915dd317e2758c9098bb317462f5313869e14cc2a34ad3809202145695201a4022932569c5b10c3a151c306853313de0d3a40bcf6320d6423482590891e0a02842ac802b102d19b63378ad30cd94c462708b03004e034c21d52f7a5ee0aec16188d8a5ef4bdc46d530f96aa0af453350118b122372534ca69131a31342c68ce894d340441618a690b4223ca986c14702d94c2e47891cd858624da607d30b239a303a5d3cba705862d62569d1c505a62b4c2748ad08e932dfc5bb84e90e9147468e88a80a26719248994a8395062da2617cb9f057a2b125f0c617053d2b3e16982d5159d2e9e5d38bb1178e11fc5f04ba7985e120c2408ba6a6173134644847f19ad47362418481186140465fe8bf10b122eca635d08120d60bcc8084c5f98be13bc635427584ea0c526c4c0591b112cbe59782c3057628e2597d1cd14a12b8e59782d915c52b6e16a82d315b52a0e15e8a8296832d045295309816a02dc30c5307a3b2167497b52f5823205ba77fd2f5207a07cc77f530582d604340b64aed89c62bb2965c63d25954c0e26b84c8a6030af45bf52ff883e132a97ec2d311b132a63128ca8a5f70af45cd52f9857a248297bc2bd12154bd60f881fb1df1319626e8666982f31942418477182d3196604847d18c94bce1e88666a5e3065429452ef8c8a15c2657c6230c4e32ba976c57d0b1e2ad2975c60908714ba61878372a5cf14b42d652e58b2a165c2c78948991f102c2048c8e97ff0cac5ff52e3895e1a523dfc7bf238936666cc8e04a43b18e490e4bff86522ffa33bc5dd0ced4b86270843aa5bf11ec63052dd84ce0c1296dc6450c3245d629b9174a2f319148bc47b98c461ee24fac47b090227d265cc47b19714b66136862f0e8533d62058cf4a5af176411a85eca5ab1c9c35152d18afa165c4b94cf58c5233d2360c63504da1b026ccc77d1b31476e1d686dd09ed29161d491da939f273c52251f188e647c2966c2af06014b2e1568650a593035c254843a979713a45e552c785862fb25f3c2c317cd275616182c913a94b162c98924a58703e407f8168a55f0cf493b4e519ca216b23a4c7491b39483e52f82c317512906520920ea4af0ea41e2520fa4ae28f2520c2c3255d21269078848939b273452049cb93960b2451f52bd93d2) (q (ReplayFast.packedGroup 6 0xbc9a2535783f601929aac02f00bd4d4e0f78d08a6a300ac03d534f815e038a9a6c3cd25014d2e26c89f0a69302bc09b418b82e6062a7cdc1751f354d1e13d80e6a68b07d402e534383e6156434653418892121a99fc38f22d14ce618683e906c14cd6015805ea657377426c84a3024e047c21d82a9265302f4079435180360d42991c2bd13854c8638287da86a3008c1a84275804a008c13a4b6382e62d8c070531f808207440e593158b721512989ccc918f2120466d5305862e0dda97ac5571cc21bbc37885a2a5af2f5c1b092cf8022005c3bc524fa49e17422ebc3f30bad4b262da8228a58702947428060a57314dc1b68574a567196c26b87baa54f13dc09b91650ed14a6e5818438a50715ac1d05279809e2d2a932c473078a4a6c881502b88ee40aa92ec053259d23f601680ad0296028c09b88fd00bd0a3e0d78377257a009414781e6a4830604223879ea46b0fbc732522b87d20c341af5213871e2b2a905c0ad02e204da4b6c389078625b28efc51302ee1fda8e8c0b9227d1ae601686b88f6706043d9519186120dec213832ca30f0e7c28e83fea2f30f4c044801f076d45260528060a2730d042dc8e34a2631a7402f5125a1d6038a660c4e11981439e27080d72425062e051818b1426017a82ec3b9099141661a08e9ca0af112c826502f8b6a09a42f6502ba25234a43d450298b623d7e1a08e349eaf13849644f538cb237a2786c5bb21cd2df61618b7c806b028401a47dd813e1f724e5c4d113953b5e26b92c28e9316e43a44d4589a635126e7c4d91b9d3b4631e82ad185907f602a81fc9bb701c46ed412b80aa04aa6dcc0551da11c7e31c871e8ef715743bd91569b3b05cc3cf4d098dd61a7467fc05d000e0772672c06d1b7132a61fc83b898e318fc2ef867898bf16c4617d2d70d5930b62578652982f01341a745178cf208dc17f41898312145a5fecc1709fe30b4604848518e12e9e274912496ef1fbc76b4b2da15a0e147884b29a6364c9a576c2410bd92b46304860b018529a6299833b0a89296e989854c947f185430382a091fb459434c45698ad21862336c19716350a763238574836716ac672418f8366063c14e8cff068e19b40e381c909c23a74309853323be10fa40bc411082a051a3a4c535038e151a14ec1b3031e16c414e92250a621d2419c88fd0456176c11c92928e930a7429885b1244a06cc76481c9069e0c3c189910116ee063c30e8b2d195213f47ab8ba70e92300440b47498562191c90582850ae90a7667f83f9031e06cc67f866d038e072427185b1053a2bb42a285332386009c09e80cf02d90a760d9818f053a33fc33681c70392138c191833906e2009c067816d025202e409e8c2f23a2142c6ce8749057a48d24ebc273028d1bfe92e8c5f0dfd27365948bfc853b06cc0c78cff0cda0a7427185b10c3a32a427e84e309663004786471b857a296a14eccff0366063c2d88a3f0392071c14e8aed0a8a184c30a85332386009c09e89d6853b33fc51f81b3038e063c2d888fd045613f411d823907f20724271820d16ee0524191833906e2009c067841b01da05b45d3829d025204f438d89cc91fb09940d9471b95e6462c32687a91a121c6c53488fd05a62b42771c3bb00e933fe596818f0b6218741ff8ca9832a49025d3c2b10c9203bc235811325e92cb626e83fe947f06cc0c7866c93af033c99c49cd9ebe410c78181f30f0119b62d8866c9017192495947f5a30e32a2336c265045d06ce5bb89d7036619b423887f5031e16c430e89cd18ca202c3078d56939b19b45bb922b1399283e15d8990939b218c24189cc939713fc6a841b396ee1fd433681b308e22e9c1a39264836706cc4e5866d08e2035c69849cba57219b20d9cb770cda06cc93c8ba6933b01a408f41b396ee19b45d381b306960cec23893110042051a405c60f16da10ec926810b042119b633683f90c3a16c43369321101502562e380950641202e1dd861d0b6219b43fa899d173213f4405499d8b621874632860d0a9628fc7718c648cdb3d4c3368b770b62187450792251d920c8c1a3834b173206ac941899d0cb6104499591790a1926764eb89cb058a44a43d390bb26520b4c15e9131133e13a44ce49cba2521ea44e59322941f2ddc50789d6947f08d498f49cb947e21244e582c919fd28fe39c8b2d0e720af41e28a3e965b0f145964f638c8a4642336c66d16ee275a7aed2a7212537f682b8dfd20513d6682e906b04263d8a771d14709e119b65bb866d1355205e3279145260919b689c8b77031e16c430e8a0f244a3b24298914906720d245cc81ab0396069c7ac9147252616f433684b324e60dbc77188168cdb42fc1678075064619148bc857508ba19b27acd149079a4892507ca0f16ee0b146844a0f941e4c5499a4e4b8cb6392a76ecedd20b23d7410a902e9ea72ddc4d54edd9dba083c10b8f589dbb3d4c109902a9c974c6c72544f18b8e01d476e84f0a6474c8c4da532985862642980c2bd16614a9e853866b215148ae16182bb058a26428dec609254d44e689c87f5237934269158d08a27308d43fa861d227201d446552ff8b4216244c352c3827a4bfa725c4171c954a4e9779292a5732ddc5d351498b6248948a48ec8931f0b0c4c7524d808601a2579cc770902120c615858b128123f68948c770f521e9c91990bb1c0a) (ReplayFast.packedGroup 6 0x273656d89cc9c27342c1798d129a3f4c6c68f49b585860b2415e89b49b1f386c6c78e13271235929c9c30910dd173e30e85cea723043c151538f80d2007c1b84203807e080a0e1c7c3057a070a9c6c92f27170b0c4745389889206da9c3c04f06a9373604e8dcca70b011406e5383809a03729c0c6630c3e18042648c5d1d193dfe8839266999723ac15e891a992b07cc41d4c298c36187c64a8c2908e611ec5404c29992a186c7bf8c28992b187430d8c95185211dc66581bf12e9325630e861b0c3e11cc23d8c94a6bb11dc4b15333994e165c4b252f18586297a976c1131a1d3dfe23b8aa4912f012444b4f619abe36e477bc01506bd3bce77b81f303da3bca77bd02303f23be2778c4af221d130626081429ddf06ac0e64ee582362f521f0c3e107fd39c67388f7f03e23b925eacef71ec23bbc77b8f611de12f2629e8c0496d30b549994b0196022da41688bc896e32dc458582d117a93bde0fb81f903da3bda777c1f11ddd445616382bb10d143165d582c314c1358e6b18e04a04334cc1a64f7d871e15126e3cdc71ef9123e1a0848e9fff136424f8d189ca30ea472884b89f0f18e488a4f7f83e607ec7c34f7b8c7236a27bbc5bb21891bc630586150add16a601585a926ba1bc43504dd39ba63dda7a4cf491ffe053c7bf4f6183e607ec0fc90209e97053c7a54ebd9d7a3d8275dcebb1ef54636305918ca47f3c6c29e8f26a44705340c64cf98b6e33e2859c5b50f7537862708f529a4f16e4693474da47e1d3266fd2ed1552160c5564ca1815606040714c9b898a142264acc7d037e257263dca75057a2d7a63cc0a300bd31868af87549853187430f8c6d12aa06fc53b412d825a48aa60ac3d308012fa60cb85289723473c3eb4b1782ee1ffa44acc03018e22524b3c12d00c5256e1ef8b84928305fc3cf493d950e0b0c5e641c18c36187c5ac861d140e070463e90b3199524ee0218788912f187430f87888e7f187430d861f0e7b31f4643857b1901154630e861f0aa217e62c1858f18f1154630e861f050331ec2be8c7e836f186c30f81b7084e24ec14041b78c3a186c0db85510bf225a44b184830902163c49e896107f6259a2fcc5f90c36378454845f98c3a120c240859d0b2e325460a83fb1941154630d861f0503318463441b788e224ec14081b7090612042a8893b0c3a186c2fc873d018e156c47488970afa23aa39ec61d105a163c2be8831112e20ba2fcc8dd018e20aa2a8c0c50bf225040ca85508bf3187430d85f926b60fec96889708aa318744a192e50afa15444a241b7850224ec06286630c3a186c478897d018e20cc4ad935b130a15fc295894b036e01cc0b78193239906de30d861d12fa23c433083f712a20f2c39f873d0a7e06dc0e088d504ca17b411e822892b7186c238893b11e2031c41980c50c3a17e44a5847f22fe25d44c581950aa117e62ff85fb162d0a0614085810b2e16642c985f90c3a17fc2fd861b12b64d6c58bc36b1935256e44b861b12572adc15e8b90912f17fc2fd93848bf317fc2fd861b0cc230fc62485db0bda08cc2b845518cc6186c0b78687024e047c07782b10cc21096133892a850324ec062861d0c36187c1408379090611fc1c6917f155e332c66f80c71166065458d868707f20d3468b428188e224ec21280c50c3a17fc2fd861b0c02225c5578c39018e22cc4ad846b01be03bc64d861b0c3a2abc58b826d0cc24d6c66d926303b218cc71b82810aa217e24adc61b0c3a11c4330860106d64d6c66d895b2446498c58b81d921aa38ca4adc61b0c3a2abc22f895b03262fa24adc397023d225e238893b018a198c30e861f0902162c2ce938125e2117c4ad8c29112e06540b78687023d256e2c5895aa5e311c4978895b86d6256a978c6630c3a187c61492f1112d4e0630e85ff0bf64e046199383186d4e062fd85ff1936256e30e861b0c3e4c4c1fd935a927718742ff85fb0c36187c49d895b18fa162c2d0859d18f24e049c18c7a92b717fc2fd861b0c3e16042cb85990b2632046069385190d24ee30e85ff0bf6186c30f895712ba163c2ca857d12b624ec4ac938586d64e0e2ed856ea703187430f8c0506d631e2630c61d0c3e31842cb8952a32300e48c852638482498a9bfc0b3227d27be30f89eea227114c342471f8e3e444a9bec4df068e10e2594cb29004d4dee20b831c89e3197411484f0a6f3014c05283aca6ef069c5c0537585ce4dce2ee8e54a6e3103c32480ef08d53aae30f865b1d554dbe2518440942302ac0b98a10a6db134426e8140a537138494d536b807a022a99ed33d062201d26eecddd09b212349b4c04d08714436881840922194d9e2068dd0a6cb16dc2a64e3987a638e29b1c4e1087d123e207848e9e8705440a58f42a6c341fc2ac904297c318245f04aeb97e22ce416c8aea8f9b0fc43e64e9780620c2c1e18e9726bb02740304f859f0a07dc0f6903c9f0b40b40f890229f070ba433d4f7b9ef63ca27bccf791e393e0600f80689efb3cb47be814d1f093dee7c1814d1ef53de67bc814d1f01067e7938f1d1e520fc40cf830906f61dea9add35d26b625f44c5857b13094d7e4be88f1038223520dec1bb037a2aba9aed35d26be25ec2c18978a6bf15f42c78982a6bb162c2cb859d19b149b6020926ca6b74d6c66f858719b54d6e2c0859319cd4d662cc8cdea68b))) (q (ReplayFast.packedGroup 6 0x3c740d193ab0152008c8dd9165041204ec2d593d481e302f405d8023004234b469587b71e3a20ec794856506ee03c40f3483b8f6e3c749e28e3d1db60fc40fd8f2301723c5c9d5806d00420a340f3854f08c246723dbc1f1278a4eac05c8f1700da20ec79783f30f6e3b6c2ab92d71e32015c9e292390e0a3b9c78f823b161a3c92642d3c50aba3b7c1268f1a8f6f4eac02b80b91e2e01b491c8201190a3ca43db9156990b4eac02b80b91e2e01b48cf869b190936b61c68f2c990b008c076806506f20dba41dd3c50046006c010883b07e20fb42b68f291e56153c22f836f24264eb41bc8f271db617945918c850d3e1c14370825d1b5a168a41dc057278a4eac05c8f1700da48e4382820127ba3c9441d8edb25ae3c64586c5e50fb520ee9d5805701723c5c036919f004620ec7948b0d273d20ee22f837706de153c1bc883aa7bb08ec78f81a31c7a455c76d845b1e514eae05c8f17012202640b8817b1e323c9412192d7046a08fc7988edb1e423c740f7845b1e521f341c193aaa7b707cc9e853d982f602a401182b91dce4f5e09d83e927ab12d41df8f2a9b6f36dc1bb50ff88be0dda2b6c0bb01720fcc1f883ed1e5e3ca479590ff260915a687d8f2a8acb15942b686188ac7158c2b453d38c8e078c2b84bfd889615745fe514983de45228bec6ef22d61cc434b83610012018a7c0cdb906bd039e7c0837101ce3c748a384fd047208cc951923f2751070e13d917d03bd039e96b8f1906de117c78a817308860dc42a781c31e62090c792827b01ce08f43648f1f268f080480341c3a5ae3c6478a8173268e070a9e8ce3d1db54f3e2f48404a79b07cc4e353cb879a47a29e4c69700c94f1e2b5839508ae0dd29e2c0a7014a3c6496b8edaa68b02949a244fb888a48d427d86dd0e594e5e1f883f307da3ca47978f2b072a444a7a2c5e504c1221e3bc87b78e66001c7a2445b847608fc11a8f1f1e3a3c840d1845b03ba029437786f3110e16ac3db8f2aa71f0a5430c8315017a2c0c21052f586160ec2892c397271d334e13d86b10dde1cc42248b74990b3c6c91f92f48ffb0de41c58371061e3c9a22dc55708b507862a782391e3e01bc1198f2104823cc402a8dc30e661b9436b81e10bca17520f0c6690cd63cbc28685110a423c64007c2f3032100360bf805504f600348cf91eb23f2004c0f0400d801a003c3fe4c0f846608d478e8f25034609ec5fec1e1227a37523bdcf3107e20fcc1f68f291e5e3cac2298f2d08a60dac8f490fb1d8213fc2828695181e17345fe8c4519a611fc642424b87da092a14bc17302ea3c5414b8f2486cb0e141b246c5814a4e5a0e1c4430ef6070c2ab912483871b9c37591bb0d8a43ac07380e304f6001479284fd04763c6c78f823503863c82892ce6109fa3c6a3bdc379072e0e6c7948f2706120fc45c9877b0e5a004c892534788863c540b991471e4e4f0c1cb8f2903e22e4c790872d046a4d1a9e1c4fd27854d1e87593471e494f0e0f68f1aa7830e0c28e8f2ca77f052409f53bd82ea1cca9dcc06f233d4ec69dc93b1277703fc79153b9820e3c8a9dbc105276d19d633a851d0a194ede07e93b0a76b27a486453b181de09e40498f2d1a5a34ac71e8edb024e0a3414882871e3a4ec479492bd13d2153c1b7838f1e4e499c0f993b38d2e45ac0ef53b181260e0c1f88f31047a08dc78f8f21034607bc0ed93af904601929d6c3172191357618a8d5ca757040479653a99e3e3c6c7908227041e07dc466539b87264932773c06f1dcd0936126837909f9093612680a71e324b5e08a8f22849b17941f8855d03e24e7c3c785d50e02091c96b826105ae3c949cd877b061a08ec1268f2aa73f15741f8919b23f20d8400b91569ad3046c791424d9e42093476d80a50f9a0dfc9a68f26849b3c8478f81a30aba077437785bd03aa0914398855d07e2093479787e51e32045c796844507020d923f2c0a702ee4e7a126c5e5049a1f9478c81711ad23c5c9cec4c507751f96379873107e2148408b87e507023cb2126c1a30ab207c40ee86ef0de61cc403785e507e209349ce8f2b014e3c6429087e506f20df49d3c3ff079a3c9a9d2c5b30bd94e8e26290faa7430b14130539f8aae07c49ce806f19294e763bc939b8346325611d8f1e938f155c4e38c948f6f155c0f8823b1e3e068c8dc87b722d6083c34b8f1b23d20f347938b230f2e3b6a9ccc18302f63cbc2628f16938f000c00789c6a72f1a5c9ab53898bbe176c870836b0a42143295fc09102fe3c5407e915580ca3b6a767d2bf1e2935a60c2817302e23c5478b915523a11f962ae87e51d9e175217bc2f71e452c3679184618206041c76d83831e590bde9c4817102ee05d478b8f2f1e4a0bdc11f8f1c85ef21b422f823b1e3e3ca40818edb020e3cb41c1844305ee116e1218f3085ef0bdc3f2800916190bde1f8855d034601bc02b8d2d1a561dec1b081ef03d61cbc8cd87311e423c6c10086a10eb609e49ca919f01fe2c3c02f8f191e4e00a40b8817702ea3c5c7978f25017221b4230845b05ee06b46b48315004d4e56051938981fe3c6271ec1031e452e4e2ae830907e20d9a0e1c1a1041e070a590c2210f192c662d98e3c944726d415f82c514452bae5758b9305a22c8256dcb1917d60b445c54ad595aa2ba416c8b3695ab0b541698ad495af2bac16a82d315ad) (q (ReplayFast.packedGroup 6 0x12d43af41b584663c849e280bd1e2a08fc792817f04723c7c03780a900421182078c0f11e3a08fc0788f1d09ea3c940018f29015202f478a81b50f6645cc0788f1d030201549dc82391e3d06d60788f1d04663c849e28279017a3c540c0800309ca001c78b80c10042079c80281e081e303c479080031e520b8c798855d00063ca405e8f15015208c411a8f1f1e4a09ec0da87b285c703c411b8f2081e302f478a818100063ca422580a9278a0b8c79880f11abd0b8e9e280bd1e2a06040018f29089604ee2ae81f1017d03c6037823d1e3d02fe5eb92cf06cd001e003813b0271001e79093c502763cc40038f1d017a3c540bc80031e5202a40118243047a3c9478f827b057203c49eb80be8277001c78e80bd1e2a05e403680031e5215741f8813b1e424f1464282e31db609ec2b28f248277000c79480071e3a157405e8f1502f202a411882351e3e3c940d18c0f057209ec5fe844308921d6c7978f2d0dce45948a0813a85c7000c1718f28800f001c27ad3c5075b08cc7904007800e13d401083ad017d15a628e850889eb000c79483f105bd0b8e1f880bf817a3c540368179015204aa003c129000602f41208ad10de215bc30980c2800713d476d80030a9e02fc05e8f150046001c78e827b1e4a0b8c04881811e5e08ec11a8f1f1e42068c0f781dd22d61a5c032837906de114c6d642e3800e3c7405e8f15017e09ec79280030a9e0b8c27a8edb0acb08d411d8f211e3e4f140f78ee6800f13d476d82e3000602fc05e8f1500aa15ac11982391e623c8478f823f0bca4f140fd8f2502fe001c6e182d10e0a098227ac397017a008c073836f21de106c6b4846885c70b8c2b28f2485c70b8c76d8003017e02f478a802304f63c742b584f48acb0b8c76d80030046090c27ac77b21910b8e17181fb03e607f479042e385c6024c04c80030a9e02f478a80a9004601941bc836f0886038c8758d091e3a15ac79893971b590b8e05f824b1e4207ec34f87050d2e45ac0498003017e0b8c78e856b047e08e47988f251e3e3d14168800685c7000c2a780bf017a3c5413d91b9192a3c92125c0bd04963c52001c0bd1e2a02a4011837706e2110c1cb8edb0006026404980e3220e0b72124c2330491000e05f80bd1e2a000c790824b846a3c94119827b1e39000e0118371072e3b6c05e8f15278a07ec001817f1e4a090c27a424983e63c72001c02306e20de41bb8443017a3c5405480e31abe43ac0019130817f006c12580bf00d23b6a05fc2491e42008c125836f0836110c1b880bd1e2a02a417184531e5e060407490eb278a153c05e8f151a5a34ac9a98f1d0aca15ac05f8f311e2e0fcc67242e384923c849e2802304960dbc79682e321d61a741c6935684970de412590eb0d3a0e5c76d82491e424f149ab42dd871e499c793424b817a3c540118d2d1a56092c79282dd013205cc0bc82491e323c5c79092d7017e030476d823f1e3a07bc1718377140213d622d8f3085c702f478a80a90886039216ec0bd1e2a02a4070424b817a3c54054817f01c1092605e8f15015208dc119823504623cc478e8f251e3e155c80382010d922b820dad13d200d001e0038f21036a07f61198f1c836b02f478a827b0346001c790817f00de0154054802303fa1bd4389919f04120b8c2e68139846e3cc2003c0bd1e2a05fc03780550152008c09c8f17000e3cac0da8f1d04f607f4389919f05ba0b8c59383eb05de19a478c8f2f118604f486741b59a5634b409c8f17017e03042b280071e5601bc2b683ed05bd001e09c8f17018202fc0378023004234b4695824b1e3a15941bb83710ada110c1bc83ad017a3c540bf80a904b21b0c36490eb237606d434e82dd05c62c9c78c92d71db613d41048207000e092403044f58b9a0b7e1208f30849704e478b80bd1e2a05fc03780550152008c0d1827b03fa1bd4389919f0f860b74171824927461ac479786eb09ea43ac12c41fda2e647e407487a1200d04e605e8f1502fe02a409c813b096a15a405480bd1e2a05fc09c813b00de12d416f8f1d04f607f479781a300aa008c1258377088647ac6ea83ab1365092e2a7824b200e3cc4375938924b62c9c78c42df80de02f478a817f00aa0b7c6e186e504823cc42b6854f21f63cac2f285ab0ba115b605e8f1502fe02a4011802106ee110c230d1eb075b09e40f342df84823cc41f68568827302f478a817f00de015401186d10da61a6c1d680f11e3a04e486a90cd1e4e2c8c76d41398482008c3bd90c906de3b6c1bc935681e31b540da86f90da247e40d1827b0ed6076c12486b4817b02a401180b91e2e01b49d580f11e6208dc121823d04823c847928f1f1e3a4f1415c8057017a04e479490ff1e5e36dc79587ed07d6457209cc0f11e6208dc79082411e3a04e402b80b91e2e090c792823d1e3e0ae40d193c5275601b40548f2302063b6c23080ff00ca3c6434b869d0d3e0bcc9028711011e1ccc366870504c20b7c0c8820902760fa42f7413983de4f4205ec0f11e62090478e823d1e3e068c11b8f21278a090c79280b91e2e02f405d8d2d1a56153c5008f2903e24f6409c81dc81e303c4790823104663c7c78e87b70dce15b42a793db237115b63db80f11e4208cc78e805701723c5c9d5806d0ada492471e8f23272a3b6a3dbc0b91e2e03c479082351e4a08c478f82b90466) (ReplayFast.packedGroup 6 0x3cbc78b85210a1608248ad84b5002e1d94795413584823cc411c8f1f047e3c940cf80e71db64f141f883ed07e63ca47958f2f071e3c9c59186970d3e1c143ed82611e320bbc4618149026a4e8c78b419f81ce3b6c9e2837900de014c2d58f2b269a3c9c01880610d2e1a7c38285e504ba1f6c0ff8f231e3203fc78a817f0e660fc479491e907ee247a05ec2391e3e090479880f1278a039c76d81fb0bca02f478d8799033e16ac3808f2b0d364d345918f26817b03c41208f310bca039c76d81fb04723c7c9e28003034e02f493c8f2707162c8c34f81fd0e0a09740ff890c83fb039c76d81fb269a3c9c1c58946817b069c07880e71db607ec11c8f1f04823cc40018f2b0b5602f45918f27009e009c1878f29070a251a078c0f11e4104e61e6840081e307f40788557027103c60738edb049208dc79880e71db608041198f1d0ae608c478f80f1046a01bc8dc8f2523f245ac34b806501ce3b6c1c5838d1e4e3cb43c593970ff63cba100c1fd046e3cc40738edb04623c7c07891b922d61a5c1008f2907e20772100c0e71db61ff4073915483bb0e1434640e781ce089c79040e78402153c0ee8f2901ce3cc496b8f1900064f148a38f27048208f4121837d06123c7478f8f251ad207c403781a3237205d479687790dde334c3988f1506c6110c125420183ba3ca41008f1d0ab2039c79892d71e32089c79081f1228e3c9c11e824306fa3c7c7928d6905e63cb44988cd305c60bf2113c0e70271080607382de83bb039c79882371e424b5c78c8241047a090c78e8f1f1e4a07c40d191250a9e07748fc8701049e1e5c78d40e781ce153c2aa91251e51067e107825c81cf039c8a38d691e5a089c78e82011e3607b40cf420181ce3ca41f891471e4e0df418483610e5e08041138f1d052e09347908e3d1e2a09ec11a8f24852f077c80381f11e3e08c4790422785361fc40738f2907e2451c793837d06120d84398805925ae3c64113829709ea4b02113c2391e3e08cc8c78f21044e3c6c0fb820f119d0a6e0738f2907e2451c793837d06120d848cd80590b7a4b5c78c80030ae60c6c02081a7004e14dc14d8f15046608e40b98f211e3e4f149dc431b8b7a039c2b99147254608e48a3923f04664ea2073c00301ce0d9479081f103ee3c7478d8041034e009c187831b263d0d9607382331e3a0e5c9e140e786ca3c741d683651e3a0d9c0738f2e86cf179496b8f1906ce08fc792436787e619ac3ed85d50e561bf21b2d2d71e32039c797817706ce3c941da8f21278a17941b287da876b039c79783671e4a19ac96b8f1902ee0fcc1188f1f23721bac37786dd0de617542eb83970bc616ac2028f2b0a2228349d6436787e64b5c78c87e5046a3c82073c39701cd0d9602b80030e021bf48fc8bc303ba3984795819d1e360c5c020802685c7040c78a424ba76e03ca0f0c1ef278a1e4a0dacf1502fe3b3a078cedb278a3c840498237046608c47988f1d1e3e155c0f991b901e23ca41c2917c81e33b6c0518f1927763c549e28f2104663c7411a8f2504f607cc11b8f310aae08c478f91b922d61a5c37590eb0122070c0708443000a018c1bc838b22d23c9a074c38510dd02f611c8f1f0d3e1c1434b872b00a608cc120823f1e423cc479293c503f617941f68bc31e8a0b5c6b6409b82ee36ca007c513001d001e11b8f191db63c8412082431e3a1d4c79240038046000c79480071e2e026c1f783e9036a3cba04dc2e301363c740018f29017a3c5407880e903c23cc42ae800d1e4a08d411d8f211e3e07c48dc86ef0e6236f45c98f2b21963c9a074c2e301363c740018f29017a3c540548091278a3c841258237046203a47988f1f0d9215749a341e185c6026c78e80bd1e2a02a4121823d1e4a3c7c0bf827b198903c6171809b1e3a03c479780071e2e02f478a80a9098a3cac03881e106ca3cc41218f2502fe1aca1b2c1e1000e3c5c0788f2f098a3cac25a82e301363c740018f29017a3c542ae800d076a3c942d58c9483c30b8c0788f2f017a3c540548091278a3c841258237046203a47988f1f0d8647840f042e381363c740788f2f00063ca405e8f150886112479682e3278a3c8428e824b046e08c42848f311e3e1574803857703c10b8e0018f29017a3c542248f2d088603c479780071e2e0b8c0b9817f1e323c9428f8dbf0a120ba409e819a85c7026c78e80031e520b8c79282350476090c7908f1f1e6201bc0d1855d03e21de2171c0bd1e2a026c78e80a904f604ac0788f2f000e3c5c0118071036b3cac26283be813703c479780031e5202f478a8055047208fc11982411e3e3c947908f3100de05fc9e292c1013607841718f19036a110c22485090a3e3cb20dac2e31e324b5c76d81b50a9e02f478a805504663c849e282391e3e01bc11f8f2502fe467c8cd800306ca3ca2171c0f11e5e08e478f82411e6201bc1198f21278a02f478a8055047e3c940bf92c10136078439986d701520bcc1718d5e836b03c479782391e3e0904798806f04663c849e280bd1e2a015411f8f2502fe4b0404d81e10e661b5c0548021036a3c64179846105c705fc221846d0a1107860038f1700063ca425a84c50ebe3caa0dac2391e3e01bc1198f21278a02f478a8055047e3c940bf92c10136090479880f11e5e001c78b80031e5206d422184491e5a147c64d85091e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc229910e8e5f14c473682411e1512ee55d859311d901de47684bb157a1cbc559921d14c601dc2cf8aba8e5f01dc55d858711d91c4e76880f28e23453c68646f989ba2fa225dc077089d11f61608a34889f2aec2ce88ec80ef113c03b8abc889f12bc388407793ce01dc32583fb14c6063c227407780ee0fec5318e4d0b122aca227c59515551036251852880ef0fe4538872f14fa0fec53183250e262af403b8a970a0213fc55f902b151901de03b826507f229c41fd8a630e5e29f4192847d0e262af437c84e51c0a1d1485d840d157e47dc759440d80ee099437c83c58bba17b203bc3f914e21cbc53e83fb14c60c9423e851d0e262af427285e30fe6269439a86690a02140c2ee8a97151a103470286270e961d14886870f0eba1d3c1ae83cb078a12ec2278ab300ee05e462f8ddb069a42a239aca63157a16541668aab031e216a397c61f0df21cbc28c90f11d56143a397c51d081e33044f3447d87f6298c3898abd08fa120c546872b94fa44744f347138a3a1c4634a8ab307f6298c2c688ec8df316d437ad23d13491bce8a3811e8ddf1bbc67385c919d51bbe2e085c519c51bae6748cef0b7e33b2373c4df08711b9603792088dbb149c1ff46d59732360a150d14d05411b4e17690808d6b40ec15c90428d670af44e246b181ce15c2347c1cd03a216d4929468da22e0ac21cec39d069917be15e891e8baf0af448c45d5a5f62b022e9cac3057a2e722e8cb53057a29922e6c173031915de0b982b684e7185413982710adb388474e401787da005a2b2c073042637f22aec9e906dd13de0b9881889eb297c236ca550656295a180c2a90601118624387550e6a457c36d835f0132024c0c6445d87de144c222835f18c2121a22dc7290d320d7c049805e876b0b4416c8bb2875b07e429e80631d260cc21b9c3eb0a2613da1b3c38923be284c63c4365815a1ae21b0c37f06c10d8e1f58d8686c32dcc915431b8b6a3aaa17bc0b302810b8e022808885bf27a41b941878936061a16ecacf15c90b6e37f8cd685af0b5c2bd858512850b5e4a2859112f10a6e9c983f10d1d0a5e01b809f029a35c409b425d8b6a2c6212cd02703e63bd2127c4b10c7a194a126cb791535092e14281e3047e4cf49938d5c84930dac73642278b7608ba104cc8d09d632d2100c26905fd07f67888f130cd63c1a0f0c5b50b7610020efc243012d07761d4929726cd076e5598583157506d62498d148363181c3048cfa833f11c4660413b8b2e2582078c2bf145d039e30a8607053d02fe053919e817b0f4c0458029803e0ee200bc30b1af9003e1e9808c801309ec0ed40078a3e326a002c47b09022ef2001c007000a3ca407880171e3a039c76d81ef278a014c001823d1e3e01bc004919f1dce1a6c2a78b2321aa3c9a004c003000a3ca41218f25047a3c7c0738edb01e2005c78e81ef001e05d405e83791e321ac441192be800700240018f2b00e23cc40028f29000e03c400b8f1d01ce3b6c0f793c500a617942ab845b1e4a003c6ed8bc30eee0b5437e8f44801f3c940bf818302ea3c547978f1910f2117c8708521001b1ab428640099e620014794800701e2005c78e80e71db607bc9e2837903c24f34380878f0bca155c22d8f450baa0b5c79240039e62001c0028f2901e2005c78e80e71db607bc9e280091e4a000c9828d3d06f206d44e3845f03063cba001c017000a3ca40788f3100123c940038f1d01ce3b6c9e2854f00060de49e6939921f5000e00b80051e5203c41238f31001209147928317000e3c749e280031a5a34ac34290ef0886003478a845d08be06c433e80270052002479280051e521a1400380f1278a005c78e8443001a3c5422f8f2f0cd6060c0738edb03de014c3e9883c80130014794800701ce3b6c07880171e3a07bc22d4007800a3ca407880171e3a039c76d81ef278a001c0da8f2504763c7c004800f1e624354793803100ba1a5c8b585572371003e0028f2900123cc41f68f2b01e2005c78e93c501ce3b6c0f78007036a3c9411d8f1f0a9e1dec8dc868522d61a5c16e400981e2005c78e93c501ce3b6c0f78007036a077a003c099000a3ca40738edb01e2005c78e93c500064ec4079845708be3cb479783f31e620e3412181e11e4a1b6c79180ff001e3c62002c00300120264002800708864ec40794009802e3c742ac80e71db603c40f793c503b9001e00483e907de3cac0038f2e801303c400b8f1d01ce3b6c0f793c50ab202fa003c0e71db6001c1bc837f27824e9a003c0f1002e3c740738edb03de4f143e68f31047a156478f91b90dde45ac398869706c600248a4400581e2005c78e80e71db63c54791819f0a9e04ec7988385000e07f400281df84863c92002c1ef04f6077c375916b21d61a5c12c8005229107f622481191e5904ee0cf854f01ce3b6c07880171e3a3c540f793c50f9a0fc409d837907063b9c221844b1e5a3c7c797851d080a143411d86ac833f03c400b8f1d01ce3b6c0f793c500a6067c798855d07e21fc4443419f81e2005c78e80e71db607bc9e28559070a08f478f93af237104d61fb83b8817b05fc78a80f1278a09e417b401781e2039c76d80bd03f6090479885e504823cc411c8f1f047e3c940cf8379278a039c76d8135279201bc9e280e71db6014c90287270e561ccc9de85d3030605ec78c866905b6) (ReplayFast.packedGroup 6 0x2fd2499c9350b7e24ca493cffb1fd63ebc7f18fd51eea0bcc2138bc1124e2f1a2e9c6eb173a26242e985c91c1126262ce85c50b7e26225cecb85171f16746654b85971e0af455a4a3f947e4c7a4e5c9cb1fda0fac7f849cb87de0fa47fb41b3873e451c0d3839703663b1498f41b3a28e069c5c19147072e2e141fd83f7034e08cc8c78239047e0904286824f0bc60de402081cb03a24c7c2dc89cb205e08ac13986130a6628fc57f8bbd077204540878ed7018604a45ce8fa31f3e3e9c7d78fad1f52155433581b2973b2f145eb8b9d1f7a3f047e18fc91f8a155405380590cd6376a5ebc17502ee3f825e2cff31ff63f547f18ffd088a144c1798bcc973b2e747f78fcd1fba3fc428982f30cd62f8a5cec06f00b22e745e28bd71fa63fa414dc0a705352f5e3358c5d1fbe3f6c2138f70973b01640378b9d0b56029c14d8fe4978b32ac66a8ced1972330a5c2cb85231e08fc1208e54977b034421e4bb3884e00e41984b9d9f7a3f542d58fce883f196c30c841d883e10740134b93a28e2e160d38b8380820744298931e96f33f547e6875b1f952b0e1798fde951f2a3c8158ac296e72f141618a7e96af08f41154b2788ee12044b04b1980de01c48304b0d816e289c0e84b0b816e360a0efc1df00e92b9629785bf1ca12b6e121867a8a97360c9c1854a855b0ab431e8e0087cb0f945c24883808e0742426c84d0586220a56ac2c1057a217a568c35d1d752afe55f817902e605fc8014abf957e05c40bd8fa2957f3e6c7cc4abd888e1daa000c0a500024b0a55dc0a503f63a145914aa7954e13bc5434ab3a4a23332555c4e909ce3072550d0b7217a471254dd03303da41124f0c4830902278254bc2cb059247ba20bc41708d12a360018f8b04263e324b3c4492455059e0b3816f09ae051a483d0ed0ed523fe01680a300b923ee1f7837f12cd1bbe47f8907090223ea375c6ef0dd5259e45a803112cd29f63f992d3245529c62dc89cb0e923882532c445088e3f72531c60b0c2a15c2526c0850b764a1a3e6c03522ee46b20dac40f036a124c3e680d1061e10e251acb6916ad287650e8a610b4223aa415c8990b1620aa493c58b124d288e1588120943b162c8084a0d92b608ba4e5c9cb0a892806011801f01b9279e4f385970b422ea24f3d259125d272e67081c90a99271e3a492a8938b271436d431da1fa0c7423549c5a2e61daa4d9ceed02063eaa4d2d1012705204e04e881292f3103c6ab41c382fe070a441c2cb11051f561798fda831306243ea48fd97060aec5f248ed8732435476248cf95aa2b6a43dcdc9057a0b2c43d40bb817603ca443c6150c1608e411e8570827f04fc267485b8c52188c585483b8dfe331a068c0d101b2009a3b7c1710edd1d3e942874e830f19140c3482382e223f21b3c03106cd2066316922e8ffb01bc9bc47fb814a4d5a3fac19926551e6630987988fe70fa475747ed872a1b7216fc5ff05bd093e156824e87c314641f0473f841a288a04ad163012915462a8873e8fcb027499a47d384d24b223e6c49326e11f0e32292b88f83111491a47b78296482a3cbc64b0f2d0e962da83a48f67057c17147b182aa0bda3d5c40f1bb91e8632c86050c1a17842ba865b21f644ba097c12f0bd91e6620e91bc8f2f188c3fa479384e249823c7c59523c91e2e1878319087d1dfe6088c2709d6307a3bcc38f07fd1dde72b90d100fd1dce02591268edf027c911476b82f24d3a095c1e704f204aa3b2c21326a11d7e1ca90fd062e0dbc4e583fe8eb70df49c942df8c0e185430682de8ce70c3c339474f8a9215141128b408e6b08fc35646f58d1e08ba28ac4a71a3101de03b920c88fb13ac73d444f895234dc7ab41db8b6a27ba0c4cd79031101de0ed8077089e2af203bc6f5151a11f455f8077154213ac0ed8abb0e6a1d6a23ec515157a18dc6a084b114c601dc0ed847d06f20ff223ec515157a186c32c847d10b6138c3b246f58eee145622781db8dea076c65f819313cd076e4f381db151a01dc37a85b51542145454b865b09ae199c2fd874f09ca13ac7c18abe8e9f01dc37a85b525662af418d8a7d03b61d3c546451583b62a343af80771542139c28a81db151a01dc55082cf0ebe1bd43b9876f0f5642ec9108abf05ce28740c98e89216e1daa0edc1db0ef2298a395c4e91cf5076e03b8aa104a22af40ed84810e551dee2da82690d1e0e920edc251157a01dc37a85b515421dec55589e7205e0fdc53885dd157e076c31184bb09d22a5c32d831b263a135c53e91e9269a199c120832b1d52176c719855915651dee1288abd00ee1bd42da8aa10c3a40bc2ee8abf0c4612ec2748a970cb6199c26b89e68ef31ddc2d088ec8eef1f4455e476b855e2af2397c6390e5d1d9687286f483b7139455f862303b51d7e03b8aa108f611e455e875ba556298a39ac07715420abc39a87c1218237ec559473580ee2a8423c877e83b71cd40ed474f954211cc8858f4c8e6b01dc76641db951a076c88b8abd0e6a01dc550848514c6120453e9117157a23b43a7858b15651d3e88b8abd2052165c55547358e6a293455f87b905a628d239ac1db00ee2a8455f86f50977369481741db951a12ec5558735157a076c39a8abd0c8a1d3c3a9c53118e639b23a7cabb06d646ba39acabb157e1cd455991a70f821c943d88077154211c428a47358c76)) (q (ReplayFast.packedGroup 6 0x2e1c55645178b3a192c48c82bd0ab50b9e1738516928b0b0c4974899858e0b2c524489597ca0b1c458480b8cca10e220cc41925b51c46349930e8d7b12344bc46938d26297c2cb86bc8d272de45a645ad8efe13a42778c128aa70214271816a8973065c38843b589722b7c25c83b5165512e651a82d116d22bf21a8c351101509be25c86930aa612e4137865903b616b2321c58b1865145e32182a90a2d22062708d310876105498648699e723ec410a8fbe90970af4486478781e6048a3c1ca5d183e225488d471b91360b2c53347158b6a30ba2f5c4af1cfd140688a8881059628f2137c26f0a0113d653082cb113109be2a984f504de0abc0c992dc84df09bc25c855309ea135c32c90b3174113d625c85ad09ea154c38a871a89eb13d4280c5ad097113d6431826f09ea19042828f8289eb12e4349826f0aa6218c25c8501180212cc26b834d0b6a43c475882bd09e9140626b850121e217ac3a5c2e9244d19de32186768a0314042fd86768e371a4c25c45538aa64ab4147455389721c6c2a984b905764b123a1c5bb21e11c6e15d8bae8aa72e7425ccad3169a2de45aa426f8be209bc2a987150b5a09bc2a984b90e2b19647bb85fb04ca389411e823b0cf1154e2a985f18d2617c235ec2bd11b91a4e15f82bd132917c64db82c91449154e147861b04de19647bb85530b5b0af442545538cb2186c7bb84b990d20b2c512426f84de4ab45a18ba904de483c25c8ba50e96383225ccb490e962d42137ca550e361e0c25c826f05d21ab2137c5ad04de30942be8c2284df16b41378c0d0afa301a137c40b0b5e311461f852d0be216f42a99197205e2bec4f5826f21b21a4a2f8c52d0752394497384e50f0e17c457d826f0c661d0a2d7c5970afa25122d6cc21180a30d42d68c330bb2278a2d6c3a9081630e429786250b5a16f48cb8af704de1af438a85af03fe27222d6c3a91ca216b427287870be21d0c1378af693c70afc4e4d02f13c512e63c18ba50f061c6c52b8ba308162d1472684e505762eb41d484b90ec630bc38a85b50d2627225a2c2bb176215f45d54a57973a1e0e38d8b4d168a2d245aa832b08162d441d4857d169e1764726878309ca381488884b88e3729545e0871b051e2f145e9874b14ae2f023a5c3a90656102c73f84711c0a1d2c3a287150eba4b9c90f84b897a72f045e3c2bd00ed2f1652f8bc1969a2d4c2c9890c95a74ab44314783968a2b4c23b8783168d295e15e8a5697430afc15d89c896872e845a14ba585762e925d4cba31689262e4c58b4c97430aec5d04ba385762e8a5cec2bb175129565a182bd14a92e4e5a68a5f857a297a5c2c4b718212e0e6068bff18712de62cb890c866f0cdc3734b6386120cb20f4c1e91a092ca6044877a9633134c6914ac3896a04da542c5b913dd29be1f4918886630cc47f04a3f83e641024fdc09100bd27d6883876a936705dc0c6485786623f7a41fc83f10ae2682378c6f11366336c2cc8c3e936716342c08c388de3252c4be857f1309182e30a860b0aea0904378498b857e278a4c4c5b71a9125ee27084409267181c30484a519f5249e29a81a70a8d22fe4fa89fb08ee27da3a7c03f00d1173e9d283fe85370a6c6e9441f89ea29e41928a6e85373d240a8814b1e810a565428aa715290a3e14792e5230230dc2d0897a851f0a3c624935913150a3e8bf91810b26252a0d9d37b0d0906be1078f5080df0104037806881cb0a54077841f271d00467b080111f0101be037810f0366037c8a381a71726463c11f8a3e81c322fc45584ef114d01be0d980df228e069c5c9918f047e01bc08d8a3e80df2e4c8c78241047e395403781a7172609048c7804103a208cc12781cb0b7217b42e9406f81c201bc49381a7172609048c7804103a214ec13c823f046606cc06f914706f2173c1278a3f022a06bc98f86130c1a338421e828f0152030c0728f8f20e241d4213844918f503960728f912136429480c842705e6029c3a78bc681cb112407286c30d961b1c398922b0536425480a82f3014e2f4c3a7c00516c50a6e18487c117663e547cb84c5238505fe324846b1d8a183c30b85be80df0384037412b8b162e12070c397034e08cc11c804103a2072c2dc822b0366037c8a38ec50e9d01be0d38b93048208e48c7804103a209e411f82330366037c8a385cf049e28fc08a931f0c1a14cc670828f0152038483d90a120ca42bc80f817f00de029c179812b16c60fbc288850d2169038611f823900aa0de42e983f707f60ee42868b1901c242b483c909f214e40740bf829a81c306041f9812b01c21b2c3988933014e41cc3ad906e9267405c3ad9012924f2e4c8c7823f046647ea42dc62710b5202e581843e8fab0b6459e45bf90162ca2198c3310896111c84b4331a132112484f41b3a28e069c0d98b83034e01048c780eb03a2338498f41b3a28e069c5c9918f047e06cc0878a3e83672e4c8c7824f034e090411f82330366451c51f81150552046c98f8613087a249c2df83311eda3dc41798f688663016c8a381b31726069c119918f049e01040e8823f147e0aa408d931f0c2610f41208115124e16fc29d83310bca24cc4c484270faa3e924c4cac3136524ce63f91bf190d0cc61bc8fd11f96109c01c83971f9a2de418487290d8e0cc22dfc5bf17de24c42ce8bec8b7f24cc2c58bf90b7e) (q (ReplayFast.packedGroup 6 0x192436a926d128503ae2d888ed0a99030e061800d05ca1bcc072895514e203ac3cb864d0f5e1c9419181ad114a23cc9168a82835b19343d492332206219c52182bb1455050e119822881d703ac324849b08360e3c23540c381ca00344aa8a7101d6008c00d82e50de60fdc13985b10a8a184c30381ad077213cc3118873018609140a182a6848b022450a41438486050c286824490e7044c0878e468c4700342d885450c263794272887289e7188c31284f305862ae2439d29910e5257e4a18aff00de1a2c132916092ab0b9441c4953866a0d142d8861d01de126c47686d50a82392c7be839b232a433c08f48ed81de16c44768546928703bc6f2849b1186047a479cc6f0b162552452cc630b16254a3b6c1fd0eda162c15e8a7a85cb0aa417248a198ba257a448cc830b16257a172c2e512851bce00685310de51e0e493838f1cd91db65af847b16c11bce32385db03ca15c22dfd30114850e4e1c9806f1cd900160028bcd08ee2efa151c0eb0c8e0a8c037812304222c322a5c8a5114113ce44882cb14a51086165882e8693480c11540e581ca0ffa150ca690a8a184c29a8bbc850b246c160882e838f15342a3834b19c106b630a86070541039e2738cd081cb039c8a3864b001a063c0738349035a13cc154833901ca03ac0e3802681cb192c006818f01ca0a142d8878301ce0d240d684f308420aa4259819b023d1086585842089e706b4154800d01ce0ce41a4864b050a16c43c184b301ca063c2a38cf90c2603ac210819b0de510862df92e90f2e03140878dbb0c96300489487a924660c8c25983cd172a141c2178c5d165a4a643b641ad801a039c19c834926360a1432585b10f0612cc0c784210a8206b427980eb0a96451c32584b30336049a279c19b00d20492210c54719f2181c07582a0835b039c8a3864b001a063c073834906720b7c92582850b621e0c25986d511e62bc40e5892717320394600861d04f2193c0d6860905de16fc191864b180212cc2f183cd172a143c1338eff09e616b462e85890b8644144b241ad835a446421048f389fa048a16fd02f04860802073c0e5050a00342d8854505be181c30a864b0f063004259818f01ce3384075806905420aa45bb850081cf00349b2864b031e072441c85b10a8a0aa447982e501cd23ce11f823305fd1e0e53483471312151429a80d0838f071c41c476d8f06300a142c0e5001a192c142818f0a0216842c488f3105d170e2d0858912e516fe97f932e850b0a141a48339055203bc98d8d1f047e44ca142c2a90b62151430a931881cb192c006818f0b62489495085bf14ae013c298864701ca29a4939931b03c61ac40138b0301a2454c2e140e5809e14c4323861d24760d3c18984b318020c3c736806f0c9e289c3b680e5050a048a52bc00d244a0ce42df86470a6249cc950864b068e30042598a568b7f191c0068531244a4a8402785b10c3a03bc2df8a69081e124c72592ba8b7f00342df92252542013c1a781e50f8516fe30e9225254214c402783392636092c1e6914707be01442df8a5f84864f4a125c0ef0c8e344412582a694af01bc32783db1bd1289615d82c314612766161924686670ccc98849cf89a2199a4d5c93106030b0c475400d860200344ccc999271a162c47e49998afa165c66548f3858e24c23c7c78f0c8613ac479478fa5a213ac3c7483f890220fc98949598afa165c968848112b1265e5f2858b125d073e012801f039d250e13382fe907f162c4ab4831906220fa321c64312e123ce4b1858b193d0c06172830091832acc659483f92fe162c66e48318afa165c4c3478f8c9615f499946438b1633222d7c78f0b5e1e3c3218942801b0034172800d06030aa428b8201060220fc2cb843b88760af416488c48877236415f88c0812b248c15e88f280a33b6404a400d8a2e20c400680510bb6129c32381e5046a15c448f843a80a3145c2ed8831001a191c0f285710ae6298c0288613054e03e4729838f08791ac630f8b03167d014632386b0801b145c4188051030e0fec52a800c910f34a43de484996fa2892028c1e500a11a2e345829e827704ec0fe859704e34b7c63641fd92a611ec4aa40518a2e176c28b8647106201442b885730a720e5c11d823514ae07f2122c4c9046a247a028c51700a2176c2b940519062145c1cb805104e2298c44385e70bd2278c0fec1cd17aa26d494840519062145c1fb864723d20e3c1ca83971c9a0fec0c3829f054e03ac07f80f90bb615c4309853922ea297c0fe8265039a01440469303135626d439f8849132e273c4ec8c93133107f62f18245041608340fe8a3a94bf04ec52f8265117f1cfc45f4a5f923e13240a38169110904ee90a8477090204ea52bc5b513c52956175850c83fb07f47ae8abb233128f62da822e944b219c5124a359272165c5f54a2591b6165c52449eb963620e221dc5390c2614dc068843a853b191c939829d08260c3c6ab49e38452220c115483193ce0aec161883093930b1c16185010b4220924dbc5970b424bc24cad3690875247e33285ec887f1dcc21f4831944a1654518458f90620b0448f45178a2e192c2ad85970b1e17ba0c3c0ef030e0dac30981e505390bf617281e5132a0bf23c9c65b095a187c2088e191a8a1e4c19980d0932b191c11a82370d6125e615484b89233078c14e45178a2e) (ReplayFast.packedGroup 6 0x317c31f85d90d5a1cd411d85710ae608d429b836b0276394c864864b0562073499d904b1e0a41ac81b8000868b109406c843f091a16c491292a1068a072c4938249117d10fe21280d9001a12342d8922525420d140e58927087e16f44da852f0e7e28ec5508992884b15242d884248b1317a491845498876165c14ec29d14620afc4d0452f931e2b1c15f89ac8a2b26d439f8a0f132512364da873f0876165c4d0445987ee036221fc5b10a623df42b942d1801a233c22c8597146a10fc168890888b3003447a8597119d10fe49185971715108616682c113210926322824884e7189c3148b0481b3036434580d9143a09cc06c864b08421384297442188b2036450e80d90d1609cc210864b0a2a37840c7427381b21a2c13980d9091a152450e843f18ed152606c864b09ba14be07785ae887f0364325851501de135c2a18af30b16036421f8947127e14bc67a4543857a2d3a22cc0d908b1127e11e848f869208a2246c27301b21232139c0d90d1603643258273091e1374077851484e709cc06c849f18ee036432585150c3a063c32c8f531eee135c2c485a10b8626044a7929d12d5145606c85ae893f0364247ca1d084303642d08589084103be7a9818e8187030c077448d943a1166165882a887f003447c858b15f105fe2dd89f280cf019c4d382bf146d036606c928d087e05fc15e8b52887f16842cd85ee854709d41a740d9854603643258c5f031e10fc2d08500887f272446d836d859620a21abc8f50cdd0a262f6823305110a8e19c827285134cfc2b940d981b2192c14782a306720a244f343398bb640ba151c5950d250a7615e82c91379036614e80d90b2e262a06cc0d911b90a762d08595119a0b244744289936e4e2a0d8c3392509050e11c8142835706c40f1400d801a0b9c0d58289053a0aec46c859d146d0a7646d859d149d0a26161930683cb26d439f81e513250a16023804b02dd092e2988e6d061e49ca0f2c2c5057623142ce89c283c74a2c3d741b5904a167442e41b185861e5c2ce858b17d906ae006818785d64dca0bfc59d109504ae9818af081df268c15f8a3281870b2415e89be80cf0b24991400d8186003409580ef02fe019c3458fff0682127c3ec85490362185c2098e4700de03dc9c84067801a030c077812b02fe019a06cc2c9118d019e251853109b2061c2db81ab0f2614541a087d901b2019c30b8b030742078c08584590d1106ae2dc853109b21ac414e8543240e11020c3cf5f14d207920bfc4d9001a1874247840f091a1eac345937d1aae14c419d8e4b167e396403a8a5f036903be09580c3050a03bc2c5859d156a0b2c45b8979258d03be142859d0256030c00680ef0b7205fc4d38357251d05fe00680ef0b720a140958357018616744ea40ef81de003429882850b3a030c2a2832302fe2a3c53f417f801a3b24142859d018603bc657812b02fe12b437982a9030e06ac15491c68357030c23b82c317a1061e00685310a8a3b2402783350c8e0e4c2ce861d0c9e2cfc20391c70c9a1ea49198d4a82ff0a1400685310a8a0c8c2ce80c301de16846058c192056312a077c2850b4204ac006818701de16e41ab8a4081df03bc24b81870a62191c30e8ec90a8a013c0d5874902fe0db498d802704960a8c144829f848615c2142c0c3053e1ebc21f80c3053e04ac4bc828486af0aa41ab429f801a1c9414f42fd91c20af4488429f85fa003471a8647053d1bce09584ad001a38d419a804f263614c437987490546271a379ce35009e191c3c181ca85fb030c94682fd05521bca0d5c5310a8a013c323914b0356072c49393d324e6090c86f475384422db214fc38f0ea5078e32381e327a6090c14f42fd8256030c94682fd0de70b0c37942fd83320bf2379c6f30b3624d221fc2c30f2d04ae061843f02561db23d7c8eb0b0623ba2a4c5490a9a184c4054797926a160c498476d818610fc2c7858319951c962dc843a8b1f17bc47742858b1e160c142412b8b3a04aa345c68b0c96460c4a4858b18791a2e2d0859b0b12260a1b4cc670b3a07f659381fc80cf14c42a4864700ce01bc736857106d2090c98d868a8d6314c43238547254619741a5833b24ea1ac2379c9250b3a2eba0f2c5310c8e0794939443f801a030c20291b50805030e06183fb0de5071e00d834b038e29a430e85450c261834303843e8de7030c139864b001a063c1fc85b10de617b4392920316ad1c96506854c8de7099413944f385520b7a139c43b0b4217c2069c0d326c50396240847718a9030e06180e5001a09cc172c34124ed09ce13982e501861bcc00680e507ee13cc5388023266e28ec0e9876d057a1c9448b858b16f51c963b687970e491db63cb864d0f4e42ec03b829519221ee4921920105a628ca392c2bd0c9a1e9c85d82c323ae2f2c9218b388c9324b416188e684e7030c00680e507ee1924077849b04e61bcc17284f3887626d460d427394e2008c99b8272854333442c589768187039400685b1018603ae1a084a70541030e37980c301d6074e3b6848108ee325c2c5896081d7030c23886f3001a039430e864901de03ac0e98345066a1504725895314e209ce20d92ba83a7003407283f70de60b94061847101d616c413980ef0c9218742a286130c1a14cc87483b909e629c40e4824512be437c059824303a6188e132891e89e7)))) (q (q (ReplayFast.packedGroup 6 0x422c2ac904e8b4713bc338434b9876311a06dc34b01b62c622d0d175167d165e0fa83728b170aec50c45898d0e08ba2c1c5f3085915963438ef88ac716e4831447b98a211ec627454b87f603ba1a4c34914ea11ec53b454985862092297c2c310b113ee7b192da890307bc9614459858e0b0c4224295813a0a5220ec5af0de1106e04e8764852733e40d8c533036102ee14980ba875b468c00d91530cbe196c01e803f26190dce029883c86c300bc1d64295806e25b2124c17d254d091e1c29342841300c41b041e5848e15920f1c17706e5074e05393bc836b0fbc27d41ab9dca3e12075ca0713ba278424289f681b3152c240847b113d020e2da934a80cf007c041804d250d0006000806703c60af487c8583171d019e000800d01b2019c22c80c3227203ac2dc8531138e06d40f28369236a38d419a9337064606ac0e9820914fe0af45b241ab801a036422c80eb00ce030c2dc8531138e06d40f291b51c6a0cd499b8323227216740d582fc83cb033c20d41ab83ca0af448e8917121e244c0d5891483cb238c03b88e711be23940d5c3a924c9019e000843b0b3a019a075c45900020364006864b03ca16e407581b5035614c48da80c31c6a271c1918335266e033c14a836904922dcc0e98208852b12b40ca84dd083909260d5859d1c6a0c8c006864906d2092442d864d25321ea445082952466440c161892883cb00040f242098d22082228bc9d924aa491a25dc42124ed123654482c3179d11660008516887f10fc8ec8a4e887f0aec6fa4429944a2cdc15e8a488843035c8a387f4883b288c4368168883712b426e81950a520fd4336816910da047c64c8d2726d50f16110808a836b106c00081b505820f142ce88d888370b2c15e83c50b3a209a1e2c00110f50d5e2108835057e211a1a4c48108ee2a1a19cc82505822362168c2cb057a21d2144c4d91b9e177c638823f008215cc309933f0fb1092630e86590c7e14c47be856f0c1639b485c85628413323c21441d38c4e18a458340d3a3820b2c8fe40c386d614c49528248800b226491488888003074c00280c30b6a03641fb8001063640bc4f783bb225d000600080d9000a074c069899883a7030c06c83f703a606b6134902f047a06b20e9c0d9000a030c2da80eb1091000606c80c3000a000427081d30c1e439a0e9c5b513e101062b98e530ae24cfc975400181b20fdc00280c30b6a3d7c0008269205e0ce400e8b288003030c132800d01861c5417680050b6a03647af82d10c960ac41fb854f06f2074c90190670b6a08342f1848f0d1e08e40208eff0001074e00680c30e2a0bb400285b501b23d7c168864b0562419c1fb854f0bc60de481881f720ce0834247822f04722bfc000c0012085001622c80048277322c4604005800a030c1a480d907f60014061813b14e2008c99b83b9001a192c158828904120d5c23881d3083603b42ee852e86af0034061874903ce0a842f485bd01b2192c00682b12316090c1ab858b1dfe14dc1cf908086af19343d390bb06ae28ea104c0c304ca0822144c48d0c3a0fec2da83790a9e14c49128f7d228e0e6430590b90c32191414485e90ac63bfc0fe9089211a3c148358a6f20950a262da828882770014061813b069340bc0c98345848632fa09dc13b1331082606185b50bd904ee325800d056203641fd80c30e2a08242f48345027608cc7298624868b0dac2c44339847a278a104c0d90186176c104400180023c0a104c3fb0b6a082409d836b0bb108262f185b507f6003432582b10672082438a820d05a20bb431290671e060e6455d907c8673083411482391ca615cc7c2836b267e0e5c0fe8344860347545254245857a0b0c59c4209872e01bc2b941ad8b6a0d243e9400581860a8412280c301b20c0419c800501b20fec0e98861001a216c06c80c307f619343d390bb0c960ac41768a7100460ddc3a481e7003606b485f867126c216f42728209083a099448f83f720b906b600685370b1623d2002c0d907f60c0406c80c3001a0ce41229225064606b45be8004835b216c0d68884867329c400d85b504d240bc1fb808916ad0c06006824510b6030c06c833910620fec0e9878f060212ec21f4339867221221a2d06b210a2aec78243398672030a122c0c3048a0a862da82650789091606c83fb001a036406185b5068a29c400d82450b42192c15880ed09361d240f380a90a76110c2f1837905da09940cd8a23024a36ec55f82a11fae410c83380e303e21b2489293610dc2168a150c00d05da14dc2c588f512720a84635453795ae2baa122c249236a09121a2c0c301b200342d085ef231620c41fd83018a9200341a2864d0f4e42ec89183010b1615f429b89008603152444a85970601189600682d10da517be1b585b504ca176c2ecd1ed0ae614e42e1c23913c516862da8269205e0fdc24f42739ef23d0c7a5900084e3485413841c78c4a09ca069c5b109c241641a081c70c26034c670452f8a1614ba104c20909d243d22cdc40b1ba116568f4934d074115264cb857d0b2e24c229bc2d5238a17242ab929500ed0a861508481112114be87490d71d3912363068211228e3a721a2c9590c9620fc21f40c3868a10ec2c580c2887f4b443214425a23a035c25390e7082a1e1a1a2c34501b240a42a4434581b20fec212854f0bc603641bc800d068a) (q (ReplayFast.packedGroup 6 0x40343ab904b0782108c7dc838108920c34137845d14fa413425a850a913f1dac80447b18eae38b43d8889b87ba27ca44cc383089204b609687e48f63412c82286e71a8a103c11687b101ea41348048fb9088e241c3e04757878210d482281111df2108c086900d07161d5a44ac3790782108c0188c790d321b1c196830b23ce41223abc0a3112a00c402f86970d32277c3638b63065a411c183801506de110c22b87571f7122560188379072a017c82386990d8e2d8a448c20d1113084c10b903b20a6408a443c109201922165788fb8910338ac716866690af02bc07b8fb8906f053425a882b85ee4022413c69b0fc91f760a888d31b391f0e0b987a1820a3ee23bdcef90dcb0e1482346d387164112355d13f20111a966a790088ceb05dc0ba8173209a410c7dc84550ce91a0642280fb1f71193e26289ec8c5311547dc454b89ba152a2c1c5dd0cf10ece23a8e8e852720dc0b6c60d1e1a16e42a2833f07be01a41e6805180a201d209ec3b309d9009e0d880270362021427185b90c3a033c0b6813d05261b4c865807524d115e677186668abf14fc38c858289e3358c5d343b7832e13741d282850ef50cc619888568643111419043b589d639e440c432186f61f0439686cf09150bee26283b685e31aa416487dc85730c2c1e1836325aa01f20ffc827155d075e25a850683ab20ac4d441bda6be07540de925f135107564be81bd1415068e90b8f468267007c03481d50266068c03a8ed9048619742f641a3803e008c01283a303ad04ce00f8069042204cc3d081d5003e01a4011802503463b6435581d796961a941be85ca8347007c034813309f21a0402b86590b8e075c03a861105da08ec17c83ed0abe13c427691dd034616ac8a583b3041a1b920ebc68109f2196c306860521f615e43274133803e01a432d8023004a08e4119823f0abe171c17880750482478c1d18b4b228a0eec34086a50b960bec1e0805907e230540bd81330641075600f806903aa174430686050cb2075c3d086810ae246120ebc2330b8e09042f2868083ab007c0348211003e01a431484f903ae24340ea888083af007c034862909f2196c30686050cb21f0c46882311db21aac178855f21f61a941da82b90aea156413481d703fe27923e1c01f00d2196432e85ed0b8e07c447c894d05b2090c17846298cba498a0eac60d0c0a07540f887c30aea18a42e34881959224340ec8b4e90fb14c431c927304820dbc8d54875855e0b7a439ca59057a2d1a433c4a90d291bc62f9805e81b3036437846ff8dfe314a432c3ef048d210e42181fb03e640fa421cf0103e23bea0ddc1bb130a252c4198ad112d106ee13988651086217c453889b117206ec1ae81d920490c7e1dc8311063e3a7242ece9d0a660ee2344c05900e20fa48cf464f8bca155c0f8898287270e4c71a441589c234c4970897b082a1a2209dc64f0276329242dc2ed00e920de30e883690b3035c9b742259682089486d4849808e480c3ce8e74848f0294123484788be21b2422c9df22be112c1f78ef72259193e09d864e879f0f3c979433194ca0cc241fc8f5262d20f632c82ed00ea0e8c178878f0d49191e00d8646907734dc21e48378b6e430a3a4d04707de4132149c23b046a08aa013c749004e072414948359402391a068c0d10a6a49ba068c1b101a226223bfc77f106520c64c6858119d120ae4fc80c7108520a61948a6a904f2b042bd8ab6904b2b5451c82cb10f90afe35989a9057e28e2359c2c90d65204e44388188c6310243188dec90171a148b483e68feb2fe41618ac088f72a945c68a8081cb039423d433386664a6a180c4a701ae2202122c24506011fbe08c8113106d06a60d48b808e97098c3a5442d804a310a0ccc199197d104e195842c81e326ec078433788260cda3ecc933226901069778040833f067c600447d8c5a11f21b0c38b06c10a5e0b882968f2705ac90c816e85a30b445f9433986720b2c3c947d394660b0442c47b984860c0a3d7c01d03cd1eae32d8411167d1ea632c8a848f4f138492240f181e2267a3cbc5b91d911e4e15e882686af2a5c1ab474d8e9a204a3c7c2dd076a0d7429b4783820e44ea12cc25903f207b477e477f8b2622f23b6c3710c991d965bf8b6708e62dba39fc95d18fa164c64343c5808e0f1239ac2e918e11c964908b9b0b262e2237fc6ff18b11c568f98c7c8c6b18d45848631163d18d63198635194d1c060fe897512d211cc4ae456d99c215b237fc47318ad1bce079811e8de322bc4518473114d1b4e2718a4c8d131a2498646c98ce22e0a358cca7190211cc667468980921a22356d0910702424a349c47511451a461be907c8d170df484b468981164c3216ecb7105ba0b645678b308ce319c43448c7c85030a0464342d396022b8c16982d515991a26192832918b519c6193832918a519be32d89ce8c9f459c65b42db8dfe0b6c41d84e719610ece0b8817305f6280c1d9427384e63a9a326cb770fde3c2220ccf630832009a323c02306a5176648f829b84860bfa139c29b03d609ca1a5c5d90695191632285570ab2422a322d0470aaa413a321c04d06a518a63428ed88c4f408c7aa8215207518961e783b88c17029412d87010d3647e467f45ad8b5a1dfc5558c308be700b401580028bb346142ec45ef814606422efc34707f917668d08c4a8b5f) (ReplayFast.packedGroup 6 0x403200bc30906f600dc28887c106be413404c83f10a42413c806880f046e40f4109823d207500467158e2d002e0f3c00840358fca027446b4011802e0d6c7aa8035049e03ac0208011201a05540b0810d0212100c32b904b1c5a38ac465900906f23be41d08eff0fca43f438086970886354422f89df0c25004600b840306b63d5401a8149049e4114075837902d6411c18480112096044477c87e50eb21a5c106915f10de413c2f4888920790046127904501d6005c01a840306b605ac823814908e20e8432b80f71f7211240b9801126f6119c235864122b640243b586c322ca4d2400cc4b50775004602080f71f7205cc8238449007e093c822830900b20d6c7aa809f006e01ac01a801701d60de438080cf026a067400c80af2012326c008419d833a06e42b681d1204505ae0c28149072a0e5c87e904b1df2135c1b3904d0f4605aa09ac34908f500d600b803507a60b8a01ac0351df201040758397208e044482580f71f72112401f824f1c5638b409a8403093213ec1b48657195a164c2c38ca3236a1ac227dc6570e01126624c8ec5250a4d6c8c690b909f500460b9904708921d24008413581d6010400b83f714020ee201ac0eb1eaa093c82285a9026a00d40758379049e005c02086d507ee21748c9413581d6008c02d80171de604d4075837900821b5620183c11b9a083436a45a980b601042d48d831de516a6127904501d601046c1803586f23d543f28699239e408c29e85a90782373401a8627046240f22d4c4030002178c2d447bb81f6412a00bc0171eaa0d6e022879d0f9e2202025c0b12709005e1ad80f7049e03ac77c904520920c2c1bc87e5013a0f0c34b8dcd1d361c9c106853b0a7a408c025917b2076084c00b903d046e413a1adcfb92092093c82280eb06f21eec825835b008a00fc0258f551df2408c779853d1d2d1eee0758395208e0fa40888ef900e2093c822889500aa028c0b987b18e06499a39ac23720790d6e7dc824f01d60104238835b0886111c224904d208e0e5c3d881251186143439a88348f633be42389049049e41140a482951eaa057c092435b9f724124127904501d60de41ad8397208e48ac394872d239e43ac3b590090f6205240aa8159201a3d5401b809f21611ec60758379072e411c915872d21d61dac804824f208a1ec41e083c315fe3d523d8c0eb06f229f43a7c4b505ed0d6e7dc9049049e4114075837900823be4018835b0e361a5c4ef876b0f611c6e77c80630fca3bfc7798d3b1ea90d6e1279045006203ac1bc8149052a3d540af8159201a40244fa8c78849f03ac1bc839907360e3c8258ef9208e093c7dc8449269a4124096922b1eaa1cb44ad90eb02b2227a127d34d01d603d4806838f208e0e6c77c839920960de4824824f15e205240ac835b1eaa41343f2812d0d2e110c284850d0e4e21b40c384b50fe60f04201424fa092010407580f5201a0e3c823839b1df20e64825837920121c6c4ad8f55025a053422180d9049e22b238dc0eb01ea40348048171071e411c82483e907363be4051839920960de40a4835b209a362422188ad0a12143417584d717c2133a1adc44506b6477a1edd15f13be0d7c00a80e28643042477c416580b604920adc2e31ea903ae075889502ca03ac0888ef901460f6c822803102b60104500849d01f63ee41b790471c2a0c2402f88730d32112c363904d07fe0f04197853b04de143212ec3d31ea905960c2815b01d638b40888ef901461c6c1908165080a09743dd432187b6411407581111df200c40a483208e370f6c82280eb02223be4018814902b20c867aa832100fa1a9c369c69b24cd0c861e083fe82b703ac1ed9045008238ac71684b3021a110c08880fb201a3be47dc80a300621014190805f0d2e277c3b590090da605240ad815911963d5481e88910eb11b4e000871a864303ac0888ef907b61b4a075c3db208a412c3a78ef9071203ac190871081d7412c020832116b201041ed83210e9e41148258ef9071200c416182c9059603ac3ac85b91eaa1534110903d014a017c34f87051dfe096a190c3211b96226a190d04d1b960c82325c74f1df10c86325904b07b64114450900d0a260c8434a8375208d228608480f51df23ee41c4844710e5226e871850c87b70ffc1ee83db11012256086900c901b3be41ef8f55079a41241c2812c8f6336ec804435b86b648aa1a5c34b0bc2413a3bcd24d02491d5e07b8ef88ca703d480646138ed63ee2020c04107fe184c822865320920c2c020842306f2129c82580d705c63d5401b83c3065a1c74374915f0d421f9477c839701ee411c4b38fb88ca701041dc86532096044477c84230c26411402083ff072a411c18483612046012c201885d1019194e020861308e235141dd461380821de421a8437080638ac71686130bce199a309c6570ae61914207c0011255010671687570f62411c44d8040866f085c3a64041866e137c7158e2d208a1b9c6a286090c26185c207855d276a0ddc77c80410c12194c20788a1112a4032450c22d0486413433d82db80020b6a3d8c7572096108c3d8900d114241143738d4506f60c24207845d0a124132452c001091122863d8900d0eae412c21183df067a0f341a38f5520920c3445080f71df20e0c451826f08ba110c286904c91470e0c09648a1879a41241a3833d0f62))) (q (ReplayFast.packedGroup 6 0x2dc290904c816f02dc8048037209600442888447157a1b2c87586ed0d3a121c211832101ab005c3f293851ea902de56c803701be010482382030249012e0188c78808302a482280372096005c008851106f6010421184d9087202dc0258fb908924d043aa915f13be2114915876b209a1aac824404b8022010405480371a8a108c822904b06f6005c28880f52366403480480f71df200c4051805f0d321a7436386cd16c61dbc1e0815a8083005c0208f5501aa012c7dc40d581aa004401b904b015241141bd844901c60fd443940e3806e037c06a801700823d544ed85bb06b200447158e2d21b6119a020c0d5006e412c054904506f60d6400b80110a220fd40208fb9089221cc23384ff0a420bdc80680e32011010606a801107ea02a403983f909b600dc825904506f603dc0208ef920920f9c04e83e90b6e2c3c137854f0695035601b904b015241141bd801705c63d5406a9049078604247dc80f71df20a543f286970e4e03d43f988372019042606a904907d2005c1718f55015241141e1803720960dec22488b514fa1cb425a90eb0ed620aa06ac01705c63d541ac80372096004428880411f72112406a87490a424034071937f2011038e4e2876e808300dc82580a9208a0dec00b80f71df21f9434b915f0f8241348e8804081ab00dc82580a9208a0dec0088511089222d439686cf019f000424540a98022033c26880a9208e038c06a90cb2091038e08680a9819e10dc00b80a92705035600b80cf07ca3d5401b904b07d20c3406a8ef901ee3ee40848449201a0d7c0b9809f1b71035600b80cf07ca3d5401b904b0022228c22285192099033e01b904b002e004428880cf208e256c7aa80e32092055406a8ef90fca228c34e84450d9a4134290900d0ede1a9206ac155019e411c071904907d2005c4ad8f55006e412c0088511073603dc0848fb9201a112404f80d510e6053456e882a82ab033c086d047006e412c1c1807c81c7033c82380372096451c77c8383006e451c77c801712b63d540679047009a412c3f286970d3a277c36686cf01c6108c06e80b101663ee480484490ed5038e01b904b002e00442889341090e3ee422280b101ea413489f90090ede4032067c0a9006e005c008933f071e37dc9c18433019e0fe49be828e819f0e3c0268e2d02d619ca054c017015202be4ad8f5481530c3c1c780b11f7202cc8048179015200dc82580110a224ad4071917321d61b6c34e876f201a042477c838d0fc900de00b80111c5638b405780cf006e0434822804d086a0c3c9c18789182e02d426d85b710160dc42988f62821b00440888ef9019e3d54015809d0a4e1474806904d021a41241f5830b0786055480481590da61cda0acd049002e1d3c1d74155829a0ae2086c011015e00dc24b8684819f004400b8e2b1c5a276c17185bb140902be01b90470022005c088851d209a02bc822843501f63ee4225880d134902be0088527201a147482681111df2028c823837f0062017c3408696806f12b40084017806e411400b8f5502be40340ac900902e200440a48511015e3be405180cf031902be00b8f5502b240240228149002238ac7168111209604341cb80f71f7202bc0459159080102be05785111c5638b41e983e32092436c82684b7088e0fac124410d8222412c01b9045002e3d540ac9009002213747158e2d208e0dec08683d307ea0f8c82490db01ee41342668467088a2e12086c037208a0c24088904b00b2005c7aa815f201a0564804817100da01140a480111c5638b4045810d0446088410d90db204640ec826803b03421f0439488570d05043610685111c5638b481e80a7031a1b6c8cd86e30f82413411290db2046087c01d903b1f0a06840e24037802e3d540af900d02b240240b88045029200441ef8155006e01f68a38ef8806f411c2888e2b1c5a028c0c686db0d9a1a6c01b902326aa4d141c1903d2096088c50240378f1a0f7c7158e2d16420874112903d20761d243fe4017821a403401b8ef9002e4114026801109ba38ac716807d209610d41cc8a0507ba0d340b5cde9080101f604e81490a2201f40aa904707061f9434c869d239e1b340c6817502c3410c11d82352076106c81e415589ba0e3c99f8df70ce603bc200407d805602747158e2d07820f7403e90db0d52413436691de821b065400840d582e6173422483db0dad00de00b904502220e6c07b81090ef1005e00b809d013e221c77c40178022005c82580371f7204440a485111df2149c80685cd019f1b4c36d40378f76005e00b8fb9006e1d5c020d009002214441c487e50d3a1b343b78652806f005c7dc80b1029205548068041208e0dec01b83c3209203dc77c8367209a13140a34037806e00d43ab404182aa403400b8fb9016200dc0a480110a2238ac7168041078201f435486cd031a05dc0ba904d2086117c42380bb0532035495e89e909861682020c155201a00dc0a480110a22033c03e86a30d521c9c366818d013205dc0ba904d20861e8c11d82432092383c97a4017802e110c2248447208e4134008803702921444020807d0d521b342e680eb832a4032020c03702920f0c82493ad0a421a1477c900d06f21d64162818a802f004401b814900821cb4354801700fa411c1e080cf878647a482440418292004428890eb0d9a1dac2e6900902aa) (q (ReplayFast.packedGroup 6 0x41340088f89098a432c11690450886109c184817316e903561d180c1006e413477c904b0022035480484c50a4243cc09140d5813a00447c4814f06ca4f2c82240c1a09600447c480d5062e4e6c8228427072e43240b580fd08863ee4060900900fe1ed43b540c1828e0c5c877868501824e8c23440d580220354823904b01fa3ee41bd9047061200447c48427015611240a98e6516ea02643cf86c30d961b1c3768173976615f424441538e520ef40a987a481670e8c01b80111f1200cc8258e2b013e05dc0a88513115206341e080b30db641148cd87c1208e0e5c0b9416b80223e248258e2d1c5605cc1e69045084e0f441e0831721de34f4342817b209a105c0b584050a22437458b900c806f3be404e803682d741340088f89209641142138ec107f21a540008c0d18ea0e24289816b1df105ee25a80111f12117c2628fb9201205e43bb4173862e43f4200813987fe3a9433740e9872a1a140af86c3239e03a480680cf092e0ffa074c7ed07a63d5400bc09d002d01061ca8397006f41240088f891df200b401b80e907fe0de402f869722be4d34020904a81d338ac71683ce806f412c0088f891df200b401b83c107a60f347aa90450712054c01a4037a09600447c48ef9005a00dc02e869722be4d34020c173208900de77c801102f6432c69880e902723bfc779838f078a411c7aa8041006e40220bdd04b00223e2401690450712017c34b915f02e71f048f4904681d30c441fd8ea520420d342a08ef2802b01f40088f89006600d43f2875907821a5c34c915f077a05cc81e804f00223e2411b904f02f619cc82380e9060e0054884938682f7413c2a0934d209205ec823838f061e4a4c86a417b861a03a20b9c20d009e084c925903a82d703f4806416580aa00447c480330ee9058607e8fb882bf00447c4844308ae32847dc415b87324f2c1e680dd0dba40320acc06b00223e2405581811abd05360088f89029e02b434b8699011e473c0a68136803300447c49009029e3be404e80ad208a0d94825875f1c2a1f9434b8699011e473c0a68019026d05360088f89029e05ec0b0410d80223e240a880331f7202ac0b9810d0886053435d80cd084605641e087d70ffe1a8c28884730e4e412c1cf84b315261fcc8238dfb06e905667dc814d0d7604340b980111f1202ac0a8818502aa41141e187a50ffe412c288839f07fd05562218fb900224cfc0909047230e415a0a6c0111f12054404f86a70db61f5c2e683c107861444822839b07fd04360088f89015605440198d9d0d8643ac1de82f10195038e1e080111f120e8c1e683d3019e41147aa86a70d52473c035809f22e61b34086900901c604149d68fb908863672086c0111f1211c4056876f052e49ec3b587a081c700447c480e3098a15a422184551b3a3ee2071d04700b241343a48177249103768238e2b1c5a03740718ef9073e461c20083ff209a0104084cf55007a022c8ac8afe81c7037482380111f12016c05180e30d2e1a748af86cd021205240a88f5522f2256c2628e15209a21144424109821241143ad904f0cea02d2084c31107320bec1ff904d0a2226ca071c0a300223e240169047070a017a06ed047030a00447c49009015a052c0b880dd1df200b405180e30db61b6434d916500be04dc0588e1481c7061482380dd1df2028c0088f89005a40240b8814b031a14441ff837900be1a6c05b40dda01200441cf918707fe413429180371eaa00f40b48088815300447c4814b015a412c05487a51df203560599044819f00447c483c107a602fe3eb8f54816f00447c486d1056602dc81e8231046a1ad205bc0111f1202b40b886d1026e12d405a904f016e43ec82340b782e201b402c83f1017d02d611b8243207a028482140b38622010c1cd912a815300447c480a90146477c1b2904d208a484c8659047096a0e0c41140b1896a432a054c185002211c409040a1814e2082020c51100223e240198041201a149c0508091030606048218fb9047608d405c903b207a084c05493bf00f502a682586a723361f0405840a1a09601ac05480a1207a08dc11a904f208619ac0da80b1a69a4112054c44507de01648cf91db233612d43e090cb2089010603583ef00b200447c48177013e05443d6403780223e2403583ef00b214440be814f006e412c293900d013e1eb201bc0111f1202b41f78445049212d486590450f824ac43d24017822e3be2008c041208e02a48228037002e00447158e2d016a02c426c86bd0872182430b93b50aba3be41bc80310e3502c60598fb9016202a48228037209603dc77c838901a902d6020904701663ee40549045006e412c00885110d3a1b3c05a80b706de110c07b8ef90712033a05bc041208e02a401b801700220c646ab8a00816b005c00883f505c63d5434e86cd01663ee428880f5201a1dbc57890088167010482380a9208a00dc82580170022144405b80230166402406e80b51df200c438d86970d3a277c366876b157a4ad482683f50a420b8c806876f1ea902d600880b701ba02d4011801b004201048238e2b1c5a0e5c86490cd1bee1064298871081bb02a48228037070e412a05bc0a9208a00dc82580b706f20e2432540b781be010482380a9006e005c0088e2b1c5a02dc0718ef9007e037426c86bd0872182430b93b481c700dc0b240b78022) (ReplayFast.packedGroup 6 0x1b1c34b92050132109c185832d07820f0c1d38f55047a08dc81d80b5207a052443f9203204500de0c2904d0032001c824800b07d2411c00a904b00223e241cb8037208a109c02a845f10f20dbc32a80231cb6303400680f280ab00440c28120802b412c0088379006e0e1c822400b8032412c005838d1df200548a39044802b00648258387001700548218175000e412403880111f12033c005904f0142021c00c904d00b2411c02a8fb908be412c0088f8924260e5c1b790451cb6109c40a40a1814e1cd2043c00b209e005482181750032412c003904900e200447c4919f24721ccc39087050dae02c47aa803d0142052404480870782083411b903d05e6064412f85110bc601a4863839b208e464482240a182ea001c82480710e661b5c0588f55233e1c843d680a10a2240f49e7839b01664112058c17500223e240a880a10e69002e00a904302ea001c824807100223e24005904501623d54019809f016e01f402980c0816f004400590450032412c82681850242484c1c090468163002c822904d1c5638b405b83790f1a0f7c05840b7802a410c0ba8007209201c40088f89016e033e77c8053005a028c060c70318f102de0059045209a38ac716878d07be0e6c058c1e121b60ffa005c015208605d400c904b000e412403880111f120c8c21380911df202c402a800b00b23ee482380c11eaa02dc06783c115fe25ec1cb8814819f001c824830b00223e2401c832d0e3a1c8c3938219075e033425a8149029646cc80440c1878621aa058c007209201c400c904b002a410c0ba80911df200447c480b1016e3d5404f83c3017f2e4492440b786f21a1a058c007209201c400c904b002a410c0ba80911df200447c4842706464134058809f014e3d5481e803d044602cc38e915f0eb6411c1cb84fd07c2408c2a68441179102ce0039049061600447c4842700722ecc196853d07820f1481140b1800e4124038817501223be418580111f12109c01c919f24922f0c35d872123761b5c19683c107863d5401e8aff26d6052410680a10f4a40f4009821b040a40ea048c0530712028c381804a802b00640c28011024e0054121904e80f702b48044015802a08ec00c8235207a40ec00390490b5616f40088f892096411421383870bca01ec82383970ba2247c2208c0880f71d6c2aa924e802b01f400c904b071a028c0088f89005a08ec63c8699239e02447aa815100f6005431340918d320ef434b920500223e24016823b2076001c824878d12b6090c1068149209e383c102820700260a9201bcacb024100a63ed81d30df9006600c904d0052411c01b837d208901063438f54806f413401b851d07fe0f0400c8007209200a482383e907be3d5402081051f7205940864041870a3be200cd04d006e00447c4801900823be401680a300be1a648e7851d07fe0f041ef80be8083006401b924c803300dc00c809f014615947aa4019800e4124014904707d20c3401b8019208a1474020869900223e2401c805900e2017c77c87c32491010636391e100223e2401c800720920ffc1e083af065e12d429d826f0a0d00660149047000e412400880191f1100de1cc80368033110c22a922b00323ee201bc007209200a482383e900b201c4822839f1df2028c58792670c8a1a5c33a87328053004400bc4530a3a0e541ff836f109e142426a878b1bf612ca003c029000e0e5402091132099001e00b8f55000e40340088f8902a200dc8228039005203741e080e31df2385401a4041800e40340bb80171eaa00447c4809f00520e54020844308ae057c7dc86c30fba473c28880cf07fd023e02a80531f7201ae0828ef8802f023c00b4019a1da367200bc007201a00a471580dd062e0e5487e81391829001e0088f89006e411401c80291c5638b40038f5507a6149c3f686dd0806411c1bc839f00b23be400c904f1ca619143ad83f10fe22c3c048801680330f4c2f387850165005e77c919b0e62467c35080a500c640f41e28ef2800f00a408b800700e600dc82280291df2027400b8453209a3dfc0af40179df2110c01b9045005200447c490471c2a1bc434b915f13be22d404c87490f3e18a2003c0370052045c00383790d0a3852003c011005200dc7c480072012053c08b8ef9208a00e401a83c10031001e035802900223e240808fb90156001c82681810082411c3a4844b002e357a020c02907461a140748040815344b422586cb0e6222d201bc15b005300a401b825c811f0f641eb8880805300a4940904500223e240549009015a00dc7aa904b011205243d286b7011e02c480683bb096a04dc04881790d723ee407e8ef8816300447c4904b0152402405687a50d7602c2054c0371eaa0f4c0548149016502a601b8f5507a602a4059c029011102a601b8f55015241341e9904b02ae40341dc851300223e241838311062e4114823842706f6111423040a987a64e7201bd04b00223e240198037201a027c0a880b3209a02a480484c521964114213864f1f7202ac508886b0a220f048ad8c9b0c820c72054c037201a00447c48151209602b40b880b10d761e9405490450db2432c8b28ac281631b6c05b4037a09600447c480c11df2027406a904707061f9401b9009029e0d940a680b1208900de0608ef92096035482383830fca1a7436786990d8e1a5c8af83a3006e))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc0a081950b5900f600a836f003e00648228007209238ac71683c10786021c7aa4019802a006401c8ef9002a001c82480111c5638b402c8fb900be3d5404e803d071a412c00b904d07d6056201ec0111f1200e477c87e50d2e277c4a0803d2085017e1ef8049010d016600a933f061e00447c480391df200b4003904900e22b2c01b806b209a372c1f580592086060c02f8237207a3bfc052837280bf410c826801521de413c33e866b0002313202cc039007b001c121823b046a383c77f89468073002c8068117228e002c8068161007a00447c4904b208a109c0039049061600e400a8397001640341c386871eaa0f0c196871d0e46277c10c924100fe4134804805f21c216cc26083e6807b00447c4904b208a109c0039049061600e400a8397001640340a480fd032a3ee41ff80ab0782033435f86e9070e0cb200ac00b201a005407e8ef90dca00447c4802d0112052401e80072092411c1868059001640340388e2b1c5a04b4915845b1eaa1cc41de81570d4240240319331015a029434180cb207a06e43c29023008e088a044c03d0016403400a80072092411c0088f8901fa3be4080904b11460e0c7aa922b12b61cb482286cf084e229201ec00b201a00548238011088600f4048904b088a413404d819b045a143469890e301b20b9c00380111f124ca4079886d003640245ca814f01123d5204dd0470122412c222904d001614848064091801640340808014807b002c8068015020200f2020d04b1136067a01ec00b201a064c2219047002a001c01e932910da010426b84ce8083412c222904d0886002c116900c807b110c823904b088a4134020803d14aa2f8201ed04720961114826803d1df20e0c0088f89005a052422180911eaa00d428683c1030e100a048c00b201a411c8258445209a110c003815702c6133c1164041801603aa01ec00b201a03f400ad047001640347dc803d002a112408b904a802b00f400a8fb9000e412482380412456002c80681170702412a020c0111f12001c824830d07d21ca439691e121d60ec44a09043048608ec707403d9f72411c003904900223e2477c802d007a1dec020922a807b024477c80151f72411c221844b089241348258385208e002c8068007209208b401e84b507be1fcc7aa88270e6d02460088f891df200b400a8fb90156001c8249047061a0fa4005900d208a38540548055209a110c11684b50fe61cdc8cd869b0e424ce40318581065d00f6005900d0a3e411c0039049045a143420184b50fe61cdc2ee919b0c8a4ce200ac0111f123ee405580072092411c1f4800b201a38ac1e08015208a0f0c7aa803d1df23854054904d0a42100c02a84430a121434750884920464a7c779853d011f00044be4055807222d4020c72d0e6243ac35089fb0f3d00f60088f890156001c82483e90016403401e8aff22a2045c0a49009209605e41bd84490f4a0f6c35b40159f720f04823800b201a00547aa80411df20e6c02f904d0302015202fc52107fd0156005900d00823be408b904b089200447c4800720921e7c3658731070248aa020c0072092010444c904a8083002c02a900c802b3ee41e080072092411c1f4800b201a00447c48e2b1c5a256c0ab900902f2005481e91471df200b40528041209601561cc86dc80830e0c224805f07b61a5a00ac95b0092088c3c2400b801605dc003904900223e2400a9045007201540208379073e0e5477c90470146017c34d8688810f01f41ff8c65011101f61f181e10115010600a9045000e412400583eb02ee01c403e8f55010e010477c80530f61010603e8040810f028c2b2407d80aa005482280072092002c1f5817700e200447c4809f0786023c05f4055800e412400a9045001600447c4904b084e021c804807d096a024402a80b9236625ec1c3800b2096144c272818518064db42944091800e41240388015208a002c1f5817701223be40088f89084e0c2c1bc839708ba411a03ec007209201c400a904500160fac0bb904b01223be40088f89084e144c050875501360de403e84868137412c0088f89000e41240058015208a021c804807107d605dc0488ef9061638ac7168055014e078c3b491e1075e0f041e1809a814f13940038e2b1c5a110c222886d208e0dbc1ba8319167604ac4eb40a1800e41240388015208a002c1f5817701223be41858e2b1c5a1c9c3b383af03c60f041e1807d01370ffc0848400810f02b40a584b70f4a43443db407d872e0e7c8238445209500560c28011002a451c08e4015802a451c77c806b871a0e148259047006f115c99f4015802a412c01b806b000e412400580111f12014c01680a300be026c34b4037801600447c48fb900fa3be401680a300be1a5c4ef8845006d01f603e9009002a412c1cc8185000e41240868f5512b60f7c0ae815510e6124c24b849d073a03bc1fe407d802a412c0058007209200447c480ad096e208c3db8ef90da245cc0828fb9225a00de6ce90470033110c99f4015802a002c0bb80111f12144c03e802d18f2284c3fb401580223e240a48151015d002e0c28007209200447c4904d0032002c1f49047002a00dc77c802d18f21a5c4ef8087208a0e3c565830f1f724ad46ce4087830a413400c80072092002c1f4904707da413c00a904b00223e2401b8ef9005a31e434e86cd0d32) (ReplayFast.packedGroup 6 0x4f3c7b6812b00060f4c1ff412b842608f47b541218426083c79f80711f69047608e8f3d0f1a3f941ca811f8716022208ec213047a3f12086c10d047a3f0a086c20d0426083c79d8fb300e3011c038410980e6084c08480f91519042607f8033201d03f6855907301fa3d94109823d20bd03f610680bc81e3178c2a780010b4d03be18b8395135d00ce0bb81510f0200cc16282b681db18dc15f408b89aa095203ac8c90592238a036c0850cd9005e000801700d901c61e9808a80db12fc3f082bb0fbd005e00b8da101dd005e076801701de01b43f582bd100d01b693e84a909620abc3e8806d057a01d2036c06d0ec21d043f487e300e21f9a03ac06d0ec21d044018805100201c627383b31bf61fc2036c06d00e22f6457a881a802f207c03a801681db03b4077c7f9057a2042076c61b01da0f2473a87c481db0f1c30d8e750f8d03ae037800681d3494c11740e380022092070c2c317550376013889281b335cc6ba866681ab069c44140cf857a244a024c34d06a6012411340cd837e0cac13b87070e121c2c2af40cb857a2daa060d3871c8d02fe27c83ad00d102ee23c847c81730b2c15e8876816f0af41618b30816b0a042fc873c816707d419b40b188e6204a057c4731a0d00d60158034815b0e4c764404b8712012a055c539123102a60e38634814f000456040a1805e165a04fc61f0f55026e0f7860a812313742108858811b0abc25c40899096237200cc87d0362452c2dc8a69003101fe13483f700fe47240d64087803609a465f89c116ad01fe121902e80fb01ac03ac2bd00b101ae0358017a3a6005c551887501e1005e00b807680d70004552401791ce005c2ce8aa4802f03c40358a9d0b7201d403e88e700fe18e471a8019002e443a03ec0f100d62a7447385b900fa38d403fc587153d01f60358a9d11ce0cfc2cf8a5c80eb03c40358a9d0b7201d4536816d13e501d60358a9d00fa0c8c248807480fb03c40358a9d0b7238d46c68a9e80eb03c42dc8eab152a2a1c92b81dd0e762a9c3ae86f70f5212f442a813100b101ae2c988e680bf18f489a405980022dfc0288a2f05862cd2028c2af08561942020d09d20da3c1c84b905107d2091a01ec61d0b6219bc01e80410c0a017a020c3f907f616c401e84a3008201ac2a3854500f60d3c02880591d12452a02cc05f055204ca028c03d092e0fec2d8806b0a8a01d403f823f04960fe4251807b069e0c3c6998313095e0164028807d010e17f48a9874709f200042ac8cbc810f187430c8283056101fe01e83fb00a219ec257818f112501d62d8806b07f200f425183fb1a6601fc03a8de90a4600f203fc5b100d615141fc803d09460fec03d834f0a8e0c4c24b84af07f20fec88080590082187403e8d830422047405d861880fb0fec028861d031e19dc32c827480d700f4306805f8b6244da01ec5b100d601ec303910f0b6201ac03d805107f6007c2988371236e010429484d909ba01641fc807d00024a7c191895b182e047c09391b300fe0ac48d9828d051600f48fa80e100bd01fe1d282a924c606ea03ec06b00a2010429484dd03920d5a03dd11f0a8d01ae1fc83fb0b620144020852909b2137432f80590c3a296c03d854500d616c403d854507f20144020852909b20fec88084dd092a2694389899c80d70d3c91d81cb134a047c093806b05620a44143831480f701041fd805900a214a426e84d907f216c452d85330a6a14c41b885410c9a072c280806b868a40ba02cc3fb00a20fe402085b10c3a01642a3929f0c1a1854303804313721364206405987f613f2028c05900a2143a02cc61d00d501462d8861d00a2183486d405187f2016424a850307f6063c04683bb0b6218742a384fd00a1016624a82650a960fe42d8861d0a320162028c05121b501ae32c85b121b5017e44e88bb114e077445540598af208ec24740418b620fe471485b10c3a43740208243025d010630e85b10cde0fe42928578807b09cc75d892b12d20d744a54039837a382a011ccdf03fd006671a8ec90e5e013c3e4401787221cba00ac77f116500460008b2e801700e42ab85ae800f005c00a8007071e4112003c0192096005c1bc80111f1200e477c802d0016403400390491c5638b4185842706c2408c01186990fca018c38d8f551dfe011c3c283c504ae1e72011c0111f120064825842700723be400390490616005c016837906c2408c005900d0d8e0ef419683c107863d54901814902ae01ec3d24019802e0e5400a401780723be400c90450716008c826801700223e2401c8ef9005a0054005900d1c5638b401e815f21d61a743f28f550fda0f8c02c403d802e00648228039002a00447c4904b1a3a109c0918463007a0f041ff8c2d0002303201ec017002200647c490452096109c01c812301da001c8248023209a0fac1858ef9005a002c806832d0e3a1ba439386a1075e0d8c3f284b52012450c7aa4023802e00e400a801108be114c091401780720054005900d00220dbc011831900be00f4826852121c2005c286804103364dd43c3405f8032411401c838b1df100f600a836f003e00447c480391df200b4005900d1c5638b401e87e51eaa01f402cc7850e3500f6003904907d600f400a836f00460064822830b00223e2401c8ef9005a002c80686970d321c9c363832f075e0d8c29d84b52012)) (q (ReplayFast.packedGroup 6 0x5660a1814f01e60e540aa8157021603e42ff85fb0ae2153c0ac8d211a0a07c41218cfd1a0a33dc09585fb0c06186c30f82a71a260c0c709827b038628a423b8aee82b3050c0a7837901e605540ab810b01f217fc2fd85710a9e187405281fb0ff61a5c34f916b0e0a25bc0ac81a9014a388c6cb8eb70486393a0acc20d2372096c17a8dd882af17fc2fd85710a9e04ac6798d6f1af6359c7388b230d2e45ac8dc823d1ad50556095861d0ad64ddc6c281cd19e635bc6bd85e5041a2aea0a9c559125503ce2ff85fb24e248da04dc02d0c3a464c0e6812b01fe026c13c828d02a638cc0a68e6681370834095861b056203cc1778303088608fc0db8e3f013639ca0a9c02d025609e414681531c7e05347394153884e187c1548a28829f187430d828e81d3013c095861d0c3e19840e6842d164a0d541ef80e88287050c687414d83de4ecc8a441438256397c0fd858f0bca3a440a1861b0c3a156c30d814b800247320a1c12b053504e674083df1a8d016e02d813882830e2c758402f806200bc7084139827243dc68d413986fa0e1468b413780021b22098c2710e2904be30e861b0c3e04d43808c29037e09c4651412d8aea4d6a076c00101d904ae000861b0256099415f40158c3a186c00a412b8c361874076c0ed0ab504865cf8b9b0b822e5a076c2bd0e4900e630e861b039a00e2072c0011399038630e861b26b5033e02687888183187430d841c803300640608da110c5006606092cb018200648d488628113216c09991fe8033022457c801901c20224620862f09ea030493e8471011230ac62080cf0c3639d49668c23059e1caa070c089218900660448019218a03847c380c081c303041378637019e038471a871f0482092a070c08914c2038400cc08901ca00642a18a608033030413780cf00323b22072c7d10181022604480e50ba102260608089008216045c940e58b0e0222067c0890cca197407285d10b26033c5c940e58182199432e90b30be1033e69385f0818300049874029890600a2049c0010af624aa045c0010c6e022c06080a701da024c0958aae812718dc04988f0818318dc31f892b0116161c478408b811618dc97c86370c7e161c495408b811618dc2ea408b811618dc09586b28117022c31b916e8117022c31b80938c7e1604495408b8c6e4be203ec1cf018101ee07286fe806b37f401a81af1eb501265238048808f08dc3dc40418082099c02082af0bb219443028de88083145401e861d0082022c30686071eee36a41ff40418116009c2dc807b262a1874965812d0082196431b92b70545010601e9315025a4b2c88b85b92566009c043807d0a0e0c7c42d8de9025e1a549318121066a011c31183770b7a0bb49598323228e17a4115815d00820b7442180cf11c5010617680931086010423982fc812720fc16984731026024c787824d1e2212dc775412f896204860138120825b10c47ab407d807a01f2095c0870021022e44980878256021c2dc8269045600f430e83ff02da1e52043ca71205e0fdc121808b0b72187404385788117196c30e808b0ac606b2095c23d205d048601e83fe8197032c545411f8bba17b411a8678823b000415f40dd81ba1452086d1b1220500a62429324802f005c01440a1802e0282084c01724b903f600b873281df005c8b6403380663a2a066c32b037e03342fa85f70a7e1df420940bda31e050a04cc7d517f501e62368327105101c6250927c808f16c411e82650bd9011659991ca806f00dc10a82171c9100de70182131c0d00d66fe81e5042a40b2019c1b71ae5003e162800f006608dc01a83ef07d600dc0778107047a41a4106905b1d7a083c0389034806f016c0839087006e0e549e390831dfe047a01ac07900b60fac10680351d9641dc04c80bd1ece01141218f93213a03f480d823d20c2083c81c80471682270417040fd87d61e44573900b02922bc2022c20d017a3d9c7658079008a1f3c28d40bd842608f4830409984823c3a01ac0351ce607ec745820d017a354c11e8108806b0fbc1f580fd09ca02642b58034813347a49828d3d08c60fdc56d85e0806b47a41e8820d017a043404c8035047a047201ad1e90ac2159c1e090fb041a02f403c8619098e1e641bc823d1eb203fc07c85f31b8e0adc01a8f4e823b3bbc76e410d8482024e0fd8a3e80670fcc1f7800f09ca0fac03c80930066043418b91e90c4a4bca086c00f07e60fbc8458107215d024e4208107211d00ce76a80ef1d8d003e03c83eb07de0fcc0078ff91fe60c5c8f4862507a236d4333400f87d6003c7fa820d09ca272c1f582371f9e07ec08e400f87de003c08682371f99003e0078d3d072a08dc7e8812d041a0482007c079012613942a785670ad604ac016800f1f7600cc098812f06f20e2c0d983cd1fcd04c6234868506f204be030869722d646e4096400f872a003c29385db0809003e03c812b0ad6153c01682c501320834019800f1f3a04bc11e8f9e825f024c10691b922d61a5c030838b1f4a1e34799823704263e82019c1f303f608dc7db400f805a23fc01982b70d2e05248b5800f1e6a46e411e8f36825715842b38317041a04ac7ec8d9f1ede0e549848e390d0a11443b9823d10d104ae106812b1ee638e479f82371fa2084c096c23d1f8d04ae18b8395022604b46548c15000604ac11b8f6c825b) (q (ReplayFast.packedGroup 6 0xfec017812b0c36187c0258e6300763a7a025c5fb0c02003c234800d02560e3c1fd802f0c36187c0258e6700763ac2025c00d005e003c02585fb0c0211a41fb83fb0256187430d861f00ca366c7398447026201ec195800118d101960178031001a003c02581830bf619ec300846907ee0fec1bc85e30cc6187430f80a503f62c8c55d81090d3e08341f586e101e201f49828e17099214f409d404b8bf61804234861f07f604ac30d8e771da600ee0fd8700801f003409586610bda0e3c00b802f0bc6090c0078e771d6a3a8c0fd8b230d3e1c143ed80ff1bf1003e00685e3005e005c1fd812b0cc217b401d800f01fe379a007c00d0bc600bc00b83fb025619842f6803b01be0de40c1804b0062019473980a503f64b0c007810880cb00bc006812b06f2005c03280ff1bbd0196018818301be02940fd8b2302121a7c1f586e101e203fc0478df3036e110c982404b871e03fc6f5403b871e0de409580a30076399c0fd824300ca3a54990869e807704ac01d8e7303f62c8c121869f26423a7a01dc12b0c3e144c0258367264a01ac34e80c70d9a00ec07c8d6f05e6090c6bb4017805e00342f1812b0cc202cc72f8e8d013603846f180b507f6005c7458513019e0e3c74085ed009607ec34f82430e0a1f6c73e40cf9d163a342fd86011d061194222893c802f04ac72f80530bc619841ca85ed1d0607ec1f78243002e39f205ac0e11bc63a34059802f001a187430f8019019e03cc1fc834d016903ce00c81770256397c05280530cc6187430d861f0cc212cc07d845701b23a0c1bf8e81069a0f341e081391d0e1f5c6d986a2819f0064070802f0c3a187c745838907063a0474180cf024d0386006802f0166040474580e1071a0062070c1011d163a3433185fb0c36187c33083fb07ee03d406c803308861114741933f1d02047c213800123d24e04644409b9d1a04ac331861b0c020bfc18280e107f6026c0c9810100662bc422182e909960b6a070c12b060a198c3308df10136040406c8e8b0193186c30f8c01088606da059c5fb0c020324234846f072a0064017838b0bf61804064846908de0e54017812b0c3a187c72f8e81112e0c3c1a68a471a8e0f040598e0a819b0cdc70e40c99d1a367c01780cd088e112c7458e83072a4cfc06440cd805e003430d861f019a03842388c01024a048c1bc83f70f66351c3f2869713be2af456c8dc481c3003401780cd0256186c30f8e8b1cbe12cc1ca83991d063a040fd88fa819b187430f83fb07f20d34064c019016b0e2c740402f8cc617ec30d861f0c02349405a8cf7019234842348447036e33cc0668c01005e14a2066c1b719e6003430e861b0c3e0fec1fb8131026a01ec687810b19fa144c9928c9d019a07f2064cd25016a33dc0c080c901c20de41ca83991a36345c22583ef116a1cb4875879f25da33ca070c61f001a186c25983f90c3a0d3409b8d16819302d42378395018304ac00686610bda176c06040b59a1e3494331861b0c3e041c07f80f91a4233f42948cf30a2606dc9928443088a109c6008d1b071e345a04dc12b01f203d4182408f811e042c07c8d8a811f358407f8d5a807705dc2f7402f8216343a00ac015005e34040f78dfe805f07d40f440158256342c70381eb1c4d0036095800d0076053c01783a1002a342c6908d01013607dc04740158076053c01783a1001a04ac00a8e731c0e399c0fc853d011f187430d861f26b625f44ab836b26b9005601d814f005e0e84006801506f2187430d861f014a07ec030869722d6023c05a935b0a9e0dac38083f5000225f439f8951065638447308e32816b053c1bc800d005e005405281fb00c21a7c370803b01c2153c941858f0bca387c75c853d00021692047c00d0076386c0178eb10a7a07ec30e861b011d00be0a7838f005e17fc2fd82410ade038201dc61d0c3600ec147409d847208a204dcd010a7a345a01dc395005e090401d4037825600dc6a18d39041e34fa01dc3950c3a17fc2fd861b0ade4d6a017c61d0bfe17ec30d812c8053006430f80290381008e09580a5013a350a00ac02f1a2e00ec680400d81d202d401182cf01e6053c1bc8143025618742ff85fb0c364d6c2ad8575072a003415891c900020b2c00a400d8c3618749ad854f0bf6180c30f800d054e1cfc04d8d17084e348205ac12b0c3a198405a4023825618743308023016b069c2e181cc804703cc0a781430c3a186c01180b526b6041c1bc854f013502d6083861d0bfe17ec30d861f1a2e344c6908427053e02d2054c12b0191008e079814f025602a401180c983e607c468540a986f204ac7138e331a0a38bc3fd869722be02a42a884271c7e0e5471b875b04863912054c5ff0bf60a7a011c0f3029e17fc2fd80231b460a7c0958d9b19ee00b46d38da306f2186c2a88155084e0e546d58559101224ac0a681a504fd008e079814f06f2050c095861d0bf6180c30d8157054e398c6898e950ff600b434b916b02b2008c2a880c7084e3a7c1ca811909363a646f380c90152219427b9299125505662ff85fb0a9e15c48dc823d1c9d055e2ff85fb053e0382064c0c7019204ac2ac8e6b1a3637bc17a857682ab186c12180011256155c76a84271d7103ce30e861b26b6050c09585ff0bf603cc0aa857102ae03e408581591a16366c6ef8e27014607cc75b82431cc5) (ReplayFast.packedGroup 6 0xe0018ee0805f000c8ac402d80061d0a015c0031eed00a60018c64804b009419e926b004a129493e8e410c1e27cc2dd8838804b000495788248047000c333401789aa0022007c00309ba065c2dd806d1eee02142a9866f00ce486c0e89210801301140078d590011005605791f08027161400c400f80022a62006c3290031002600482bd10a5002643882cb1459000e001812b0cc217b4004861d0c36003c1cb800c801f000c09586610bda053a006d23726b5000e004800d0006043c081811500de17ec3018243054e003a001c00d0012046c000812b0c3a186c33080230006386c00a809d0379000e01180130006000400680090736040c0db80c51b1e005c75484491b4d008e00183970011005e30e861b0c3e109c29e8c7c802b38fc2ff85fb0c363afc2ba81528027000400680090256187430d810f1aca35bc0fb897d0a7a451c6bd4003801204ac33080130b12000a009c4fd0011000e00486870012003408781030236004c00c80010cc6186c30f816f002a000c00b8dd71a72386c0a88693036d005e000861d0c3606f2001c12b1aca35bc10b8002802b0064004861d0bf6186c30f8601141627e40ea83291afe35ec23a80430f1211ac4ff4013801a0454004400f80120034081811b0256186c3dc8a22801b0024006800f073e04ac72f80090c36187c74580130e0204bc0f880eb1c15004e00485fb0c02110c01980f71b61003e006861b00320024331861d0c3e19840078e8307020df47458e81022212cc08b8105073a03642218de31b3e0f0409c8d9d16b61f5a007c00d0c36006400486630c3e19840078e81070e3a2c08884b3022e041406c84431bc6367c1ff8d9d07821b0c8e787d70d0e351a007c0090c3a187c49d400d801a002430e85ff0bf6186c0078397048204b2007c61b001a1874147400d8c3a186c30f83fb07f200641a680171d01002601d80090026003406086630c020fdc00784cf09361652007c00d01820fec00780230a15004e00685fb002a160c0094023801a17ec2c14015801e003406083fb07ee002409586630c3a186c33086010a1a0bac174823b0a12000426783b9004a0ac44f18038801300240078015018200341fd8c9a8013003c00a84c50bf60024300802313da11aa00ac015001a04ac330823d0bd9005600485ff0bf600bc2ba861b002a346c0168d04802b00a4006802b005e00540958661045210ea015c12b0cc6187430f8601009e10b40e691930d1e4e1c042813f028d00a600680090bfe17ec0178575009600ac095861b0bba00a47358e27005b15642074029801a03041fd800f0a1a110c004802f014a00a471b8e331c7607ec104402b805a00c40158d7b0df63532014c1ef014a003406083790bc612048a4869f0e0a4e82011c49b0181004e060800d07f61434007400982560024060800d0bf6180c30d861f0cc217b41fd83950046090c6908cf71a2600bc68282a7015209ec377400981820034095866100460e3c2f6824300123a547338da7014a07ec75b82411c650026006812b0cc217b4014800903e6090471340098046030409580291b36003433085ed0486398c018837900c61a5c4ef916b005e389c5708013001100a6018800d018204ac33085ed04860de405281fb00c21a7c0118029005f0034095866115d900a6382800d0bc6029413082ef0c0617ec153812b0cc217b430d80290bba0392014c61b056239f2011c00f08be030400685fb0cc20fec08f850c802f0004338400f801a18742fd861b0c3e1804017800f0032005c01184651dd20d341fc8c01070a3afa011c017001e0064017800d0c3a187c01183f9069a00a2011c017001e0064017802300530e340a040238046005c007802f001a178c095861d0c3e0d341ef830f0782190c523804903f600dc01487cd1aa500de70d80c91ac9008e00b800f003200bc095838d1ce5005e029800f002e003409586630c3a186c30f8601023201541a68647079a0f7c1fc84c90966044c083844302de05140118ddf1cde35bc6cd82531b81008e007861f0c3a015400b86010bf6186c006834d07f21e0c1878a4707be1e2400e812b00920464089820b006e00bc2f984b30886041c01183c100a6016c0bb81fb00ba1d3434b8d2f0006277c3cf405b9a6a07ec3a64055801e0064017800d002e014c1c581190256187430d861f1cce37ac02a83c107f212cc08384430226369c6bd8d9d0d8643ac8e7869d0fae4d141358d4d1c220354719405587fe015402d83eb23d23ab202dc1191bd601540bb812b1cce029430e80a11c2210b424b836e80ab016c00c4053801e00bc0958e770032187430f8385071607ec7618eb5112e0c3c1a68d55148e0f04066400f802e00bc00685e30256198400783990bda014c73b8eb5164607ec34f8705023237e43ed82431d45014e09586610bda0e641ca83790bc6041c089811900aa1fec0fd869f0e0a014c6f787db04863a62029c7fb0d361a5c052805307de21944228d931b1605dc9dc82391b2d01560958e671cd6366c6b783ef08960152007c00d0c0217ec007846500ca0fec01783a10256186c30f80e90e0204bc0fd8e0680cb00ec0078379005e014c0958ed31ce63a7c75f80a503060fbc07e86c4809704ac00686610bd900ee006812b0cc2434a007c00d025619842f682430bf618040078469001a)))) (q (q (ReplayFast.packedGroup 6 0x9e20e8027081e006403182cd0141017e00383410002024c01a4013800e19a4161800b058a0192003c013000e0e6402f8071058e113c2a485810a5d01c693e91350c0a01c452580d303b64952038d27d0b0201c404b927d06d9025e93e88da80e344d430281db0a29017e0098007073249f4020844f0009001e009805f008a1244074800700e2025c02a89730196261c04184eb1b2224c40c4844f105d025e248804101d225c44b1897f0106025c6c8892e812f12444b184eb0312113c41640718922010413c80190122364441e8be5058e0b1445881db1411004e0388045013e025c009858f0122336204bc045004b0094201405f808a025c02f82ad0136027e1a085de80bf025c020809f0556017c02a80192719027e02080bb24fa129404f40bb812e0104227845911ee1604574409780e2025c58e8041013e0e6493e844f01a5025e15589ab008a01c472184a50556024404b804111f9025e1fe834719b101c604b927d00e2164c2bd89aa80e3025c03883410176161c93e938c817749f447e40718bc6011403840978bc60114252807180c20ff41a382d6808b025c1a0804500e202ec554858711d102ee2c9857b11d501c61fd8aad0b1e160455a404587f64d6c03880bb17ce01c40228587128902ee05d82c30af6164c0388930817701c41618bed0b02163a04dc09b0b0e160458a409b8b1e15ec4804097812e01c4227809a813f027c02a80191201027e48180911621026e04d80d30027004c00c858e813700f404d80550009026e47e80911355025e207841d0026006401e858e8033163400c40918b320062041c479003101d623f801880e7164400c406d896a051a004c4d70011017626980088073196c004403581060332005c00b0106029a005c5e30016156a014c4730769002e01a806d0016020c0718011014e00a401c840e8053003c03580970a6201740478411223a036c052871700520cec16c809f0121017605380a3001e16e4211805d0e7248cc03a80c300322d6419283cb085e01cc06281931cd101d621180a5026a043202ec42300ba01ac3b880610186029409a922c80c3167c00c40398b0e0172014c0bb05ca0062005c083001216e403680a7001601ac0718011007200a201ac293006a029c036806b001600240b68cf0806b015c04d82bb012d009e074818e803b0364031400b80a649fc0518621004e0182003c0f3006a001c28b800b048217a42de9117008203a40788471073e046c257801909fa3e142bf801d12fe0ed44b8401d8b1a15fc4b1400ba22e001c01a912501e64b2c00e800b0cae03ac1fd80ef020603a4176883f0a1a0cc403a40ef87f6195c88b8007006a4494965804101d2040c1768581119e1234286833081d74b2c01a801d0016195c0879147221e182421e9117000e4494079804101d20064343811513d603d407580ee81eb08d42e7400ba24a0e7c08d80690f5e002a01ac695023637ea00ec00701e6145a003c0f32596451c074927d073e046c24e801900d213f434384af1bf6007489281e7000e00d432280cb01ea2a6c0f6837d206903d648d898712e6240c16c80ba806b11c402080e90b7a17a411e81ab006a03d42bf88cc81eb032c4c383b512e503ce07682df023649f2076c0ed073e03c6215910e81db4b2c8a3804101d201a427e8687222e007c01f90c9147a17a411980ed107603c2076c57305da046c07686450a6d03c61198573222e0bb4075801901df1ab41c3868a81db006408d869120fd03ae00c82dd0f1e0b4c85188ce81d303a4150851481d34ab404140e59c8e0122070c5050011020e0088057023901fe2da86f480af16d402b800f04d240bc1fc849e80af01fc071803900560ffa023c4f30636011c041805300fe0664099800904d20bbc2f1820d22c608fc34383bf0422171c27c861105f2015c1d591dd027a03ba023c0e10636011c03f826901ca002428583ff02fe454c8b187cb0d0e1d1a072c07f0cb205fc1ff40e1840232fc085811901c205fc307881c81c301fc1ff406180c20b0404b40df857a019a000c00122e10366000932c81ab000409040cf80024c2a066c0010ba903260008830818f00043bf40c180021fd205cc001034502d60008724816700043b240af80022b52056c001111d02a60008b6e814b000454840a3800229ca050c0011065027600088bc813700045284097800228e2048c0011441023e0008a80811b00044c640858002285a03ec001173d01ee0008b5c80df00045cd406d80022b12033c0011241019600089a880c7000446a40618002217a02ec00111e1016e000893680ab15fc00c405380022f1c5cb404f88220022025c0b90fa501263b68018808f00e40ed404585862f9201dc325003100e632e803904c608a40c983d48073197c0c987530326197c32d8659001e05241778303047e1e4c2858085077600e4276813d0b8e13e433f861123ba015c6d982b48073064c32f865b06061e4c10e8659060a360414286050cba01a408781692436278c0238087015a174c04b400f811a024401d8045001e04dc022803b0122003c1a6808d00720a3a022c03b010e009c200403b811a13741fd84ad0e961be4000803b0b72349c2b191a51932077c06186ea807702341fd80ec807300bc1db86870b9500de23a8018806716cc011402180420d42018d27d1071) (q (ReplayFast.packedGroup 6 0x8403c803100fa00940398067000a026c05180cb015a11c40118076806301e42c0807a8043010400b401d8bc6005e05d80c1007e161c06480170042033400e4021807e03042c980c2803b00140e485b91c6a02e41878045069d005e060803f0b2602ec01f80c30f2e161c0644011812a4bf403d4007800a005a000c03d00421964008800107f900160188005013e182400384388013015433480610136028c06580ad003a013c238803100d201dc16a82c300d611f453a800d09e2002203bc087003e003420491030e3248cc03b809100f501de360852d1a0601c2034c0610196028c238804f0cd201540348087016a11f403f4069814611c416a82c300d611f454440618006032202ac0510b16019a028c2c300a1000e01280550006172402089050b022c4a02ac0250006171450f800300aa009404740558032013605480ac8007000c2e480768007000c0ec803e80070b0c0014013801a14ac01b86308007013402a804d0a5609b4315800304fa1c343cd84070026007c204805d804e021a009c54f012e00140098438800715540268581059214ac13682790b92171431586690cd6029c04c8061003e025c002800300b90186013808708121e6c3a8844d08e60fec031404d8b8a0b0c0618041057a0132005c7ef0015013e05b800a808f02940054033808e013a004c0ab058e000c0048850803700240014011805602ea005c011008603141ff80610016138c00d803280c30314202401b8022002c0218111022e01a400d868702cd002e005804110f60ce404480608017002c19c804b0b020b42044c043002100ce1088032810303a404a403b803e003401d808080a30af402840018bd6000200ec01d0111033600e80dc81974b8c00040418082000204cc01d0131032600e8244818f3bc400040c59b2a0002061c01d0851030600e843e8177007428a40b98e5e000205bc01d0d1902d600e88ce8167125400040afa43a0002056cda9000102ae00e899a815310ac00040a7803a1aba052cd810001028e34a8000814312ac000409fa21e000204ec63b0001026e31c8000812f12940004093803a2eea047c01d11ed023600e8bdc811700744454087803a16fa042c01d1769020e00e8bb8810300745db407f803a2f6a03ec01d149501ee00e88da80f300745244073803a294a038c01d17bd01be00e888c80db00745f64067803a286a032c01d15d1018e00e892c80bf00744e8405d803a274a02dc01d17d5016600e8bf680af00745f84053803a2f8a028c01d158d013e00e890a809b007459e4049803a2ce2023c01d057a236a022cf7b0001010e2588000807f007497b403da56e000201ac01d016d00c62548000805b445c000402784a20002012d2cb0001008e24e800080430074449401f945200760288000802f01e420f400f8072005c019400b9bf60002002c001221e182400580070009002e00084e10061001621c8d570dce10f472e800b0806000400782e300ba017c93e80e901da1a540eb807f04660394216801d000a018c12c4005800249f42c08004803b000493e869513560004074927d10c2000493e8649109a27f46d740118cae0002007c0010fb201041fe400b8002017c00f800b0d2a0d0c21e803f01c9002e007843d007e002a007c001132a138426c801b00be10dc021801d221e18f4379400b8002007c026869500910006008811d00ae003c000803d004a0ff4068800e80030004010800f09be00b408e4001823a002c01a80010b26037a007c11d001e002c010802d09c6038a007c0e3001e1964010802b0239003e15e80230022047400780350bc6016403e80b3015203541da402381be00d401185930001008e01a80df0b0e01cc207402180ca02bc08e8053004e0114221802101d2196403380a3011e2e3494480230b72156a022c03500ca011c03282bd008a00440458f82808b008404780a309ca038420580530b3601145728763081e1c3c061805b24ad0086032805f0042011e15e80a4804301bc010804f21ce009c28880e907f9008603784e101ae00440c981690f4e009c32c80471a4e020440b806d21ce0082023c4e101ae064c0b48129082a129c023406f815e0192013c011023a019c013806a80cf0af4032c11d0022009c032840f01d201bc2c3806680cb0194074806f00ce01c4039c0c300c10196029807b01c603a432c8065016901c607480b480cb02a402c8d27150a0024059928880c7032c27780e6808b0ea4022405fa23a1244071405b86560002023c0831525008e0048022808b00ec4d88cbb24ad00f608e8027801e038a00ecd910335001e00e8867000d007600e8027068e0d042004027800200f402280730b26009c03182cd00b60282013c001008a01cc003803d0512009c007800b0b26052a013c007007a0004022807305120074013800a808b011c00e803d008a007401e8085059a027402dc4bb0a29011e00e828e808b029c06082cb001e027201ec01d013e0a3c00e8024804f0b2c063401d803a02e4074800b008e02b200ec007003a0e641a1838f228e0ccc055802705621092013c0570f1a0c0200ec0270002024406780270002024402b801c804f00f400390290dbd001e003840f0026009c074808d019200641a08000804f001c022809f26b5004e003840f008a004c02f841d0032027c013808700b5) (ReplayFast.packedGroup 4 0xfec013805b017a01fc0eb84e920a9008e002801f002e03a42da801b00b602f405f802f005601fc01d807500610066010800305a1004e16180068023000c00380170082175a004c00300420a72001c005003e001c001802500a1000e00185810011000e2c080130a56001c00b80270006102401a4003804e000c319826d0f3600443de808707f620640314013800e004c01680348027001c13680128023000c96c87be8013020400b4007802e001c00c80b311c6008c19c8005000e2384004804111d2003401b91030e8a42ec07480950c5a006c00885a28047001c21d4019800e10ec00380170672001400388e1001201ac03a80e9012a0104474800d0062006a004c007002e03a404a804511d6000c1fd8005000e005c0748095004e238c470802900d5001e01e8019000e00840228aa8800f005c00c803d00822aa4051809b01d22ac401280c70012001c0354019803a008c035803d003200841fd8aac804700e400c4007800a00f400b80e9156229e4011804f15120b145f980b11342002c0034039807200f4010801701d2009c5588a8900060ed201cc039000a11c401e8017013e010404e860514f22a24239806b005e0b4201cc03d007200844d0403d809a024201cc2c5004500c627491208047008c000c0e90001006e01c801a8047))) (q (ReplayFast.packedGroup 3 0xc0254001800a0044013808701860024000801f000602ec00d80130032020c046801500ad00660028027010e007c051847122061d14919875d003202140298a4500e100666818af501260ea402c4013800a0044061801f00060cac02280828013000c00380af014201b404f860500110046061809100650026004802f0592017a004c003000e0b2c0454003804a008400480130022000c2a7806503b2006432e8659008e02d405e8e308033004c01480210006002400c802b0022001403f854f00ca0764011801f08e60172015c02f002d00a600480190022004c001802100ca07642a780170046010c07485b50036) (q (ReplayFast.packedGroup 1 0xfc0df80030136005c04f84710012011400682cb00de366400740098176000c04d80010016027a001c003000e0af40244001803a005c0008011008a) (ReplayFast.packedGroup 0 0x8400382c3000a001c00f80c30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38149 : (runProg 6 (evenMask 217) (s38149,get4 s38149 0) p38149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h87 h90 h93 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4375 u93 93),Z7294,(R u1 Z3 1)⟩,⟨Z1041,Z5287,Z1041,Z1041⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z5663,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,Z4979,(R Z7737 u28 28),Z290⟩,⟨(R Z1365 u28 28),(R Z5380 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z5781,Z2254,Z2254⟩,⟨Z3318,(R Z6538 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z579 76),(R Z5096 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5472,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2430,Z5974,Z2430,Z2430⟩,⟨Z3547,Z6830,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5183 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1826 52),(R Z5571 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2670 52),Z6156,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3800,Z7069,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4707,Z7490,(R u65 Z31 65)⟩,⟨Z1114,(R Z5325 u90 90),Z1114,Z1114⟩,⟨Z2131,Z5681,Z2131,Z2131⟩,⟨Z3018,Z6400,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z5014,Z7793,(R u7 Z337 7)⟩,⟨Z1390,(R (R Z5399 u90 90) u117 117),Z1390,Z1390⟩,⟨Z2280,Z5804,Z2280,Z2280⟩,⟨Z3359,Z6588,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5113 u84 84) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨(R u104 Z2489 104),Z6014,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3635,Z6890,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R Z5202 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u116 116),Z5587,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2686 52),(R Z6196 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3840,Z7191,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),Z7584,(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5342 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2188,Z5701,Z2188,Z2188⟩,⟨(R u121 Z3056 121),Z6436,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5057 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2325,(R Z5832 u117 117),Z2325,Z2325⟩,⟨Z3422,Z6640,Z3422,Z3422⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5131 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1752,(R Z5520 u93 93),Z1752,Z1752⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3675,Z6918,Z3675,Z3675⟩⟩,⟨⟨Z882,(R (R Z5231 u93 93) u117 117),Z882,Z882⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨Z2827,Z6250,Z2827,Z2827⟩,⟨Z3885,Z7229,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z164,(R Z4951 u90 90),Z7674,Z164⟩,⟨(R Z1207 u23 23),(R Z5358 u90 90),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2234,Z5755,Z2234,Z2234⟩,⟨(R u126 Z3204 126),(R Z6496 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5078 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1578 u23 23),Z5432,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u126 Z2393 126),(R Z5863 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6732,Z3489,Z3489⟩⟩,⟨⟨Z691,(R Z5158 u84 84),Z691,Z691⟩,⟨Z1788,(R Z5544 u93 93),Z1788,Z1788⟩,⟨Z2651,Z6110,Z2651,Z2651⟩,⟨Z3737,(R Z6994 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z943 u23 23),Z5251,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 Z1965 104),Z5636,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6308,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨(R Z4263 u90 90),Z7262,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4399 u93 93),(R Z7322 u28 28),(R u1 Z7 1)⟩,⟨(R Z1049 u23 23),Z5298,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2086 57),(R Z5668 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4985,(R Z7750 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨Z1372,(R Z5384 u90 90),Z1372,Z1372⟩,⟨(R Z2266 u12 12),Z5788,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3323,(R Z6548 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z583 76),(R Z5101 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5984,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3569,Z6856,Z3569,Z3569⟩⟩,⟨⟨Z774,(R (R Z5189 u84 84) u117 117),Z774,Z774⟩,⟨Z1833,(R Z5575 u93 93),Z1833,Z1833⟩,⟨(R u52 Z2674 52),Z6172,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3806,(R Z7097 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R Z4908 u84 84),(R Z7502 u28 28),Z35⟩,⟨(R Z1124 u94 94),(R (R Z5330 u90 90) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5687,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6408,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z5032 u117 117),Z7814,Z387⟩,⟨(R u76 Z1426 76),(R Z5403 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2284 76),Z5810,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,Z6602,Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z5118 u84 84),Z599,Z599⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨(R Z2503 u128 128),Z6028,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,Z6894,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5592,Z1879,Z1879⟩,⟨(R u52 Z2692 52),Z6204,(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3859,Z7196,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4939 u90 90),(R Z7591 u28 28),(R u65 Z68 65)⟩,⟨Z1193,(R Z5346 u90 90),Z1193,Z1193⟩,⟨Z2198,Z5705,Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z6450,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z460,(R Z5064 u84 84),Z460,Z460⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5419 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2342,Z5838,Z2342,Z2342⟩,⟨Z3428,Z6652,Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z5135 u84 84),Z652,Z652⟩,⟨Z1757,(R Z5524 u93 93),Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z6064 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3710,Z6932,Z3710,Z3710⟩⟩,⟨⟨Z909,Z5235,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z5616,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,Z6260,Z2836,Z2836⟩,⟨Z4069,Z7235,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4967 u93 93),(R Z7690 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1223,(R Z5362 u90 90),Z1223,Z1223⟩,⟨Z2238,Z5759,Z2238,Z2238⟩,⟨Z3211,Z6504,Z3211,Z3211⟩⟩,⟨⟨Z519,(R (R Z5082 u84 84) u90 90),Z519,Z519⟩,⟨(R u87 Z1588 87),Z5437,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨Z3501,Z6764,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),(R Z5163 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1794,(R Z5550 u93 93),Z1794,Z1794⟩,⟨Z2657,Z6120,Z2657,Z2657⟩,⟨Z3752,Z7038,Z3752,Z3752⟩⟩,⟨⟨Z971,Z5255,Z971,Z971⟩,⟨(R u7 Z1990 7),Z5641,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2914 104),Z6316,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4279 u90 90),Z7269,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4415 u93 93),(R Z7449 u28 28),(R u1 Z14 1)⟩,⟨(R u30 Z1078 30),(R Z5307 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2115 121),Z5672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z6370,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4990,Z7769,(R u7 Z304 7)⟩,⟨Z1377,(R Z5388 u90 90),Z1377,Z1377⟩,⟨Z2271,Z5794,Z2271,Z2271⟩,⟨Z3337,(R Z6566 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5105 u84 84) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3606,Z6878,Z3606,Z3606⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5194 u90 90) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1846,(R Z5579 u93 93),Z1846,Z1846⟩,⟨(R u52 Z2678 52),Z6180,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3823,Z7157,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4918 u84 84),(R Z7522 u28 28),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5334 u90 90) u93 93),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2164,Z5692,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z5042,Z7837,(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5407 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2288 76),Z5816,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3386,Z6614,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z5122 u84 84),Z609,Z609⟩,⟨Z1736,(R Z5512 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2535 121),Z6036,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z6900,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),Z5217,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6220,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3864,(R Z7205 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z87,(R Z4943 u90 90),Z7601,Z87⟩,⟨Z1197,(R Z5350 u90 90),Z1197,Z1197⟩,⟨Z2217,Z5710,Z2217,Z2217⟩,⟨(R (R Z3119 u116 116) u128 128),Z6460,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5069 u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1554,(R Z5423 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z5846,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z6672,Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z5146 u84 84),Z663,Z663⟩,⟨Z1761,(R (R Z5528 u93 93) u117 117),Z1761,Z1761⟩,⟨(R u52 Z2616 52),Z6080,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3718,(R Z6949 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5242,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),Z5622,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2848 u23 23),Z6280,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R Z4147 u84 84),Z7244,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4971 u93 93),Z7711,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5369 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5770 u117 117),Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z6512,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R (R Z5086 u84 84) u90 90),Z535,Z535⟩,⟨(R u30 Z1608 30),Z5445,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2415,Z5956,Z2415,Z2415⟩,⟨Z3517,Z6795,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z5172 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5558 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2661 u116 116),Z6128,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,Z7044,Z3759,Z3759⟩⟩,⟨⟨(R u52 Z977 52),Z5265,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1996 7),Z5646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6324,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4295 u90 90),Z7275,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4543,Z7473,(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5313 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z5677,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4997,Z7779,(R u7 Z315 7)⟩,⟨Z1386,(R Z5395 u90 90),Z1386,Z1386⟩,⟨Z2276,(R Z5798 u117 117),Z2276,Z2276⟩,⟨Z3352,Z6574,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5109 u84 84) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2482 104),Z6000,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3613,Z6886,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z803 76),(R Z5198 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1855 104),(R (R Z5583 u93 93) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u52 Z2682 52),Z6188,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3833,Z7173,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4924,Z7553,(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5338 u90 90) u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2183,Z5696,Z2183,Z2183⟩,⟨(R u121 Z3046 121),Z6424,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5049,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5411 u90 90),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z6626,Z3413,Z3413⟩⟩,⟨⟨Z623,(R Z5126 u84 84),Z623,Z623⟩,⟨Z1744,(R Z5516 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z6907 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z866,(R Z5227 u93 93),Z866,Z866⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5603,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2816 126),Z6236,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R Z7217 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4947 u90 90),Z7639,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1201,(R Z5354 u90 90),Z1201,Z1201⟩,⟨Z2226,Z5736,Z2226,Z2226⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6480,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1566,(R (R Z5427 u93 93) u117 117),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5854,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z6708,Z3470,Z3470⟩⟩,⟨⟨Z683,(R Z5152 u84 84),Z683,Z683⟩,⟨Z1765,(R Z5537 u93 93),Z1765,Z1765⟩,⟨(R u52 Z2623 52),Z6100,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3729,Z6978,Z3729,Z3729⟩⟩,⟨⟨Z926,Z5246,Z926,Z926⟩,⟨Z1960,Z5631,Z1960,Z1960⟩,⟨Z2856,Z6298,Z2856,Z2856⟩,⟨Z4211,(R Z7253 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4975 u93 93) u117 117),Z7727,Z267⟩,⟨Z1341,(R Z5376 u90 90),Z1341,Z1341⟩,⟨Z2247,Z5774,Z2247,Z2247⟩,⟨(R Z3259 u128 128),Z6524,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5090 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1638,Z5449,Z1638,Z1638⟩,⟨Z2425,Z5964,Z2425,Z2425⟩,⟨Z3524,(R Z6808 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5178 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z5565 u93 93),Z1818,Z1818⟩,⟨Z2665,Z6136,Z2665,Z2665⟩,⟨Z3778,Z7055,Z3778,Z3778⟩⟩,⟨⟨(R u52 Z986 52),Z5275,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z2070 104),Z5650,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6338,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4307 u90 90),Z7282,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4383 u93 93),Z7298,(R u1 Z4 1)⟩,⟨(R Z1044 u23 23),Z5289,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5665,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4980,(R Z7742 u28 28),Z292⟩,⟨Z1368,(R Z5381 u90 90),Z1368,Z1368⟩,⟨Z2256,Z5782,Z2256,Z2256⟩,⟨Z3319,(R Z6542 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z580 76),(R Z5097 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5474,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2433,Z5976,Z2433,Z2433⟩,⟨Z3548,(R Z6839 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z5184 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z5572 u93 93),Z1827,Z1827⟩,⟨(R u52 Z2671 52),Z6160,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3801,Z7075,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4904 u84 84),(R Z7491 u28 28),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5327 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2136,Z5682,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6402,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5019,Z7799,(R u7 Z339 7)⟩,⟨Z1391,(R Z5400 u90 90),Z1391,Z1391⟩,⟨(R u76 Z2281 76),Z5805,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z6590,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5114 u84 84) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1712,(R Z5503 u117 117),Z1712,Z1712⟩,⟨(R u104 Z2491 104),Z6016,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3637,(R Z6891 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z823 1),(R Z5203 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R u52 Z2689 52),Z6198,(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3841,Z7193,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R Z7588 u28 28),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5343 u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2189,(R Z5702 u117 117),Z2189,Z2189⟩,⟨(R u121 Z3057 121),Z6440,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,(R Z5058 u84 84),Z436,Z436⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5416 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2334,(R Z5834 u117 117),Z2334,Z2334⟩,⟨Z3424,Z6642,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5132 u84 84),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1753,(R Z5521 u93 93),Z1753,Z1753⟩,⟨Z2605,Z6058,Z2605,Z2605⟩,⟨Z3677,Z6919,Z3677,Z3677⟩⟩,⟨⟨Z885,(R Z5232 u93 93),Z885,Z885⟩,⟨Z1931,(R Z5613 u117 117),Z1931,Z1931⟩,⟨Z2828,Z6252,Z2828,Z2828⟩,⟨Z3886,Z7231,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4952 u93 93),Z7682,(R Z165 u12 12)⟩,⟨(R u87 Z1210 87),(R (R Z5359 u90 90) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2235,Z5756,Z2235,Z2235⟩,⟨(R u126 Z3205 126),Z6498,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5079 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1579 u23 23),Z5433,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u126 Z2394 126),(R Z5864 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z6733,Z3491,Z3491⟩⟩,⟨⟨Z693,(R Z5159 u84 84),Z693,Z693⟩,⟨Z1789,(R (R Z5547 u93 93) u117 117),Z1789,Z1789⟩,⟨Z2652,Z6112,Z2652,Z2652⟩,⟨Z3738,(R Z6997 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z958,Z5252,Z958,Z958⟩,⟨(R u104 Z1966 104),Z5637,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2878,(R Z6310 u28 28),Z2878,Z2878⟩,⟨(R Z4267 u90 90),Z7264,(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4403 u93 93),Z7384,(R u1 Z9 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5301,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5669,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4986,(R Z7753 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1373,(R Z5385 u90 90),Z1373,Z1373⟩,⟨(R Z2267 u12 12),Z5790,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3324,(R Z6554 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5102 u84 84) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1666 1),Z5480,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5986,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3572,Z6859,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R Z5190 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1834 52),(R Z5576 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2675 52),Z6174,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3808,Z7114,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4909 u84 84),Z7508,(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R (R Z5331 u90 90) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5688,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6410 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5034,Z7819,(R u1 Z389 1)⟩,⟨Z1427,(R (R Z5404 u90 90) u117 117),Z1427,Z1427⟩,⟨Z2285,(R Z5813 u117 117),Z2285,Z2285⟩,⟨Z3382,Z6604,Z3382,Z3382⟩⟩,⟨⟨Z602,(R Z5119 u84 84),Z602,Z602⟩,⟨Z1729,(R Z5509 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z5207 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z5593,Z1885,Z1885⟩,⟨Z2735,Z6206,Z2735,Z2735⟩,⟨Z3860,Z7198,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4940 u90 90),(R Z7593 u28 28),(R u65 Z69 65)⟩,⟨Z1194,(R Z5347 u90 90),Z1194,Z1194⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨Z3071,Z6452,Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),(R Z5065 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2344,Z5841,Z2344,Z2344⟩,⟨Z3430,Z6658,Z3430,Z3430⟩⟩,⟨⟨Z653,(R Z5136 u84 84),Z653,Z653⟩,⟨Z1758,(R Z5525 u93 93),Z1758,Z1758⟩,⟨Z2611,Z6068,Z2611,Z2611⟩,⟨Z3712,Z6933,Z3712,Z3712⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5236,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5617,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2837,Z6264,Z2837,Z2837⟩,⟨(R Z4121 u84 84),Z7240,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4968 u93 93),(R Z7693 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5363 u90 90),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2239,Z5761,Z2239,Z2239⟩,⟨Z3231,Z6506,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5083 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u87 Z1597 87),Z5438,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2407,(R Z5869 u117 117),Z2407,Z2407⟩,⟨Z3503,Z6775,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),(R Z5167 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1799,(R Z5554 u93 93),Z1799,Z1799⟩,⟨Z2658,Z6122,Z2658,Z2658⟩,⟨Z3754,Z7041,Z3754,Z3754⟩⟩,⟨⟨Z973,Z5256,Z973,Z973⟩,⟨(R u7 Z1992 7),Z5642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2920 104),Z6318,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4283 u90 90),Z7271,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4453 u117 117),Z7464,(R u1 Z15 1)⟩,⟨Z1079,(R Z5308 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5673,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6374,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4994,Z7772,(R u7 Z306 7)⟩,⟨Z1379,(R Z5389 u90 90),Z1379,Z1379⟩,⟨(R u76 Z2272 76),Z5795,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5106 u84 84) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1694 65),(R Z5495 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z5994,Z2461,Z2461⟩,⟨Z3609,Z6880,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z796 76),(R Z5195 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1848,(R Z5580 u93 93),Z1848,Z1848⟩,⟨(R u52 Z2679 52),Z6182,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3824,Z7159,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4919 u84 84),(R Z7523 u28 28),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5335 u90 90) u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2171,Z5693,Z2171,Z2171⟩,⟨(R u57 Z3033 57),Z6418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5045,Z7839,(R u65 Z418 65)⟩,⟨(R u30 Z1449 30),(R (R Z5408 u90 90) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2289,Z5817,Z2289,Z2289⟩,⟨Z3388,Z6616,Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R Z5123 u84 84) u117 117),Z615,Z615⟩,⟨Z1740,(R Z5513 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z6902,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),Z5221,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z5597,Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z6224,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3866,Z7208,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4944 u90 90),Z7619,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1198,(R Z5351 u90 90),Z1198,Z1198⟩,⟨Z2220,Z5715,Z2220,Z2220⟩,⟨(R Z3120 u128 128),Z6464,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z473,(R Z5070 u84 84),Z473,Z473⟩,⟨Z1557,(R Z5424 u93 93),Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z5848 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z6690,Z3446,Z3446⟩⟩,⟨⟨(R u30 Z669 30),(R Z5148 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1762,(R Z5529 u93 93),Z1762,Z1762⟩,⟨(R u52 Z2618 52),Z6086,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3719,Z6955,Z3719,Z3719⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5243 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z5623,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2849 u23 23),Z6284,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨(R Z4187 u84 84),Z7245,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨Z247,(R Z4972 u93 93),Z7714,Z247⟩,⟨(R u121 Z1277 121),(R Z5371 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z5771,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),Z6518,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5087 u84 84) u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1614,Z5446,Z1614,Z1614⟩,⟨Z2417,Z5958,Z2417,Z2417⟩,⟨Z3519,(R Z6796 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z5173 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u67 67),(R Z5561 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2662 u116 116),(R Z6130 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,Z7049,Z3760,Z3760⟩⟩,⟨⟨(R u52 Z980 52),Z5266,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1997 7),(R Z5647 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6326,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4297 u90 90) u117 117),Z7277,(R (R Z4297 u90 90) u117 117),(R (R Z4297 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4555,Z7475,(R u65 Z21 65)⟩,⟨Z1105,(R Z5314 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6386,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5000,Z7781,(R (R u7 Z317 7) u23 23)⟩,⟨Z1387,(R Z5396 u90 90),Z1387,Z1387⟩,⟨(R u76 Z2277 76),Z5799,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3353,Z6576,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5110 u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1701 65),(R Z5499 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2484,Z6002,Z2484,Z2484⟩,⟨Z3620,Z6887,Z3620,Z3620⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5199 u90 90),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u104 Z1857 104),(R Z5584 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2683 52),Z6190,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3835,Z7179,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4925,(R Z7568 u28 28),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5339 u90 90) u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2185,(R Z5698 u117 117),Z2185,Z2185⟩,⟨(R u121 Z3047 121),Z6426,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5052 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5412 u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5829,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z6628,Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z5128 u84 84),Z625,Z625⟩,⟨Z1746,(R (R Z5517 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3671,Z6910,Z3671,Z3671⟩⟩,⟨⟨Z875,(R Z5228 u93 93),Z875,Z875⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5607,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2818 126),Z6240,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7223,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4948 u90 90) u117 117),(R Z7645 u28 28),Z141⟩,⟨(R Z1203 u23 23),(R Z5355 u90 90),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2228,Z5741,Z2228,Z2228⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R (R Z5075 u84 84) u90 90),Z484,Z484⟩,⟨Z1569,(R Z5429 u93 93),Z1569,Z1569⟩,⟨(R u126 Z2388 126),Z5855,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z6713,Z3471,Z3471⟩⟩,⟨⟨Z685,(R Z5154 u84 84),Z685,Z685⟩,⟨Z1771,(R (R Z5538 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2625,Z6102,Z2625,Z2625⟩,⟨Z3732,(R Z6982 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R Z938 u23 23),Z5247,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 Z1961 104),Z5632,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u87 Z2858 87),Z6300,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z4231,Z7257,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z268,(R Z4976 u93 93),Z7729,Z268⟩,⟨Z1358,(R Z5377 u90 90),Z1358,Z1358⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R Z3260 u128 128),Z6532,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z5092 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1649,Z5452,Z1649,Z1649⟩,⟨Z2426,Z5968,Z2426,Z2426⟩,⟨Z3525,Z6809,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R Z5180 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5567 u93 93),Z1820,Z1820⟩,⟨(R u52 Z2667 52),Z6138,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3780,Z7061,Z3780,Z3780⟩⟩,⟨⟨(R u52 Z989 52),Z5278,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z2073 104),Z5651,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2949 121),Z6340,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4313 u93 93),Z7289,(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4387 u93 93),Z7300,(R u1 Z5 1)⟩,⟨(R Z1046 u23 23),Z5290,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),Z5666,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z293,Z4981,(R Z7744 u28 28),Z293⟩,⟨Z1369,(R Z5382 u90 90),Z1369,Z1369⟩,⟨Z2259,(R Z5784 u117 117),Z2259,Z2259⟩,⟨Z3320,(R Z6544 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5098 u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5476,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2439,Z5978,Z2439,Z2439⟩,⟨Z3550,(R Z6844 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z758,(R Z5185 u84 84),Z758,Z758⟩,⟨(R u52 Z1828 52),(R (R Z5573 u93 93) u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2672 52),Z6166,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3803,Z7078,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4905 u84 84) u90 90),Z7494,(R u65 Z33 65)⟩,⟨Z1121,(R (R Z5328 u90 90) u93 93),Z1121,Z1121⟩,⟨Z2140,Z5685,Z2140,Z2140⟩,⟨(R u57 Z3020 57),Z6404,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5022,Z7802,(R u7 Z340 7)⟩,⟨Z1392,(R Z5401 u90 90),Z1392,Z1392⟩,⟨Z2282,Z5806,Z2282,Z2282⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z597 76),(R Z5115 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1723,(R Z5505 u117 117),Z1723,Z1723⟩,⟨(R u104 Z2495 104),Z6018,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3641,Z6892,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5204 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1873,Z5590,Z1873,Z1873⟩,⟨(R u52 Z2690 52),Z6200,(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3854,Z7194,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4937 u90 90),(R Z7589 u28 28),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),(R Z5344 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2194,(R Z5703 u117 117),Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z6446,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R Z5059 u84 84) u93 93),Z440,Z440⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5417 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2336,Z5836,Z2336,Z2336⟩,⟨Z3425,Z6644,Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5133 u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1754,(R Z5522 u93 93),Z1754,Z1754⟩,⟨(R Z2607 u116 116),Z6060,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3707,Z6925,Z3707,Z3707⟩⟩,⟨⟨Z887,(R Z5233 u93 93),Z887,Z887⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5614,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2830,(R Z6254 u28 28),Z2830,Z2830⟩,⟨(R Z4059 u90 90),Z7232,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4964,Z7684,(R Z166 u12 12)⟩,⟨(R u87 Z1212 87),(R Z5360 u90 90),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2236,(R Z5757 u117 117),Z2236,Z2236⟩,⟨(R u126 Z3207 126),Z6500,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5080 u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u87 Z1584 87),Z5434,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2401,(R Z5865 u117 117),Z2401,Z2401⟩,⟨Z3498,Z6735,Z3498,Z3498⟩⟩,⟨⟨Z696,(R Z5160 u84 84),Z696,Z696⟩,⟨Z1790,(R Z5548 u93 93),Z1790,Z1790⟩,⟨Z2655,Z6114,Z2655,Z2655⟩,⟨Z3739,Z7018,Z3739,Z3739⟩⟩,⟨⟨(R u87 Z961 87),Z5253,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨(R u52 Z2885 52),(R Z6312 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4271 u90 90),Z7266,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4405 u93 93) u117 117),(R Z7413 u28 28),(R u1 Z12 1)⟩,⟨Z1076,(R Z5303 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R Z6364 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4987 u117 117),(R Z7755 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨Z1375,(R (R Z5386 u90 90) u117 117),Z1375,Z1375⟩,⟨Z2269,Z5791,Z2269,Z2269⟩,⟨Z3326,(R Z6558 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5103 u84 84) u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),(R Z5484 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5988,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3574,Z6865,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u12 12),(R Z5192 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1838 52),(R (R Z5577 u93 93) u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2676 52),Z6176,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3818,Z7124,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u84 84),(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),(R (R Z5332 u90 90) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5689 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6412 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5035,Z7827,(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z5405 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2286 76),Z5814,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3384,Z6606,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z5120 u84 84),Z605,Z605⟩,⟨Z1734,(R Z5510 u93 93),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5594 u117 117),Z1888,Z1888⟩,⟨(R (R Z2740 u54 54) u61 61),Z6208,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7199,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4941 u90 90),(R Z7594 u28 28),(R u65 Z70 65)⟩,⟨Z1195,(R (R Z5348 u90 90) u117 117),Z1195,Z1195⟩,⟨Z2210,Z5707,Z2210,Z2210⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6456 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5067 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5421 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2345,Z5842,Z2345,Z2345⟩,⟨Z3441,Z6660,Z3441,Z3441⟩⟩,⟨⟨Z654,(R Z5137 u84 84),Z654,Z654⟩,⟨Z1759,(R Z5526 u93 93),Z1759,Z1759⟩,⟨(R Z2612 u116 116),Z6070,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3713,Z6939,Z3713,Z3713⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5237,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),Z5618,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2839,Z6268,Z2839,Z2839⟩,⟨(R Z4123 u84 84),Z7241,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4969 u93 93),Z7701,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z5768,Z2240,Z2240⟩,⟨(R (R Z3232 u61 61) u64 64),Z6508,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5439 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2412,(R Z5871 u117 117),Z2412,Z2412⟩,⟨Z3505,Z6789,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5168 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,(R (R Z5555 u93 93) u117 117),Z1805,Z1805⟩,⟨Z2659,Z6124,Z2659,Z2659⟩,⟨Z3756,Z7042,Z3756,Z3756⟩⟩,⟨⟨(R u52 Z974 52),Z5257,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1993 7),Z5644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6320,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4287 u90 90),Z7272,(R Z4287 u90 90),(R Z4287 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4473,Z7467,(R u1 Z16 1)⟩,⟨Z1082,(R Z5309 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z5674,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6376,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4995,Z7775,(R u7 Z308 7)⟩,⟨Z1381,(R Z5390 u90 90),Z1381,Z1381⟩,⟨Z2274,Z5796,Z2274,Z2274⟩,⟨Z3341,Z6570,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5107 u84 84) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1695 65),Z5496,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5996,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z797 76),(R Z5196 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1849 104),(R (R Z5581 u93 93) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u52 Z2680 52),Z6184,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3825,Z7162,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4921 u90 90),(R Z7524 u28 28),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2177,(R Z5694 u117 117),Z2177,Z2177⟩,⟨(R u57 Z3034 57),Z6420,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5047 u117 117),Z7850,(R u65 Z421 65)⟩,⟨(R u30 Z1450 30),(R Z5409 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨Z3390,Z6618,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z5124 u84 84),Z620,Z620⟩,⟨Z1741,(R Z5514 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6042,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6904,Z3663,Z3663⟩⟩,⟨⟨Z859,(R Z5222 u93 93),Z859,Z859⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6230,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,Z7211,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4945 u90 90),Z7627,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1199,(R Z5352 u90 90),Z1199,Z1199⟩,⟨Z2222,Z5718,Z2222,Z2222⟩,⟨(R Z3121 u116 116),Z6468,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5071 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1560,(R Z5425 u93 93),Z1560,Z1560⟩,⟨(R u126 Z2382 126),(R Z5849 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z6698,Z3447,Z3447⟩⟩,⟨⟨Z679,(R Z5150 u84 84),Z679,Z679⟩,⟨Z1763,(R Z5530 u93 93),Z1763,Z1763⟩,⟨(R u52 Z2619 52),Z6090,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3725,(R Z6961 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z917,Z5244,Z917,Z917⟩,⟨Z1957,Z5624,Z1957,Z1957⟩,⟨(R Z2850 u23 23),Z6292,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R Z4191 u90 90),Z7247,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z259,(R Z4973 u93 93),Z7717,Z259⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5373 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2244,Z5772,Z2244,Z2244⟩,⟨Z3257,Z6520,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5088 u84 84) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u30 Z1620 30),Z5447,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2418,Z5960,Z2418,Z2418⟩,⟨Z3521,Z6803,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z5176 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5562 u93 93) u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2663 u116 116),(R Z6132 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,Z7052,Z3762,Z3762⟩⟩,⟨⟨Z982,Z5268,Z982,Z982⟩,⟨(R u104 Z2067 104),(R Z5648 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2946 57),Z6328,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4299 u90 90) u117 117),Z7279,(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4603,Z7483,(R u65 Z22 65)⟩,⟨Z1108,(R (R Z5323 u90 90) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z5679,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6390,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5010,Z7783,(R u7 Z335 7)⟩,⟨Z1388,(R Z5397 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2278 76),Z5800,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,Z6580,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1703 65),Z5500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2485 104),Z6004,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3632,Z6888,Z3632,Z3632⟩⟩,⟨⟨Z811,(R Z5200 u90 90),Z811,Z811⟩,⟨Z1859,(R Z5585 u93 93),Z1859,Z1859⟩,⟨(R u52 Z2684 52),Z6192,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3837,Z7189,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4929,(R Z7578 u28 28),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5340 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2186,Z5699,Z2186,Z2186⟩,⟨(R u121 Z3048 121),Z6428,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5054,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5413 u90 90) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5830,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3417,Z6632,Z3417,Z3417⟩⟩,⟨⟨Z632,(R Z5129 u84 84),Z632,Z632⟩,⟨Z1749,(R Z5518 u93 93),Z1749,Z1749⟩,⟨(R u52 Z2576 52),Z6052,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3672,Z6911,Z3672,Z3672⟩⟩,⟨⟨Z877,(R Z5229 u93 93),Z877,Z877⟩,⟨(R (R Z1922 u69 69) u117 117),Z5608,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2825,Z6244,Z2825,Z2825⟩,⟨Z3882,Z7227,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4949 u90 90),(R Z7648 u28 28),(R Z162 u12 12)⟩,⟨(R Z1205 u23 23),(R Z5356 u90 90),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2230,Z5753,Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z6492,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5076 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1574 u23 23),(R Z5430 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u126 Z2390 126),Z5856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z6715,Z3472,Z3472⟩⟩,⟨⟨Z687,(R Z5155 u84 84),Z687,Z687⟩,⟨Z1773,(R Z5540 u93 93),Z1773,Z1773⟩,⟨Z2632,Z6104,Z2632,Z2632⟩,⟨Z3733,Z6988,Z3733,Z3733⟩⟩,⟨⟨(R Z940 u23 23),Z5248,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u104 Z1962 104),Z5633,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u87 Z2860 87),Z6304,(R u87 Z2860 87),(R u87 Z2860 87)⟩,⟨Z4243,Z7258,Z4243,Z4243⟩⟩⟩,⟨⟨⟨Z269,(R Z4977 u93 93),(R Z7733 u28 28),Z269⟩,⟨(R Z1363 u28 28),(R (R Z5378 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z5777,Z2250,Z2250⟩,⟨Z3263,(R Z6534 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z577 76),(R Z5094 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1653 u94 94),Z5453,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2427,Z5970,Z2427,Z2427⟩,⟨Z3545,Z6815,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z5181 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1821 52),(R (R Z5568 u93 93) u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2668 52),Z6148,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3782,Z7064,Z3782,Z3782⟩⟩,⟨⟨Z1023,Z5280,Z1023,Z1023⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5652,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4369 u93 93),Z7291,(R Z4369 u93 93),(R Z4369 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4391 u93 93),Z7303,(R u1 Z6 1)⟩,⟨(R Z1047 u23 23),Z5296,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4983,(R Z7748 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨Z1370,(R Z5383 u90 90),Z1370,Z1370⟩,⟨(R Z2264 u12 12),Z5786,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3322,(R Z6546 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z582 76),(R Z5100 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R Z2448 u103 103),Z5980,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3568,Z6852,Z3568,Z3568⟩⟩,⟨⟨Z772,(R Z5186 u84 84),Z772,Z772⟩,⟨(R u52 Z1832 52),(R Z5574 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2673 52),Z6168,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3805,Z7096,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4907 u84 84) u93 93),Z7498,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1123 u94 94),(R (R Z5329 u90 90) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,Z5686,Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z6406,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z5027,Z7812,(R u7 Z342 7)⟩,⟨Z1393,(R Z5402 u90 90),Z1393,Z1393⟩,⟨(R u76 Z2283 76),Z5809,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z598 76),(R Z5117 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1724,Z5507,Z1724,Z1724⟩,⟨(R u104 Z2498 104),Z6020,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3642,Z6893,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z5205 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z5591,Z1874,Z1874⟩,⟨(R u52 Z2691 52),Z6202,(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨Z3858,Z7195,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4938 u90 90) u93 93),(R Z7590 u28 28),(R u65 Z67 65)⟩,⟨Z1182,(R Z5345 u90 90),Z1182,Z1182⟩,⟨Z2196,(R Z5704 u117 117),Z2196,Z2196⟩,⟨(R u121 Z3059 121),Z6448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R Z5061 u84 84),Z459,Z459⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨Z3427,Z6650,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5134 u84 84) u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1755,(R Z5523 u93 93),Z1755,Z1755⟩,⟨(R Z2608 u116 116),(R Z6062 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3708,Z6928,Z3708,Z3708⟩⟩,⟨⟨Z897,(R Z5234 u93 93),Z897,Z897⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5615,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2833,(R Z6256 u28 28),Z2833,Z2833⟩,⟨(R Z4067 u93 93),Z7234,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4966 u93 93),(R Z7688 u28 28),(R u76 Z182 76)⟩,⟨(R u87 Z1217 87),(R Z5361 u90 90),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2237,Z5758,Z2237,Z2237⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6502,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5081 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1586,Z5435,Z1586,Z1586⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,⟨Z3500,Z6737,Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),(R Z5162 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,(R Z5549 u93 93),Z1791,Z1791⟩,⟨Z2656,Z6118,Z2656,Z2656⟩,⟨Z3750,Z7023,Z3750,Z3750⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5254 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1975,Z5640,Z1975,Z1975⟩,⟨(R u104 Z2907 104),Z6314,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4275 u90 90),Z7268,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4407 u93 93) u117 117),Z7430,(R u1 Z13 1)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z5671,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4989,(R Z7758 u28 28),(R Z298 u69 69)⟩,⟨Z1376,(R Z5387 u90 90),Z1376,Z1376⟩,⟨Z2270,Z5793,Z2270,Z2270⟩,⟨Z3328,(R Z6560 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5104 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1689 65),Z5487,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5990 u28 28),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3579,Z6870,Z3579,Z3579⟩⟩,⟨⟨Z782,(R Z5193 u90 90),Z782,Z782⟩,⟨(R u104 Z1845 104),(R Z5578 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u52 Z2677 52),Z6178,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3821,Z7127,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4916 u84 84),Z7518,(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),(R (R Z5333 u90 90) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5691,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6414,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5040,Z7829,(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R Z5406 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),Z5815,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3385,Z6608,Z3385,Z3385⟩⟩,⟨⟨Z606,(R Z5121 u84 84),Z606,Z606⟩,⟨Z1735,(R Z5511 u93 93),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6034,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z6898,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),Z5216,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5595,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6212,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,Z7201,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u90 90),(R Z7596 u28 28),(R u65 Z71 65)⟩,⟨Z1196,(R Z5349 u90 90),Z1196,Z1196⟩,⟨Z2212,Z5708,Z2212,Z2212⟩,⟨(R (R Z3118 u116 116) u128 128),Z6458,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5068 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z5422 u93 93),Z1553,Z1553⟩,⟨Z2346,Z5845,Z2346,Z2346⟩,⟨Z3443,Z6664,Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z5143 u84 84),Z657,Z657⟩,⟨Z1760,(R Z5527 u93 93),Z1760,Z1760⟩,⟨Z2613,Z6076,Z2613,Z2613⟩,⟨Z3716,Z6942,Z3716,Z3716⟩⟩,⟨⟨(R Z913 u84 84),Z5240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1952 104),Z5619,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2842,Z6272,Z2842,Z2842⟩,⟨(R (R Z4127 u84 84) u90 90),Z7242,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4970 u93 93),Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5367 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5769,Z2241,Z2241⟩,⟨(R (R Z3233 u61 61) u64 64),Z6510,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5085 u84 84) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨Z2413,Z5872,Z2413,Z2413⟩,⟨Z3506,Z6793,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),(R Z5171 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5557 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2660 u116 116),Z6126,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3758,(R Z7043 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z976,Z5263,Z976,Z976⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6322,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4291 u90 90),Z7274,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4531,Z7470,(R u1 Z17 1)⟩,⟨Z1088,Z5310,Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z5676 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z6378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4996,Z7778,(R u7 Z311 7)⟩,⟨Z1384,(R (R Z5393 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u76 Z2275 76),Z5797,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5108 u84 84) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5998,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩,⟨⟨Z800,(R Z5197 u90 90),Z800,Z800⟩,⟨(R u104 Z1851 104),(R (R Z5582 u93 93) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2681 52),Z6186,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3830,Z7171,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4923 u93 93),(R Z7527 u28 28),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5337 u90 90) u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2180,Z5695,Z2180,Z2180⟩,⟨(R u121 Z3045 121),Z6422,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5048,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1455 30),(R Z5410 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2310,Z5827,Z2310,Z2310⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩,⟨⟨Z621,(R Z5125 u84 84),Z621,Z621⟩,⟨Z1743,(R Z5515 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z6905,Z3665,Z3665⟩⟩,⟨⟨Z864,(R Z5223 u93 93),Z864,Z864⟩,⟨(R (R Z1919 u69 69) u103 103),Z5602,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z2815 126),Z6232,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,Z7216,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4946 u90 90),(R Z7633 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1200,(R Z5353 u90 90),Z1200,Z1200⟩,⟨Z2224,Z5723,Z2224,Z2224⟩,⟨(R (R Z3123 u116 116) u128 128),Z6472,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5072 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1563,(R Z5426 u93 93),Z1563,Z1563⟩,⟨(R u126 Z2384 126),Z5852,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6700,Z3469,Z3469⟩⟩,⟨⟨Z680,(R Z5151 u84 84),Z680,Z680⟩,⟨Z1764,(R Z5531 u93 93),Z1764,Z1764⟩,⟨(R u52 Z2620 52),Z6092,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3727,(R Z6972 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z919,Z5245,Z919,Z919⟩,⟨Z1959,(R Z5628 u117 117),Z1959,Z1959⟩,⟨(R Z2851 u23 23),Z6294,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨(R Z4199 u93 93),(R Z7248 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨Z263,(R Z4974 u93 93),Z7719,Z263⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5375 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,Z5773,Z2245,Z2245⟩,⟨(R Z3258 u128 128),Z6522,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5089 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1637,Z5448,Z1637,Z1637⟩,⟨Z2423,Z5962,Z2423,Z2423⟩,⟨Z3522,Z6807,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R Z5177 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5564 u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2664 u116 116),Z6134,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,Z7054,Z3763,Z3763⟩⟩,⟨⟨(R u52 Z983 52),Z5270,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u104 Z2068 104),(R Z5649 u117 117),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2947 57),Z6336,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4303 u90 90),Z7280,(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,Z7485,(R u65 Z23 65)⟩,⟨Z1112,(R Z5324 u90 90),Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6398,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z5012,Z7791,(R u7 Z336 7)⟩,⟨Z1389,(R Z5398 u90 90),Z1389,Z1389⟩,⟨Z2279,Z5802,Z2279,Z2279⟩,⟨Z3357,Z6586,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5112 u84 84) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1704 65),Z5501,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6008,Z2487,Z2487⟩,⟨Z3633,Z6889,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R Z5201 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1862 104),(R Z5586 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2685 52),(R Z6194 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3839,Z7190,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4931,Z7579,(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5341 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2187,Z5700,Z2187,Z2187⟩,⟨(R u121 Z3055 121),Z6434,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5056,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5414 u90 90) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5831,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3420,Z6638,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5130 u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1750,(R Z5519 u93 93),Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),Z6054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,Z6913,Z3674,Z3674⟩⟩,⟨⟨Z879,(R Z5230 u93 93),Z879,Z879⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5610,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2826,Z6248,Z2826,Z2826⟩,⟨Z3883,(R Z7228 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4950 u90 90),Z7669,(R Z163 u12 12)⟩,⟨(R Z1206 u23 23),(R Z5357 u90 90),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨(R u126 Z3198 126),(R Z6494 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z493,(R (R Z5077 u84 84) u90 90),Z493,Z493⟩,⟨(R Z1577 u23 23),Z5431,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2391 126),Z5860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z6716,Z3473,Z3473⟩⟩,⟨⟨Z689,(R Z5156 u84 84),Z689,Z689⟩,⟨Z1787,(R Z5542 u93 93),Z1787,Z1787⟩,⟨Z2633,Z6108,Z2633,Z2633⟩,⟨Z3735,(R Z6992 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z942 u23 23),Z5250,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u104 Z1963 104),(R Z5634 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u87 Z2869 87),Z6306,(R u87 Z2869 87),(R u87 Z2869 87)⟩,⟨(R (R Z4259 u90 90) u93 93),Z7261,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨Z270,(R Z4978 u93 93),(R Z7734 u28 28),Z270⟩,⟨(R Z1364 u28 28),(R Z5379 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z5780,Z2253,Z2253⟩,⟨Z3317,(R Z6536 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z578 76),(R Z5095 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5463,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2428,Z5972,Z2428,Z2428⟩,⟨Z3546,(R Z6829 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z5182 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z5570 u93 93),Z1822,Z1822⟩,⟨(R u52 Z2669 52),Z6154,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3799,Z7068,Z3799,Z3799⟩⟩,⟨⟨Z1032,Z5283,Z1032,Z1032⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5661,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4371 u93 93),Z7293,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38149 ok38149)
