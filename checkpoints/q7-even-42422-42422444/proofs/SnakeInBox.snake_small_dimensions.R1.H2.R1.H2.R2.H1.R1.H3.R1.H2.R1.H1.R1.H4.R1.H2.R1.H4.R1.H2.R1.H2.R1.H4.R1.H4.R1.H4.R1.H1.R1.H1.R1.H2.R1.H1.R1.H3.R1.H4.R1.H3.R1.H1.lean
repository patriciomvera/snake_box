import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s39391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 882806693175001126) (lf 90117)) (node (lf 15100813471) (lf 1008922873824018516) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 1116994970222919738) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 8560009900915381501960) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3293515) (lf 1071978769453793374) (lf 614411)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601103884) (lf 981896874993221704) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 131948912115752) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 9150611997831264501844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952559) (lf 828744804740546580) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073901723) (lf 1008900880973791243) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 107764488560708) (lf 6241869909) (lf 6241869909)) (node (lf 892989) (lf 7305703369191469744150) (lf 892989) (lf 892989)))) (node (node (node (lf 1138823) (lf 3195179) (lf 8560181054193896308774) (lf 1138823)) (node (lf 15235080355) (lf 1008926172627337306) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839618) (lf 8412697184591615311930) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1062977070778040516) (lf 8191120055436793167880) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 774704907278172292) (lf 3227993) (lf 8191327254005001420868) (lf 774704907278172292)) (node (lf 3288719403) (lf 8855301932278463594524) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1026940568519524424) (lf 5302214727) (lf 5302214727)) (node (lf 16040878283) (lf 7305604284502109274124) (lf 16040878283) (lf 16040878283))) (node (node (lf 84023517546408279781031942) (lf 774704907143184412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 126458467762266) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 33537050976269) (lf 1080963975456096310) (lf 33537050976269) (lf 33537050976269)) (node (lf 864796144299327646) (lf 7527109351664846848054) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 8560262110191096102934) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 8560145030894435418160) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1035953267949748324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1035933474257174592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 7231979435594699227144) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95668115947654) (lf 3514795) (lf 95668115947654) (lf 95668115947654)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 16107044936) (lf 14698586323) (lf 14698586323)) (node (lf 1974509) (lf 7453232280287582666764) (lf 1974509) (lf 1974509))) (node (node (lf 14563860617) (lf 1116978478823964700) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498056) (lf 136354877866086) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147447) (lf 7305766418486741418004) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489035404) (lf 12482723851) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197744801) (lf 1116992771199664182) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708973726) (lf 5903633718300100444168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293449) (lf 8560145018799807512602) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3547567) (lf 1071961177267748926) (lf 581639)) (node (lf 1333122667058085896) (lf 16644137080) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12101532535098123534404) (lf 116561118134336) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243941) (lf 7969903241739952013320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1116992771199516712) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8855464088253328293964) (lf 119311307530437) (lf 119311307530437)) (node (lf 1648378493358686254) (lf 1044936278015803404) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 972878685320429704) (lf 131950455947304) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 792714906532446228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956300009) (lf 8560262109091584475156) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671579287) (lf 123154631229512) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 125356540198966) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 7010456377123196321800) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 999900283486847014) (lf 155659)) (node (lf 15101075617) (lf 1117009264881107028) (lf 15101075617) (lf 15101075617)) (node (lf 55531042021381) (lf 8043699252721969889338) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3490125) (lf 8191237178713918963774) (lf 1663115)) (node (lf 90673421238059478307651596) (lf 7822257242551085383708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980237) (lf 1117004865827602504) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404901) (lf 8191020978444014092300) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295474325) (lf 3416479) (lf 14295474325) (lf 14295474325)) (node (lf 1466517) (lf 1008918473160097832) (lf 1466517) (lf 1466517)) (node (lf 135804653084887) (lf 131955623329876) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175177905) (lf 8191029990041315360788) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618172539944263818) (lf 864791193341919286) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 5460866824533992112136) (lf 6510321741) (lf 6510321741)) (node (lf 2105565) (lf 972878684648833046) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204363) (lf 3391789) (lf 8560289140584953397286) (lf 1204363)) (node (lf 1876131) (lf 14630469643) (lf 1876131) (lf 1876131)) (node (lf 8412670172895966150788) (lf 123157785346106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7305703361494888349704) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 8781695121958818873412) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 954848888547246108) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1026943867054456904) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 8781343810401557757964) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14429905047) (lf 85771235688476) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 1080989262411497512) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 125359358771296) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 8560036929110215540756) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 12214255627) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 102266795671606) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122437) (lf 3506491) (lf 8191237171017337569328) (lf 1122437)) (node (lf 127005875298467) (lf 15301959780) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121478) (lf 7896125303430559924288) (lf 126458200121478) (lf 126458200121478)) (node (lf 127008828350631) (lf 8191210127429340741640) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 3424613) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 8486511165991677591580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 8412670172889455689804) (lf 14430134467) (lf 14430134467)) (node (lf 16175177957) (lf 7969759128750899150860) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942549) (lf 102263909990440) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 8412553061706957799468) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 720652914447876108) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 7969876226739257507860) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 105562444988480) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 8265060179407863906358) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7231871362397781671968) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3162439) (lf 999906881764573252) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1008892084880736284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500821782538) (lf 119859653066816) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642343) (lf 8191327221019652587528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027628) (lf 1116994970222805032) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738740763) (lf 1105960) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1035922479140896812) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 792724802137096230) (lf 121510733373595) (lf 121510733373595)) (node (lf 136904835801273) (lf 7231817313704694988822) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966579351) (lf 131950724382792) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 864793387868880954) (lf 13624729795) (lf 13624729795)) (node (lf 17248821465) (lf 8191047997842755108872) (lf 17248821465) (lf 17248821465)) (node (lf 3277079) (lf 7305793446681575456800) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8560145025396877279270) (lf 548883)) (node (lf 3422871587) (lf 981902375571374166) (lf 3422871587) (lf 3422871587)) (node (lf 97926681115943860034904068) (lf 8855355991966666555450) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134604255219359170628) (lf 7453232278088559411208) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 8560181067388035842110) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9150422815860589019164) (lf 11611234445) (lf 11611234445)) (node (lf 14832738501) (lf 1008922871206674504) (lf 14832738501) (lf 14832738501)) (node (lf 1117024664621465828) (lf 7305586270103599759372) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1080980466318344232) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 123159664394326) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952497) (lf 7969687075554907602964) (lf 17248952497) (lf 17248952497))) (node (node (lf 18143888236565) (lf 963870384875814966) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 9150611975841031946284) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 6124949611188743929864) (lf 6241755165) (lf 6241755165)) (node (lf 17249018081) (lf 8560145016600784257046) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3522861) (lf 855785096081817648) (lf 1597587)) (node (lf 125355869618308) (lf 1035951068658057312) (lf 125355869618308) (lf 125355869618308)) (node (lf 56629748359235) (lf 126456320278586) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214755541699262988326) (lf 855785093397463048) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 3211615) (lf 8560262136579375169606) (lf 647199)) (node (lf 7449468967) (lf 1026906483658915868) (lf 7449468967) (lf 7449468967)) (node (lf 1835212) (lf 1035953265466703944) (lf 1835212) (lf 1835212)) (node (lf 130857051963562) (lf 7010483400919983849484) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805764245) (lf 981870489734168604) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 1117019159478976552) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 8855473108646722584676) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 7231916391796985692180) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 918836587893719098) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047702560) (lf 105565330604086) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 7231790284410349322248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 8560036932408750424090) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3309887) (lf 8560181059691454447664) (lf 13221601413)) (node (lf 1035927981061849222) (lf 15436144742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 9150503900445091135552) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7969876220142187741192) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 131951865233436) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 116561923440716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906676909) (lf 7305703363693911605260) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416458889) (lf 116553870016523) (lf 12416458889) (lf 12416458889)) (node (lf 1581241) (lf 864785691287486508) (lf 1581241) (lf 1581241)) (node (lf 136904298930389) (lf 792710508485935116) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781943) (lf 7453376399873705295892) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 1008911878976176192) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231053472) (lf 116560447045686) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457348640) (lf 7969669054559328321544) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162383) (lf 8560054950105794822176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 972886383511928902) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 123158187999296) (lf 14698520779) (lf 14698520779)) (node (lf 66527500754985) (lf 5534689831825006821388) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1243008891726479364) (lf 3252619) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1466419) (lf 1008911876090232872) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 9150548947436481200212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1657386792662171752) (lf 8191246158425383026700) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85232590957989897410068490) (lf 837764098019508268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 7822338316140471222316) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410684874907) (lf 101166881873968) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531562716496056) (lf 7305631311597431685142) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 35736342749213) (lf 1138760) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 8560181050895361425440) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 8560172046994641551398) (lf 1138821)) (node (lf 1466531) (lf 1117010364392734806) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 116560715481146) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 8781397851398063046664) (lf 15369789637) (lf 15369789637))) (node (node (lf 95118293049477) (lf 3359063) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 130304007577741) (lf 7822284264148849655836) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 14227767368) (lf 15906480269) (lf 15906480269)) (node (lf 136355549880548) (lf 6272586616372495335436) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10256632915856606773254) (lf 123154362793995) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1117010363385823272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 136353804124246) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931))) (node (node (lf 33537051025429) (lf 1026920777309929483) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911309487) (lf 131952938975276) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 8560172038198548529174) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3309873) (lf 972878686393663536) (lf 872488965)) (node (lf 30239724216359) (lf 15033491552) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 954868679756546112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 972878683709308936) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433739) (lf 3375457) (lf 8560289168072744091736) (lf 1433739)) (node (lf 12819243183) (lf 7822338307344378200092) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1080990361923141704) (lf 5839167571) (lf 5839167571)) (node (lf 7584194605) (lf 8560009903114404757516) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805764233) (lf 1026906483658555403) (lf 10805764233) (lf 10805764233)) (node (lf 135801968320663) (lf 16643981352) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 131956697071716) (lf 66526426865737) (lf 66526426865737)) (node (lf 958549) (lf 882806691967041556) (lf 958549) (lf 958549))) (node (node (lf 720662262378037388) (lf 1008908580441292858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 981884780365283382) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 8191020976244990836744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 891813891624452122) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3440961) (lf 891817192172601406) (lf 1105927)) (node (lf 57727649128487) (lf 1117024658312331376) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745221) (lf 8265096213702441074752) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076843046387410583718) (lf 7453376393276635529224) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 1008900880973791272) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 8412724216084984234060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648379043718676526) (lf 855785093665898508) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 828750302433935496) (lf 125351036780555) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 891789700288266252) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872496543863466164312) (lf 8781541973183208931348) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829787) (lf 112155286896651) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 119858981978166) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 6125012661583527231496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 8560081971703559094304) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3162443) (lf 1044946176573243466) (lf 1138699)) (node (lf 12550791339) (lf 94568469331996) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 9150666030031676768320) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 6272559594774731063308) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (node (lf 1466531) (lf 12885426216) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 119860995244116) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194349) (lf 8191327223218675843084) (lf 16175194349) (lf 16175194349))) (node (node (lf 102814874558611) (lf 918828887084204043) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 9150503889449974857772) (lf 4094124061) (lf 4094124061)) (node (lf 990912328639266970) (lf 972874284790382640) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1007725) (lf 7305658333195195957270) (lf 1007725) (lf 1007725))) (node (node (lf 10625756967207516225552) (lf 1008918476045942860) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734143692867) (lf 981886979388538938) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876195) (lf 7305631303900850290696) (lf 1876195) (lf 1876195)) (node (lf 3375389) (lf 7010555472807673069606) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 891813892429758502) (lf 155653)) (node (lf 12953329821) (lf 1008922874092453972) (lf 12953329821) (lf 12953329821)) (node (lf 46734143692805) (lf 12482838586) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007331) (lf 8781370829800298774536) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3342667) (lf 1071984267011932264) (lf 1155211)) (node (lf 59926672416811) (lf 8486322014807327686684) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980293) (lf 1008918473160097864) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642281) (lf 7305577262904345001996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 136347495497768) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 125358553464916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194289) (lf 7231799298206673846292) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073868947) (lf 1080958476085461003) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 116559775957036) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 891820486613844036) (lf 6241869901) (lf 6241869901)) (node (lf 761917) (lf 855785094336987158) (lf 761917) (lf 761917)))) (node (node (node (lf 1204359) (lf 3244331) (lf 8560199068592405823526) (lf 1204359)) (node (lf 12013887651) (lf 1026940570868416602) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 9150566947541339553850) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3277145) (lf 8560262135479863541828) (lf 918820095354028164)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1080983764853276744) (lf 6375989323) (lf 6375989323)) (node (lf 16040878251) (lf 7453178237092054122508) (lf 16040878251) (lf 16040878251))) (node (node (lf 14429642899) (lf 819740903416971292) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091751) (lf 1117015860944044072) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 131956025983066) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 7231871355800711905300) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280084) (lf 1116992772206690358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 864796144299262110) (lf 7896044233139708969014) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832803997) (lf 8781280757807751200776) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 8781695096670051434518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 7305793455477668479024) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1080989264223535204) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 1116998268757803072) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 7305766411889671651336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140957193) (lf 3539297) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 116558702215196) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 16643981384) (lf 14295916739) (lf 14295916739)) (node (lf 1941733) (lf 8191102043237306908684) (lf 1941733) (lf 1941733))) (node (node (lf 14564139159) (lf 10469212171) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 7527109346167288709164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 136355548954736) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986798679) (lf 8560145015501272629268) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 12483387450) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 12214403126) (lf 106115288670369) (lf 106115288670369)) (node (lf 123160269373598) (lf 6124994647185017716744) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326217) (lf 7305793443383040573466) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3178821) (lf 891820490707484740) (lf 1122439)) (node (lf 1333122667527872520) (lf 774704900767809564) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 8191264170624869285896) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 12214255656) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194343) (lf 7453340366678639755276) (lf 16175194343) (lf 16175194343))) (node (node (lf 972878685320413320) (lf 131950724382760) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 94905178115550791936065562) (lf 954857684640268332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 792716006044074006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905775456473) (lf 8560289130689348747284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095707) (lf 125353386082376) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 126456051843126) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 7305604282303086018568) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 1044936279357980704) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 1044936279760633894) (lf 286731)) (node (lf 1008911880453079196) (lf 1117009265149542484) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926090784102505085681668) (lf 8265060181606887161914) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 7010510420318724866056) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1155085) (lf 3539277) (lf 8560172060188781084734) (lf 1155085)) (node (lf 11068532865973856059404) (lf 7896044218846057807900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793849541) (lf 13690830920) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835916005) (lf 8559955859918876213260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 1515669) (lf 1117004865827602472) (lf 1515669) (lf 1515669)) (node (lf 122610110881943) (lf 136353669906516) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952553) (lf 8559964871516177481748) (lf 17248952553) (lf 17248952553))) (node (node (lf 8043618171440365453450) (lf 100060390408199) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 8855446056262632734764) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321693) (lf 5534653800828964536328) (lf 6510321693) (lf 6510321693)) (node (lf 1941725) (lf 999900282413105174) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3440941) (lf 828759099868315690) (lf 1335435)) (node (lf 1417349) (lf 14630871130) (lf 1417349) (lf 1417349)) (node (lf 1026937276964839556) (lf 9150611983537613340730) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3473755) (lf 7969903275824812474438) (lf 253969)) (node (lf 4228243499) (lf 963856087936204828) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1035951066443415624) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 6125039685380314759180) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 118209782145171) (lf 954848891969896476) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 1117018059967332392) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 126458870415456) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023603) (lf 8781397857995132813332) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 12214951990) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 864791188845625398) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 6124985639985762959368) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 7969714100451206758426) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 8560172052492199690288) (lf 13221568645)) (node (lf 127005875364007) (lf 1080990363735162982) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 8265060184905422045248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 8560145008904202862600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 3457381) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8486457149184428113996) (lf 14430134419) (lf 14430134419)) (node (lf 16175177933) (lf 8191120057635816423436) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416360585) (lf 9060286504) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 8855274919476792344620) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930391) (lf 747674512212148236) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 8191237155624174780436) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375612447) (lf 954868683447631936) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 8486421108292781178934) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690018337) (lf 7231799291609604079624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1044942878038360132) (lf 1122313)) (node (lf 10994466657705893576714) (lf 10469310492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500754599946) (lf 8486511185782886891584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454243913) (lf 8560262102494514708488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 12482723880) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573217476) (lf 131955086458956) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 131957436235950) (lf 8560172032700990390284) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 85231410240267290920763402) (lf 327691) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 1080958476085690412) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066955) (lf 101166210785318) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410315186392) (lf 7305604289999667413014) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14966841503) (lf 136348502523976) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 7527136375461634375738) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 8559982879317617229832) (lf 15101272225) (lf 15101272225)) (node (lf 3293463) (lf 8191237162221244547104) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 7305793449980110340134) (lf 548899)) (node (lf 6644097059) (lf 1008923973335646294) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 7969741112153366380552) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 8560262132181328658494) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 102265050841116) (lf 15906218155) (lf 15906218155)) (node (lf 15906480325) (lf 1026937269984591944) (lf 15906480325) (lf 15906480325)) (node (lf 131957033582820) (lf 8191029985643268849676) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1117009263874179112) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 125358687682646) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107210014896) (lf 8191048004439824875540) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 18143888236557) (lf 981884783653765174) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 125355869110316) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 6493884492663606050824) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 7305793441184017317910) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3178801) (lf 882806693846089776) (lf 1597603)) (node (lf 1368103) (lf 1080987063388209163) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 131953878499386) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777123) (lf 882806691161735176) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647215) (lf 3277151) (lf 8560289158177139441734) (lf 647215)) (node (lf 7449600047) (lf 1080949679992668188) (lf 7449600047) (lf 7449600047)) (node (lf 1966284) (lf 1080989262411497544) (lf 1966284) (lf 1966284)) (node (lf 1941613) (lf 7305631306099873546252) (lf 1941613) (lf 1941613))) (node (node (lf 10134659209) (lf 981870490002604060) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 15435874344) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 9150621013826612281444) (lf 66526426882121) (lf 66526426882121)) (node (lf 135255098540210) (lf 7305703368091958116372) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223348365) (lf 954865384912748602) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779502624) (lf 918834384642572342) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12913153249393488019486) (lf 7305577260705321746440) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3514795) (lf 828759098794573850) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8191327243009885143088) (lf 1220741)) (node (lf 1035927981531652230) (lf 15435874315) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 112163071557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 8191237149027105013768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 136349911810076) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 15906480301) (lf 7453277316283856453644) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563942537) (lf 117656804573224) (lf 14563942537) (lf 14563942537)) (node (lf 16711688377) (lf 7527136367765052981292) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 101164466003980) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 7969885233938512265236) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 12885426187) (lf 4228112407) (lf 4228112407)) (node (lf 1153027619828400288) (lf 8265105215404137693238) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457315872) (lf 8191029983444245594120) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211535) (lf 828759099197227040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 999907981276201030) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698504387) (lf 8486529200181396406336) (lf 14698504387) (lf 14698504387)) (node (lf 57731273269289) (lf 5682263784414951669772) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 1026926274868150312) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573102740) (lf 117661971955796) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488510992432) (lf 8560181039900245147660) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87421711769747) (lf 94567060275244) (lf 87421711769747) (lf 87421711769747)) (node (lf 855786745484361882) (lf 8265060173910305767468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 101166881923120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153058409375531192) (lf 8560009908611962896406) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 53330676293661) (lf 954875280248963148) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 105565599039546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 8560262115688654241824) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 8781532975879558823974) (lf 1204357)) (node (lf 1859747) (lf 14362402902) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 8412679170193105797178) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 6494019600652427411464) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3408215) (lf 8191246189211708604484) (lf 112710479093893)) (node (lf 15906218125) (lf 8043645193033766928412) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 1008923970718318664) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960227) (lf 828747003226963980) (lf 16040960227) (lf 16040960227))) (node (node (lf 10256777031044682629126) (lf 136348502523915) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 14362001448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 9150593986731289870426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007715) (lf 7969714097152671875092) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 1026920779927552054) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911309471) (lf 136350985551916) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 1157561459784024256) (lf 7969885235038023893014) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 999900284157935664) (lf 1409359877)) (node (lf 56628540153895) (lf 15033171979) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 963875879145504832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 999900281473581064) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 3408225) (lf 8781695132953935151192) (lf 1302663)) (node (lf 16040468655) (lf 8265060165114212745244) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1117019159478976584) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 828753600296828940) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416458903) (lf 1035913685262712860) (lf 12416458903) (lf 12416458903)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 136354743648356) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084564) (lf 1026922978950807610) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197744825) (lf 1008906378532159542) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025162911) (lf 8559955857719852957704) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 972878684917268506) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3473729) (lf 972881985465417790) (lf 73735)) (node (lf 57727112241161) (lf 16107044875) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 8486457142587358347328) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 7969885227341442498568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 1116987273641295912) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632852) (lf 8486511192379956658252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143398363182) (lf 891813890684928012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972865490509791368) (lf 125353654517800) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638710399003) (lf 8486367059599694495788) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 909804098797781004) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583272) (lf 8191264177221939052564) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805829783) (lf 116553870278667) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 6272586614173472079880) (lf 15101321433) (lf 15101321433)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3195211) (lf 999917876880851032) (lf 106507)) (node (lf 12550758563) (lf 6863008536317934354460) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 131954281152576) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1220755) (lf 3473785) (lf 1220755) (lf 1220755)) (node (lf 1466515) (lf 112155286896680) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 8412724220483030745172) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363561) (lf 8560262104693537964044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 120407060603027) (lf 954857684640038923) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 999919527894007962) (lf 999895882554654768) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007709) (lf 8560036930209727168534) (lf 1007709) (lf 1007709))) (node (node (lf 10805829789) (lf 1026932874287022156) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021443) (lf 1026922976333332538) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 7453205256490795139080) (lf 15369789635) (lf 15369789635)) (node (lf 3391773) (lf 7231916401692590342182) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 909828290939273254) (lf 286725)) (node (lf 15100813469) (lf 1026937272333533268) (lf 15100813469) (lf 15100813469)) (node (lf 55530236715013) (lf 7822338323837052616762) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859779) (lf 6272640657369000624136) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3391821) (lf 7305793463174249873470) (lf 1269899)) (node (lf 11068316686594672508940) (lf 100066027552796) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738507) (lf 1026932871938015304) (lf 14832738507) (lf 14832738507)) (node (lf 62129453998121) (lf 7453151215494289850380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 589864) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 126458065109076) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177961) (lf 7305586274501646270484) (lf 16175177961) (lf 16175177961))) (node (node (lf 6862900449933387776138) (lf 11543085067) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 117659287601196) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869853) (lf 972885279906660420) (lf 6241869853) (lf 6241869853)) (node (lf 14020074998952721350716) (lf 882806692101259286) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1335431) (lf 3260715) (lf 8191327237512327004198) (lf 1335431)) (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878448541828) (lf 119859250413626) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616135) (lf 7010555456314998652936) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891447050372) (lf 3359067) (lf 8781623064364780814404) (lf 918828891447050372)) (node (lf 4228259887) (lf 105563585773596) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1117012562409111624) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 7969687071156861091852) (lf 16040681643) (lf 16040681643))) (node (node (lf 12282224791) (lf 837755301926486044) (lf 12282224791) (lf 12282224791)) (node (lf 135802505339063) (lf 15033172008) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 136354072559706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 7305658332095684329492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280076) (lf 1116992772475125814) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 864796144030826654) (lf 8412553067204515938358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 828750302701420570) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 7453367408067613327408) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 12885491776) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407143526599) (lf 7453340364479616499720) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 3375461) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 117658213859356) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8043735291414593568844) (lf 14295916691) (lf 14295916691)) (node (lf 1941709) (lf 8560036924712169029644) (lf 1941709) (lf 1941709))) (node (node (lf 10805747849) (lf 10470121500) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 7896044227642150830124) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 675616918174089228) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 105562176553024) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 7822338321638029361206) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269340830) (lf 6272568599774962565128) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178765) (lf 7969885237237047148570) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3195205) (lf 909834889216999492) (lf 1237127)) (node (lf 1400875) (lf 864776894657396764) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 117660629778496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 8560199052099731406856) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 102259413696552) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 125358016593996) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194287) (lf 8191210129628363997196) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 136348502523944) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1008900880974020652) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 882790197614903322) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303956185305) (lf 8781695095570539806740) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579355) (lf 126452897726536) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 131953610063926) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 7453178234893030866952) (lf 15101305049) (lf 15101305049)) (node (lf 3211543) (lf 7305766425083811184672) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 1071957877524906022) (lf 548875)) (node (lf 1335331) (lf 14227767307) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8412634134196832010298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 7231871349203642138632) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 24740957921293) (lf 3375445) (lf 7969885257028256448574) (lf 24740957921293)) (node (lf 11068532865974057410572) (lf 8043618171436002656284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 963886874261880904) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 8781316788803793485836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408773) (lf 3473789) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 13690830888) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415303) (lf 119861129461846) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419314353) (lf 828747003763834900) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8043618172539877081226) (lf 918834388870463542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893667069982) (lf 123156845821996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 5682227753418909384712) (lf 6241820749) (lf 6241820749)) (node (lf 17181802716) (lf 1044936278686892054) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1597579) (lf 3457325) (lf 972878685991010346) (lf 1597579)) (node (lf 1876141) (lf 1026943869403299936) (lf 1876141) (lf 1876141)) (node (lf 1630279) (lf 125356808634426) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7969786148149640167432) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 3490139) (lf 8560199086184591867974) (lf 385041)) (node (lf 7449468971) (lf 981870486714122268) (lf 7449468971) (lf 7449468971)) (node (lf 16175079629) (lf 1117015860944044104) (lf 16175079629) (lf 16175079629)) (node (lf 130857723052202) (lf 6493974566855176880140) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 118209782210711) (lf 954848892238331932) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 15301640232) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 131956428636256) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 7969759133148945661972) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 102263641669690) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221944865) (lf 7822284278442500816950) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690034767) (lf 6493920521460625080328) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 8560009910810986151962) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 7969885249331675054128) (lf 10000375941)) (node (lf 819750800901554310) (lf 1117019160485757030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 8486421113790339317824) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 7305793433487435923464) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 3506533) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 125354795368476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 8855392030659290234956) (lf 14698569923) (lf 14698569923)) (node (lf 16175177901) (lf 828759097855049740) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563844233) (lf 9328721960) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184567) (lf 9150422824656682041388) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272279) (lf 765688910721662988) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 8560172037099036901396) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 963875882433953856) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 112162400469046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348696) (lf 7305586267904576503816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 8560036935707285307424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 1071964475802632260) (lf 9740061023700435124228)) (node (lf 10994520702000933650442) (lf 774704902646890524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 8855446067257749012544) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243881) (lf 8560289124092278980616) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 131954281685166) (lf 918839882200645672) (lf 131954281685166) (lf 131954281685166)) (node (lf 990910679573217428) (lf 136353133035596) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 7453376395475658784780) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 1138728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 1116987273641525292) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066907) (lf 101166210834470) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315186360) (lf 8191048005539336503318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191210140627843104918) (lf 1105992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 7822284280641524072506) (lf 15235342531) (lf 15235342531)) (node (lf 17248821409) (lf 6125039683181291503624) (lf 17248821409) (lf 17248821409)) (node (lf 3326231) (lf 8560172043696106668064) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1035945571099918422) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418583777348) (lf 8191102041038283653128) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 8560289153779092930622) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 864776895194464284) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 1035944469373550664) (lf 13758931085) (lf 13758931085)) (node (lf 136355080093924) (lf 8559964867118130970636) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295474325) (lf 85770966892555) (lf 14295474325) (lf 14295474325)) (node (lf 65424633159703) (lf 14227767336) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 126458199326806) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 828750302298767380) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521691) (lf 1008906378532012043) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691405471) (lf 126455380754476) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (node (lf 17248952545) (lf 7453367393773962166294) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 891813893100847152) (lf 7158066364012550996100)) (node (lf 25841275035683) (lf 1117015861950873696) (lf 25841275035683) (lf 25841275035683)) (node (lf 56630151028807) (lf 136351925076026) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 891813890416492552) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 8781695123058330501190) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1116978477548503068) (lf 11879702699) (lf 11879702699)) (node (lf 16107962572) (lf 1117018059967332424) (lf 16107962572) (lf 16107962572)) (node (lf 7584194661) (lf 7969714092754625363980) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416376981) (lf 1008892087766876188) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322663) (lf 1117024657037197352) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 126459138850916) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 8560081965106489327636) (lf 991349) (lf 991349))) (node (node (lf 121506840682637) (lf 963872584167505978) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187618913386528) (lf 954863182198407222) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913148743045081579550) (lf 7453151213295266594824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8560262124484747264048) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 15436177510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 7896161332227578953792) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 8560172030501967134728) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 864785690750451752) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 8265123241897275113548) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 8191147079233580695564) (lf 1957999) (lf 1957999))) (node (node (lf 14564139169) (lf 123154362794024) (lf 14564139169) (lf 14564139169)) (node (lf 2039993) (lf 7822284272944942678060) (lf 2039993) (lf 2039993)) (node (lf 16711885013) (lf 855760903269236748) (lf 16711885013) (lf 16711885013)) (node (lf 1117028512710705334) (lf 8191246162823429537812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596055) (lf 12886040640) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 9150548930943806783542) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098144) (lf 8559964864919107715080) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244303) (lf 7231916398394055458848) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300038) (lf 3457353) (lf 1044943977549987910) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 8855211860285916020764) (lf 11611234467) (lf 11611234467)) (node (lf 981896882577490058) (lf 125357211287616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1243039678052057092) (lf 3408249) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1499315) (lf 1035933474257109032) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 8265123246295321624660) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138928) (lf 8781541968785162420236) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102815008792731) (lf 94562832187403) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575931) (lf 8412634126500250615852) (lf 4362575931) (lf 4362575931)) (node (lf 999920078253867162) (lf 855780694075883568) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1007707) (lf 828753600967917590) (lf 1007707) (lf 1007707))) (node (node (lf 10625612834976808796176) (lf 981896874993221643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 918836583665827898) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 7010483398720960593928) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 7969885243834116915238) (lf 1335429)) (node (lf 11476983971) (lf 14362001419) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 9150548933142830039098) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 7305676339897124077576) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3424599) (lf 8560181070686570725444) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 8265006121918684200988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 1117010363385823304) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960203) (lf 7010456379322219577356) (lf 16040960203) (lf 16040960203))) (node (node (lf 10256777044238822162438) (lf 85770966990876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1008926169741606952) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 123159932829786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007699) (lf 8191075026037589147668) (lf 1007699) (lf 1007699))) (node (node (lf 18143888187405) (lf 1035927979182309430) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 7084387493895012302902) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 7969624018563054534664) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 1044936280431722544) (lf 4630585349)) (node (lf 30239724199971) (lf 15033524320) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 1008911876090298432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 1044936277747367944) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 112160655638556) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 15435874376) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 7231871351402665394188) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563942551) (lf 1080949679992307723) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925158) (lf 819749695013699628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 9150666050922397696102) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147495) (lf 972878684514615316) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084556) (lf 1080966174479351866) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 1026920777310076982) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099679) (lf 8781316786604770230280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227913) (lf 1044936278955327514) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3506497) (lf 999903583229689918) (lf 188423)) (node (lf 57727649128457) (lf 16107266160) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 8855392024062220468288) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 8191246156226359771144) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 11543085096) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726246480931749908) (lf 9150593979034708475980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1648379043718479918) (lf 972878683977744396) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 972878685320429716) (lf 126452897726504) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576050203) (lf 8855301941074556616748) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 972854493581082636) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264583256) (lf 8560199058696801173524) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819112095) (lf 117656804573256) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 9150593966940080570422) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 6493947543058389352456) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 882806692772347936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221195) (lf 3244363) (lf 1044953873154637912) (lf 221195)) (node (lf 6862972516324592599178) (lf 7084369465202851627036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153092) (lf 136352327729216) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500738601) (lf 828743704692031500) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14295408787) (lf 3506553) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 125351037042728) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 9150593983432754987092) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194345) (lf 8560289126291302236172) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073885339) (lf 963864887317676076) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575901) (lf 8265096202707324796972) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1044931878828441648) (lf 1810525) (lf 1810525)) (node (lf 1007677) (lf 828759098526138390) (lf 1007677) (lf 1007677))) (node (node (lf 123705863954589) (lf 13690830859) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 1035930175722291258) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7969714090555602108424) (lf 15369789603) (lf 15369789603)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 972878685722574886) (lf 548869)) (node (lf 123708011454621) (lf 1035944471588290644) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 7896125300132025040954) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 6494001586253917896712) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 3457357) (lf 7969876249829001691198) (lf 1400971)) (node (lf 11068532865974057410602) (lf 837755297430192156) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15906480331) (lf 1080976068271767624) (lf 15906480331) (lf 15906480331)) (node (lf 66527500509225) (lf 7969660049559096819724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1286293) (lf 3391869) (lf 1286293) (lf 1286293)) (node (lf 1515699) (lf 954875276826345512) (lf 1515699) (lf 1515699)) (node (lf 122610110881991) (lf 9150666041026793046100) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 7969669061156398088212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043492070650799079562) (lf 837769595577647158) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 119858310889516) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 999906877670932548) (lf 6510321749) (lf 6510321749)) (node (lf 2105581) (lf 891813891356016662) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597575) (lf 3309867) (lf 8560262118987189125158) (lf 1597575)) (node (lf 1417379) (lf 14630838362) (lf 1417379) (lf 1417379)) (node (lf 1026937276495052932) (lf 9150593969139103825978) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 7231916385199915925512) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828892453707914) (lf 3391835) (lf 8560289157077627813956) (lf 918828892453707914)) (node (lf 7449485359) (lf 918820090991411228) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 14630469704) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 8191048000041778364428) (lf 15235375275) (lf 15235375275))) (node (node (lf 14429708439) (lf 864776899690758172) (lf 14429708439) (lf 14429708439)) (node (lf 101717107859607) (lf 1035953265466703912) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 8191102047635353419796) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663780156267462668) (lf 12214255623) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 860289795624386718) (lf 9150422830154240180278) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265136760400524181660) (lf 5682263782215928414216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 7969876242132420296752) (lf 10000343173)) (node (lf 127005338427555) (lf 15301640203) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457193447558) (lf 7822338327135587500096) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143526567) (lf 7969849198544423469064) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 119857237147676) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 8265096220299510841420) (lf 14698602707) (lf 14698602707)) (node (lf 1941677) (lf 7453250294686092181516) (lf 1941677) (lf 1941677))) (node (node (lf 12416458901) (lf 100064886702120) (lf 12416458901) (lf 12416458901)) (node (lf 1515703) (lf 8043618180232095678508) (lf 1515703) (lf 1515703)) (node (lf 136903762043093) (lf 693631316683603980) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 7453367392674450538516) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 105557948629003) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 7896125297933001785398) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610177982622) (lf 828744803935240200) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3342661) (lf 972885284000301124) (lf 1368199)) (node (lf 32438747504683) (lf 981870486713860124) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175202411205714526218) (lf 8265123235300205346880) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273498665) (lf 8781559980984648679432) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013756563) (lf 3457393) (lf 12013756563) (lf 12013756563)) (node (lf 105564995961004) (lf 1026922976333217832) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311307415701) (lf 126457528238156) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 8560145011103226118156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738724379) (lf 136348770959400) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 1026915279751938092) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 882793496149786656) (lf 122610379350171) (lf 122610379350171)) (node (lf 141303956054201) (lf 7010456384819777716246) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12819095703) (lf 126453166161992) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 136351656640566) (lf 15235326147) (lf 15235326147)) (node (lf 15101304993) (lf 7969687068957837836296) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 8560145022098342395936) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 7969849215037097885734) (lf 286739)) (node (lf 2886000675) (lf 14228217940) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 8486421110491804434490) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418583777378) (lf 7305658325498614562824) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 42334217805837) (lf 3391829) (lf 8191246185913173721150) (lf 42334217805837)) (node (lf 11879686315) (lf 8412553052910864777244) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849485) (lf 981901273039798344) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803301) (lf 7231799293808627335180) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1745045) (lf 3506557) (lf 1745045) (lf 1745045)) (node (lf 1499191) (lf 1008922871206674472) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 9150593984532266614870) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 7010456383720266088468) (lf 16175145137) (lf 16175145137))) (node (node (lf 1286173) (lf 954863185889493046) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 8855464070661142249516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 5903588682303826657288) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 8191210135125922136086) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3506477) (lf 1044936280029069354) (lf 1335443)) (node (lf 1876101) (lf 1026943867054456843) (lf 1876101) (lf 1876101)) (node (lf 47833655337027) (lf 9150620990736868098106) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 3539291) (lf 8191327255104513048646) (lf 647185)) (node (lf 4228243495) (lf 1008892084880998428) (lf 4228243495) (lf 4228243495)) (node (lf 16107962572) (lf 15033172040) (lf 16107962572) (lf 16107962572)) (node (lf 129757540335786) (lf 828750301761896460) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7896026205551422750854) (lf 963856091224653852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 1080990361923141672) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 136354475212896) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 828759098391920660) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 102263910105146) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047702576) (lf 8486367065097252634678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034719) (lf 828743704423596040) (lf 53332690034719) (lf 53332690034719)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3244351) (lf 8191246178216592326704) (lf 1155205)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8855355995265201438784) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 7453367386077380771848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 126454307012636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 9150539935839179931724) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139157) (lf 116557292929064) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 102266124582956) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 792710508083281932) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 8781532965983954173972) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 981890281211904064) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119008) (lf 8265096208204882935862) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 7453160220494521352200) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326221) (lf 7305676353091263610912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 909835988728627270) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 7527046286976412385308) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 9150593972437638709312) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 8781695088973470040072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190509587) (lf 3391859) (lf 46731190509587) (lf 46731190509587)) (node (lf 131954281685164) (lf 954868679756480552) (lf 131954281685164) (lf 131954281685164)) (node (lf 972894631594852500) (lf 8265105231896812109908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856913457) (lf 7969885229540465754124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957989897477251082) (lf 819749699509993516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 11543314476) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245001371) (lf 882796794684669990) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410315055288) (lf 7231844335302459260950) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1318945) (lf 589835) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8855301948771138011194) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191840) (lf 6272613635771236352008) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 7969885240535582031904) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 8191237165519779430438) (lf 1106053)) (node (lf 1400995) (lf 1080981567373705302) (lf 1400995) (lf 1400995)) (node (lf 125908377182403) (lf 8265096210403906191418) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241507) (lf 8560036922513145774088) (lf 15638241507) (lf 15638241507))) (node (node (lf 81000834017453136196747268) (lf 3539285) (lf 7453376426261984362564) (lf 81000834017453136196747268)) (node (lf 15906250925) (lf 7527136358968959959068) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 1117009263874179144) (lf 14832738445) (lf 14832738445)) (node (lf 136355549880550) (lf 6125012663782550487052) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1237015) (lf 117656804573195) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 1008923970718318632) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 131955757547606) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 7010483405318030360596) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 1008906381418037302) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 9150666019036560490540) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 17248952513) (lf 7969876227838769135638) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3244337) (lf 909828291610361904) (lf 1089541)) (node (lf 30239321546787) (lf 1117015862219309152) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687899719) (lf 918839882200711232) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 909828288926007304) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302667) (lf 3342687) (lf 8560262138778398425162) (lf 1302667)) (node (lf 11879702695) (lf 10469572636) (lf 11879702695) (lf 11879702695)) (node (lf 1966304) (lf 15301640264) (lf 1966304) (lf 1966304)) (node (lf 7584194637) (lf 8191075021639542636556) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563860629) (lf 1026906486007955484) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322647) (lf 16107044904) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 9150666049822886068324) (lf 66526963769429) (lf 66526963769429)) (node (lf 958565) (lf 855785094202769428) (lf 958565) (lf 958565))) (node (node (lf 121506572181645) (lf 981886982677020730) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 963870381587365942) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 7969660047360073564168) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3408193) (lf 882809992917844030) (lf 1613957)) (node (lf 26940786663433) (lf 1117024658043895920) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 8043735284817523802176) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 8781532959386884407304) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5570224147) (lf 3539303) (lf 5570224147) (lf 5570224147)) (node (lf 35737416572945) (lf 954857684640038952) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 119860458373196) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 8560081960708442816524) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14564139145) (lf 125353386082344) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 882782501033508876) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 8560181044298291658772) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 112159246352456) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 117659958689846) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 5903651732698609958920) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9195012228) (lf 3490121) (lf 1071965575314260038) (lf 9195012228)) (node (lf 12550774955) (lf 9150359765465805717532) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 126456722931776) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 6124985642184786214924) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1243039678521843716) (lf 3424633) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1532083) (lf 1116998268757737512) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 9150566961834990714964) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792527921200) (lf 8191264172823892541452) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 120407194837147) (lf 94567328710700) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124077) (lf 8855355984270085161004) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253801626) (lf 855780694478536752) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1007675) (lf 7231871356900223533078) (lf 1007675) (lf 1007675))) (node (node (lf 10625756950164884652048) (lf 981896878281670732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 963872580610621498) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 7231844327605877866504) (lf 15504023779) (lf 15504023779)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8191246172719034187814) (lf 1597573)) (node (lf 12013854883) (lf 14362435670) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 117660227125306) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 7453250292487068925960) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3178841) (lf 8781541999571487998020) (lf 112711552966797)) (node (lf 1433647) (lf 8486367050803601473564) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 14362001480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906463915) (lf 7231817308207136849932) (lf 15906463915) (lf 15906463915))) (node (node (lf 10256777044239291965446) (lf 774704900767711243) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 14630469672) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 125358956118106) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 8560009907512451268628) (lf 811091) (lf 811091))) (node (node (lf 51129505521677) (lf 1080963973643681803) (lf 51129505521677) (lf 51129505521677)) (node (lf 864796144299327662) (lf 837769591081353270) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101304989) (lf 8190984947447971807240) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 8560181045397803286550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1071957878195994672) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1035953267681312868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1026926274868215872) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 1071957875511640072) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8265096193911231774748) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1117024657037197384) (lf 14430150867) (lf 14430150867)) (node (lf 7315497005) (lf 7305658327697637818380) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416376969) (lf 1116978478555529244) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 131956831289446) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147479) (lf 1044936278552674324) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 1116994971498381370) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 1080963973643829302) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160269373654) (lf 5682272789415183171592) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260681) (lf 8191210137324945391642) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3522881) (lf 1044939579503476798) (lf 319495)) (node (lf 1333122667527872550) (lf 16643981323) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 57730333745161) (lf 9150539929242110165056) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 864791188308672552) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 123158993305676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503521126143398363182) (lf 999900281742016524) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972878684649324680) (lf 126453166161960) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 94905178124558541550665770) (lf 9150449846254446313516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1071933685383413772) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1693419988130267224) (lf 8191327227616722354196) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966595743) (lf 123154362794056) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 123157516910646) (lf 6644359235) (lf 6644359235)) (node (lf 17248821471) (lf 828747002958528520) (lf 17248821471) (lf 17248821471)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3260747) (lf 1044957171689521246) (lf 352267)) (node (lf 1417261) (lf 819740898920677404) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 954875276826345544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 57731139051561) (lf 7010429357724455305228) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 126450682888232) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 123159530176596) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 8781650055176219508748) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120407194820755) (lf 981879282806915083) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 8855392013067104190508) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 107764488511556) (lf 6510321755) (lf 6510321755)) (node (lf 893021) (lf 7231916392896497319958) (lf 893021) (lf 893021))) (node (node (lf 12953329823) (lf 963886877550231636) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 1080966172667084858) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 8191075019440519381000) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa48c6522f90d621ee481887aa45b021c15a80c0a36702d48d9811aa4570ccc1d3522980ce0adc060438d87520e32913c3131025489618991cca447182411852218072025290cc0cb094248623edc7db0169487e02d811aa43b0e0c0fa521b8aba16d290cc25d08ae1e9e02d87a6a42f0b4c16a8af88fa31f4405a5191a322090290ac11509e123be48488ef0e4920de3de8836a427032412b82a3102548461a3833ea41f016c01e845d00dd467e1d582dc9027016c8de88b5102608fc0078005233d46f602d87c10fd646f28d7d1af0485483638782e8a4171c3c176520984fe0b9a903c7e70fe5469e00a80b5234e1e82413c8b5104d21ce42988728f5b1eb405a47d38fa602d2902c7df01e1480e8f483b4a40347440fa51ff8f7a1f228fec0d5023109a61ae8268a3f715fc25e85ab0ac146160339184a3f30ae41d151f780fe09a28fac25f23e7206c47d51f186f60b441da47af8f5e2062422c9091089209646e8824a3df0b0c1d151ed904e22d43e651eb852a0b9a8e3c083052a471a8f4c8f710b1479e15b824ca3cb1d6c8f1c78511ea2424483481b91d2206a8f0c525027a146a8efc13502620f3a3d9c7b31129461615b9184a3bb44bc2e748a79212229a42ac2d9075d210e421891310a923de47c88f68fb31f6405a51db81da0c32447c909111d4766083830c8f6f0ebc3db8842a3af198c87247df8fbe240c3dd4821816a469c410481f9202207a8eac5db0a41474e107862b0489203e478880ea3a3201c3dec8f10f79473e0c881f4a393017c12b91c8a39b017405a91b30241472e4898842906b208441a82daa39300ec03647c792061f1a8c5d18b05b5465639291951189471e02780a0a38301fc02f820f238209ac40691b1920620828d7d1b1101d21b602f91c0901707140c980b501261eb63e889010f891e7e40588130f3e1eb43dc8871235d1f563ea80b48f4f02d43e887d50f3e1e9c3dc886d235f46bc03851c591e221b28e1c813116a21c28e0c20f048146fe1ed84ff088146f60368003023146ee0248076906b240c41a51b9811203028dbc2c300ce0c8c8c251b5a36602d23d5c7ab01691f9e47887e6a3671f9c8d8c8f10fa91eae3d587d690731eb441c51af800e10ea3f1c9010fc51e8e02e87a2a31301b405a91890f711fa646e87f48f571eac3f48118a337466c40551ad839a04628d5c90110151fc648187f090d3240443451a9816a1fc48d3c9030fa546961de83a2a347200c0fb4189810a06223d1c0d5016a1f443e987d50f3e1e8c3d388030fe21f9c0fb816d0b56046a8d0c7e911ba20428cfc11900da46763f1919b92021ee28ccc805232f240c3ef5195922623b28c9c7ad1025464640980b50f5a1f628c7c7c90f4e1f84078418d810a06328c6c20f047d0636070818ca31702d4419918992021f428c3c0670586461610a824ca3070d243b648e780ce0b0c10a824e8f631ec44734841809601da1d0c08503190e7e1d080bf073d1ed63da8840a303151c3b7517f843e088439947b38f6623f242ac855076145f60948340a2f71cf43378758a2f3059c0d1513da27a210a8bbc2f50619456e0f585c48ba31e142e8915b120d45d63a6917386921dba8b8c74d0f260d343b7513b8f1e44ea8b7c1290a4145b688c80348f6f1edc42a516b842e013c118514f897e151c8a75169820e45828b3c4bf22a145961d8831922c7215441dc9131075458617b915f86aa0c328aec5cd111e456e48488baa2b30df48abc1f30761455608481baa2a712fc2a491518b46453e08484ec8f5f1ebc42c514d898e15242ca810f09d945261a89148a2970bdc8a4c10f06191d7639a875ca28f165c3c651458e96153c3c9914386a61dba448c8f91121229645289130ff145060298230a27f244c452513d922623ca89dc68d0ed544e63d7883f063122664898898a26f0b8c0605135857e09f2899c75922631734897c8f711f222f2896c7390a5612e426c512b803600c42114219843244a610b83708a27145c28980eaa24f0fa423a51258f221dca891c7910f2a1a62426c9011099111603484470e9e1112890c86f223f23743f4511d888e18d631a863f0e65446e3c288c911f2242a88cc21904361cca88bc069088944563a585bea227077c2e051118f261dca887c3e507ce0c24399510d8176082a885c6d30f1944262f084b6a20f02fc10551058d321a4c3a48732a2070f0c176510181f6089c01a452385761baa23ac08908e9147629187290a3943fe2f685e70f1943f62ef90fb8bae1e32879c08907c643ca87cc06907c2111a03bc06300ed43de0ef85e10b8543d60318446a1e7120c23a50f18992132c87650ef8f0a0ebc483890910ad43b61178229006943ae2d2878c8abf157c874c785114a244c48250e7843a09f2872c7350eb6183c871c8f5118f242446350e1850e437e3c2882d11d2243286ec6d321b716743c650d98e621ca40f081e3067d435e3c8834f21ab155c3b750d381d2061a868c72d0e52196432982c50499433e39a86870a761d7a866c7350e821d72865cc5d06f62dfa550c37d06fe2d7253acaa106f629d2864c4c3098a00d2863c6b905aa1bda862c77705e60e0c1ba835ea187087415e8254a18315fc3ba85ab097a157a5ddcbbb176e14ec5e94bbb8a6214cc5dd50bf85aa1ae414350bd8476097a3acc7350eb1) (ReplayFast.packedGroup 6 0x108a98cc1b526320f261e4878ca63306d43c690ff0e220bbc98bc09f096949fe14c927ea62b0f143c65101a20209b2989c3b70572482a988c2e90f2e0f3a987c70f22054c3603281e701814c2e0379309a3fe024a386c70d0f194c1e36286aea60b458c1d751a38fc6468a981c6c10c414c0636092ff8bf2188297ec2bb05cd4bee15d86ff05d149160329244a5f311dc04952f78e221c243c652f58e060bb2979c4b109661c2487f52f1a1fe12c2977c5e104154bb62d0878ca5d70d7415587ef103e4bac007826ca5d70d740e7816aa5d30c3c1d252e787464b961d292e385fa0dc2970c39501814b7e14b92dd8d5e1cbc18652db8e221e32967c2b9259d4b6636590eaa5af07ac93752d58dd64b4e2ff86aea5a30f5c21c52cf83d60302966c0d9025d4b2e02b8422a593079c032926ea58f07dc04992c58f8e2012961d1bf084d4b062c68784a57f004c21c52bd8bf21aba95dc7e10f914ae62ff8658a56f465c07952b58d821aba959c7ef02d94ac628a9294a55f185c39952ada52203c2909c7bd0fc21f9c909806ea557034c07852a9807201b2953c11b2342091200ad11f00290d0e1a192a58e161c143c652a38f72498a950c29b0f194a7e0db849701454a7602180f0a537472c482529987c2108a94bc03308494a5688c8230a527046c948c7e30fb94a3e27f8120a51b1f448d1528b89ae03ca944c2c70dd54a1e17b8370a50b083c8d5881f047e09b4187835907394a0e28a8912a50313d4311844aa2034404411526181464984105527f8932029241ac2a1106a09aa93ec6b5118149ee16383a2a4f31b143c65277a236184a93ac61d084d49ae3ee80f0a49303540e287c90f8a1f2c3f387ef101204640b581f5061e0d641d4839ca4631ef403a5221892a029290fc3e1084d4866413826aa42703cc295811aa3a71e148e1c85f076147062ce820aa37f0f9c1f28732a35f013c14d849d0149467e16383a4a3231ef4036511d861649aa880c80f23190d0e25b926109650cee19d872b068542fe8e1843a8f4707443d147ad80f61eb2550c05f232129d602f91ae90170314405491380d24472488c08124311e7e030879e921f042c880426980fe09a2486c2a5233d24260409230920f01848e94903894646fa480c1c7249123e603480c091e3071c90f48e9838e484a470c07b2441237e15491c080e3016c038406d80b601b2039c05b00e501be02d806e80eb016c03a46118e6e1842309c7370c2505ae03e816a847f017c11f409580f6025204bc07b012d09ae03f826a82db01f40b6417180fa05c221ec061087910ee030843a812301ec04844678102119a21cc061087111060308440887f018421f416f80fa05ba122c05f0489090602f82408487017c121412180ba048208dc05d0235047602e811c823f017408f411980ba0462232c08108c911a60408468812701ec04944df8e72137a26ec73909b9136e39c84da84db01fc136446b810211aa3adc7350eb50d7e3bb835e8ac71dd42b145618eea15821b1c77706c50d863bb83608ebf1cd43af44d98e72136246ecaa114e923661bd90be8c2b1cdc30a460d8e6e1832307c7370c1d227647c889c907f23e441f481991f22062464c8f9119123064848906910b24244424829921220a23fdc9090ff51e9647887a4914323c445047e191e21f823e8c9010fa11e76480879c90f3240446c4861920221e242fc86110bd212e430884a90632184418481d90c22072400c861100122fe46088be915b2304456489591822252444c8c1111121de46088768fff23043ff48d591d22352443c8e9110d21d64748874919723a4465472592261c92468c91311a1214e42988e0916f214c45b486790a6219a45ac8b511bd22ce46e88b291472374451480991ba20223d0c9030f41219648188648f0b24443c2490b921e1e12483c9070f092416482878491db24343c247a992161e12392c8ed0e4900563d480148f4b1e9400a47a18f4200523cec79d00294806064805b240149ce1ae81cf05560e228c6c05f231946b606a805d235949a60e29268a3cf019c8f351fb8eea47ea8a7c5a3229d46063a59180a26b021c89a40a9810602a2052c08301490936033824c84ab019c12a425180ce0942127c067049d094e033825284fb021c13e50e7810e439a223c069088d04be032812e8147020c05140a181060282053c083014d434e04290d2830f02140c34185810a06120c5c085031511260348448a2771d2489d527187d2445a861c067218549be16380c0a4db1b3c3c65201a40201b2935cdb5032e366a934c07d01a606440b552678c0a00d2932c79b0f19472601d80cb240a4722416c8e91059498e06591c8a4c3126487f525f878e1e343678230a4bb1d2c3b551fd839e017c18991fca4b718742125259831e03c292bc7eb10a20e3a92ac5eb096d112e034844aa4a7077c2e352518b861714927c4c70af12096363829c8feb20943fa4851916a2142926c7890799492e099830c9107214c44147ef92021fba924c0d10231491e04281e5018149160ed80c09043085411847d7904209b205ac7d701691eb63d68094a4870d744e15241875607d291fc1d3244d48f603f91cca4770c4c3d5523990d21ee2475c8eb246f218442f83b4a46b13d42e3523380ce190c224518b84fe462a918c3db08d546be8d780b4a31b)) (q (ReplayFast.packedGroup 6 0x270c89c8fa50f0e516a89cc92313a2059c4cb4fa5816e00a40979397022e0d447d24997810602144cb8f109f4b4f0489c4f0d82ce020c0428fa51d36067478651398e820bcc94d913912694a6e179929b0e8224b429b944386321d743dac7b511fd4a6e3a082f322730de44e5c16706c244e442349979f56067475248ad816e02e41d388ac931f059c94d83609217022404386bd28ad22b64568787139522b609881350f1a0f3c359810f016e00a4097945528ba04c409a80ed0e6a45944e187772886248c4c7898906f216140b384bb12161ffc45681a30ac207cc2d485ef132d510e39a8777022e0bcc3a09443125a249c2c08375070644e43d45443a8862752a2ec131026a45944c9945f1265272e4e5945ca8bf510c4e7545d826204d48b289ab128a510c4ea87991479272e01480b7026204d4097945522ca270c042810f1396248c4c7899302ce14dc7d581f328b62622a2ac089010a493a4e5c5c928aa516c4e58fbaa8b702e404480870f2e516696a86aca8ab510c49685371f754b7601c806f23fe23828b2d45525ba4592a2bd2bd13354b7604180850f1606f409881bea2cb0224043810725b940b61ba916493a3263c29b89969397272c29b89d09f77021c0428fbb205a0d7482d51658e820bcc1c19164a8ab020c042813b026a06e2a29c7b309b551463a5876ea7034e043d453b1a7621362a20c083010a5102a27c7350eb223d40cdc8c711821c6c3074199833639f40cc8e9a833706840cd8f0ca89b1d2c2a787930edd512e47f875aa8933c3c0ce8e9ca88b06440c98e7e9d6b065c75a4ed99f6a3b640cb8f36a887020ca229443288f3b640c98fdaa88b02147da94438706270aa20cf3d1f76065c76e543f857a0874127543da33a0462a1dc2b7286950e602880a4844b04a425f84eb21f21482111c223044a1ccaa1bc07f05421f62a1ac215049d50ce25083db088248bc23554318bba1712a17c3c305cd50b625283db0c561102a15c0d5236550a604084a30fa1509e15781d70fa9509606380cd1b1d508e0f18367030950860ee80c0a83f1c3c1e182eea83b1c3c259541b856a0a3ca0cc21704f9505e35a93d8a82b19d430a9413a1c61d6aa02c06528094e0e2639382a823015c96149fba7f60304042837093c71d043ac49d793c6275c20089fa93c7101c1fe89e2a81f1cd4866837b23c550361bd82d521dd502e37994098f6223eaa03c6b10d8a11d2a02c0690a393cae15182a71e55500e2ae8464a3db0a0404891ed23ed50063278254a7ff1fa43e58092a7fb073406a816aa5f30ae41d252ef818600e497785e10962063c97c528b80864a2a9fdc087057e03029fcd12727ef1b1435547df88b6135c3ef806ea7eb034406a8e728fbf1f7c07945d98bb206d410553f381ce0e829f8c7a10f7546ce02e91b2a7df0a0410791f6a7db015c01a53eb8c024fa63a88732a7cf0784070812ea7cb141c22451b5838e46d408f53e383c60d9c15f839ca7c30d9c89a44df8b0e173445d88bd111e23dc26f84db089e1c643ac53df870209941b553dd8b4a027c0e053dba59e0f4a9dbc55722492fb6104859b276d2a26544837d17d94f662f9860ea7af12e429484daa7ab0d541e753d386aa47629e8c59b0f194f3e2cd84eaa79b1d3434793cb8f1e1db29e4c4c70ae94f1e06d8184a78b1cac8af53c38ff622ea9e0c381079d4efe15f83a4a77b15449d453bb8d821e329dcc3e9088d4ede2f783d3259e0f3a215c78f0f191086210801f08554ed647687b10ded4ece1f18422a763225448553af8f221e329d6c74b22854eae2bf85cea753165426084eca74f11c499953a5911e231c306871f09b14e8e2c6840708fd4e8626084f0a73f04a49cec7530a494e6e3a9833ea7331cb4310805707ca108a9cbc4bf09d94e563a98129067d4e4e17b939184ee0dc29c7c5f90d514e363cc8207079d4e2e2cb84710ae54e262cc9382a70f22ec2e6538587ea13aa9c1c17d0ae94e0644884daa6ff0afc1d1537d8f2e1e329bdc8bb117a223c47b84db0e321d729bcc11309e117f62fe85fb00694d8e2c59362a6ef13042b9537585c203029acc58126b147a68f483b083fb07f4060537391ee43329b8c2d50511222e445883105154dbe13b86aaa6db1e1438a875ca6d7478c3ac536984ee0daa9b3c27726cb0bdc1b5536380fa01ec1be936183e606929afd1fb11524d7647b875ca6b71e643c653598976158a9abc05f10e247148c993558faa002c1205353810212943e84fbf8b2e15e27c7c3e1222d3db602880a29ecf3d9c0e68f8e9ecf3db47b381d51f7d3db60e981cf03ae3db27c7c1d1039e3e3a9a8c43b247201c29a7c1df01814d3602e84ff12064484090534b8fc61f129a4c19d01214d1e15283ab07114d1601e80cb04ba117403853438bfe1aa29a0c59f03814cfe01e8451087648e40375043a08e413422d9042a08f114422a9046a67b0114051533b83c203840c253398da6127a99bc56d21a54b1604892c503ed4cd60e9831302314cce26385930b6e15ca998c23105f20c32997c3e1265b145c88b52bd8d864af2995c185031203a42b951018552083c1ae831322014ca62f4878ca4cf181c93353278c8a192c3995325810606fa991c5a30f194c861f683eb0e651f5e03f82ab06ba1f5a98fc31323fa468411f531d892e06d4051531ba37e) (q (ReplayFast.packedGroup 6 0x221c24049b38da6027c14e49b18d7a0dec168828c9343154c9d4499d80a202a24b1c089010e4b4a46bc96d1e2e26c44d088d7133a3ac44cd94171e2e26c44b189a111ae3ac44cd86b513661e4c46388e306a202e405b83a7079a0b2c37949b7a0da38fc228907691af235c52a49ab9c124004228900291af3c5c4d888d6934b269446748d784761d140448083010e1b1c357829d0d5a17c416586d50c5e235c4d2c81d04bd26865078a5c92c73c5c5078963045a1a424b1c9b1017200ac1268f17141e0d444d289a112c626d452549a593623c5c0448083010e26944d592bd0d8e1abc4ad829d0d5a17c435a82cb0daa1bcc472860e935726ac4d88f17136e1d6c47a88c70112021c95e86c70d5e29042f886b50c1d26de4d880b90056093478b83510112021c4da92bd136e1ad44cd49b7936602240418087257a1b1c4cd829d05961bcca0b88e5919223924d9c089010e1b544d949a5936202e4015824d06a2293c4d28967136b08ec80549b38d8e1ab24d8c9b11e2e283c4d98963149619cc4f449b3936225b4342866d13cd26c678b8a0f13621d2452e8a610d0625b24d8c65f1e2e283c1a88925136229644b1867d045a290a4d8cf17136219d4341822d12b526c61a8865f124a3c5c4b38679045a29124c3c749124b1e4c3b641999e2e283c4de9447130e0d440cc80ed021e26cc4a4822d13761ad44928679137e3e94a2689b9136a4f5c44988cb0c2a10044d74925845a26ec4d986750d6a1d044d889238be243920cccf17141e26f4a23898706a2020c042830d12461cac397822d124a26ec4a486b5289225044db877528b626fc3a081991311516e3c985550edd512678b8a0f137a26ec4c389b3136226fc7d284b693631ad404480870e82505420389b10da61aba491c083010a248aa23d4491372251c49285850b1e511aa2bcf7d1fee0c4c81854498b0e15fca23c9b3128226daa22c7350a76162c4cb5443a05e3b84140903c9f4b0d443c98fa4a88302e404480870e4e1d2476c53c18b3a4eb63cc9278a5371d243b651df8dfa12da8b2c0b9227300ac126502d8b5217327ddc73106193ec62a594509f4f08241e94fa5817202dc1d38f2d84120f3a51ec089010e4af4041802d00321b1451e4f1781120064043802b257a08c2787c89509b13c36364878c9db31abc35886c10dd53b2637187129d63022404392bc947b109c24f4a0f8106021c172890a94071e2c14e49e1810602142d18115037d251e0418085128d27562cd8545272d274625289cb8dbe22d43ec49c39386256c331895e938719c433e8a4093571d0439e899c932f4d743d44993816e02240429455131b17142bb49898e6a478c4b7c6830eb5251e2cf82070379251625d84da9283022404285951241248e10181b8924313042bc48ad8f1606f21cec67912cd0a0e45689210506459401480b7025e02e41ce894512460d544a046338c661cca4a2ca6101720224043854f28a224b63c3878f28b1248e09d8135139524864e1898d115b0a0c01480b7025e2484456854f14c124863c98a60915b02dc014812f050622b2485c6cd053922b69d68a60850722b4141894687a323b4465860c850724844e19165115a0a0c4a283810afa1e2c04480871312248c1e8892d0d5a1bfc485492d816e00a40978089010a059c496490b817200ac1268379010a242c4b689930dc62952485c7350eee0224043896f121623b446592bd0d5e17fc4cd899d0cc64f621e8c789249a04ec1e849938ce208ec7d84989938626341414921850622b44e18989124226364cb89aa931322b44a3c78b126b021c05c808928b124b6515892d126a131c285857a925b022499985951f7628f2493c29d01720bb2141d1650506251218cc3190f6a1d6a490c78b0106021c172829c85070a0c45680b701720e9c49089238f12477a490c9cb0276020c0428ed8907b19f433a8962850722b48b289c3017202dc1ce8283124626241bc857d0e6a1ddc0418085107a230442b83b103de272c09a94471f6920f63c58083010e242c4b7829d05960ebc42c88f7045a266c4a386bb0cfa26343af859d0b422742141c8ad0afa1e2c39a916513861ddc08b8083010e0bcc3a0892d124e0dd418c883d107e21144608859218a0ebc1658283053a2482496c0b701720e748b289c3005204bc0448083132624b4999820b139604d4a2380851f69272e0418085126724cc501492da8ba24b24c9c3790e820bcc08b89ca915b45944a289c3115a04dc0a18993027a3c32456c8ad1325273e3a09442932702dc014812f28aa28aa49ac083010e0d7476481971e5924cea228f17032e3ac2496c9c322ca24cc1bc89930e820bcc08b80b9016e020c1ce89cf070640b418c944506c2211441e48ad816e00a409788ad272e45944e180b9126a0e744d5892d132f0e0c4ea492d822e24b40b38083010a3c3c74e819d205a2752496c74105e61cd43bb8089010e24b449384bb0b020dd41c18319107a23bc46085f10d661aba49ac0b7005204bc456939722ca270c49a8209128a059c4cb89e1141d280ea248fa693c314e44f84935915a45944e18fa50052045c05b812f272e04ec49a91391406510429c89e0a27300a409d80b7025e4e5ca208fbb8a6e283a49ac923126a24b429b913907023eea89cc74105e6510a7d2c0b7005204bc456939722ca) (ReplayFast.packedGroup 6 0x1940318da5038e12dc0338dab00d236cc02c870f23be36b46de8f2b019a12a43158e570882003400891b29caf21bc8e2911f0faa002408d4dfd80c6019c6d580691b6636eca608a3f8c5228fc526491b940e172432d806900c6246c71a814f1cb5281e2e489e50cb602ec034806700ca018c293853b0a6a14bca388a091432293428e949d0b861d4c9d489a31236383c11d896492372794a79891a939739bc2278e569237196c031830b140e12dc71e92a5123615f4898491b8616279432d8dfd00ce019403180591c12371c25b81c70dda281c3af8e3d1236477c38794b51c7e388c254862b019a272a503c0630cb612dc71c80671c1227940138017089e18a471984e70ab2109ca6784df949a137c5034dfd80c637f471c81491be537f60a781471bf928fe337867b147d540639687270a4153fe2d092a490ef21dc47e46d1817a1c1c34c86d105d153f603e880aa9f74a9425b54f9a6a61ee2a7bc87b101953d62f9860c929f0abc913465b8cb60c2c4a750a5a3be4292a79c53b0a6a043c50454718a7614d42978a1914121d3ca4e4f4f88a2115485190b9096211dc24194c1216d196e0338f4f0cb6114422b8f291e9a12dc25890810906124437684771eba12841ed94eb1eca0ac43159470a9e301640e39188a9830f6c25080bb0c4617142e184f50ab65304220465b9e9e01a40338f251eae12dc258908108ba096c7a284910cb63d64a75c7010f19196e0348f5700ce3c9436a862712ba195e32d87270cad3d3e4f28f4f096e12c4a7585270a7614d42978a09143253be2d09396a9db122474154eb80ce01a4792870f1e66095c32f89650ebe23f445f85cd0afa4a927a7c4511e8f12c425b91df29ce3d3ca7594e91e8d53ae0338f230c560ac425484b108ee12dc37683db28e153a624292a49e7339d40e38e70929f01a44a78f3b096e12c422884571e723cfca73c4912549253e4a7814900d2536ca73907108a212dc258908129c6419aa73c06929b6115422d906329cb12dc258908129c71244a70c70b0f19536ea6d845f29bf115483a54dba0e2115c83e494f80ca018c0b0894f13ca01a42ac84e729b65376a6e845d08a241d2a6ed06308ae41aaa6dc4b700ce1c3ca6d94d708a25372a6dc06300d2477c4db84b70e1e1bb425880bb29aa171483454d588ee01a4033806500b2114401e90031f0e3f7c81a82b10192071c03687b90f761f049a987c7107241bc16e848903e6024c76d494f8a4e1524a6a845708a2019c25b84b1129e536c387927529bb400412b9032a4eb009c00b9274a9b7019c805906b04ae124497b903c929f27944b284df129d5366a43800d0881535603490730a125352a6bc06900ce400c12d948d0e1e41d2a6ac0bb0b8612c425b806900ce400c2cb949b254a4bdc38090750cb6523483b862712b9534e03d803901261f243e287bd0fce1f44036823902314aee0ce92ba9f53534c7d481971d65534e0ce81911d4153462cb94bca99f1a243a79490a99b11c435454cb86260abc8da54c989ea1712a63c56f0b8553163118696a987009c00b86cb0d921092a60d22f08c948562d19214a97f0f6c232542b839a50aaa5ec0bb004643ac0c354bb89761364446913f0ac2064407854b98b2a1e32a5bd4b71b1e065c6eb54b7833a06446c652bb81264aec07954b585620a8c71f86ff1c454fc69f8806ea967161c2e754b1802600149a854af8b8a37faa56c06900c619cc21b8e5ea95707bc0ac54a98d7a1852a53c2e507a5529605d85c49323285c3468990869b1d341a68924a9471b443c654a189721362a4fc2d907694cfe1eb933e93bf273416c8a1693bb277c294853513b9277e4ef852b142520de41b82daa93b01a403284bf0a41414e85c920b20a527961aa89e500c6527471d89e5293a0194034851d20f641cc7c5845509f627724c8ca15132208ec4a9549d817601a403285c50b861d2c2638520a93712c48a39081896e1b2c2584a5180ca018c6e983131c9127962a78a510ed202ec03385c5201229444f280bb0b8a1da403491df20e618ac84049e594a21da405d85550a9e17140138017096e1a3434789e5140e28fc213840120d129461aa949d0176153c2e28a512935527603480670e924ae2528c9ed14a210dc50d549b80d241caa4cc59902fa06eaa4bc4910f194bd605e92f4a92b0a3c17354938b321e328aed15d09b152460348067291f17dc32c548d80d2018c71a82572069522e01384850ad211d2a44c6a50d4e194a9a3c1c9268d521e1519356a90b0a8c550479f8f3e0902a41c3d7089a10e2a40c2b1048151fe2ff86b0a8fb17fc329522b858648aaa3dc48d28f30f8c23a547781a6065c0b65475854e031c3ea456d8ada0e82a39d17f049951c623386db116a22028f6c35d050251c40b58003001e47b2a38c7f70fd2209c3e58269000a0242a37c0a128db43ac052546b8aba05c28f6c2a123d951a60e680d502410fc61f88732a8cf15bc893546585520912a31c1d3024151868f4875ea8bf0194031820902b55176033824f00560302a26c8f5118e1832452c8a50349512639e8758a88f1d4c39952d38d764b4a9ebc4c308494ece1a39176a5a70ffc33d860c9f4b07749fd49e988024e924dcc37f1371279e3c581bd0376013405249bf88e2127a4dec889119926ee3108057276526e635f808f11da)))) (q (q (ReplayFast.packedGroup 6 0x5014034806700ca0c5480e897d1ef10c5650a806900ca0c541858f04862b084c18a85a9280a01a432d904d12fb13e450d465b85460f1412b80cb0426075418a8a150cb616a4a028813244e0c3c4be80691ea642344ef80bd01761e641d2465ba9f6196a7aac0cb04ae0a8c3e891b30f72000c036465b8b52501432d806700ca3d5422b9055204e254c7d04f558b52501432d806906163d4a32dc06908be115432d8a131eaa172c7ab81471fe1196e22a806900ce019427c852f1f02196c7bc4f5580d2019c50989910b963c940a38fca942b0f140348315042616a4a02806700ca28548388f89200e40e44a9c4ff04ae254a50ac069042616a4a02806700ca11547c39003291a25f627c8952878b01a4032806312fa38d471c8453089a38f4719904f078a53ea4beca15062a084c2d4940500ce018c4be909d028e3d6c27b8f55142626442e58dec9eb701a403280631eb54276258806900ce019403180591c5a396c6e88e13094e0754a7d8e6b089e18a412c8e51090612547308d9d1206031ca43497d842616a4034806500c625f472d8dd109fe4266a028a1a92fb084c50a831512f9116622984591c9925f62d4897d0f2a277e0a385ee92fb16a4a02806900ca018c00b8025096642647148dcd09f2277c3c685ef0da6497c4be50998b52501427b8a1a93bf1e644ef4a15862a084c2d4940500d2019c03280631b5a36cc6d78da51b5636dc27f8453089a36ec6d8904f2132264450a89df93be254a50ac06300ce36ac0348db3004e005c25686fd084a36f43448a14932312dc50986ed0a7628641a78990a1334d6ca7d4315817a01a40318315213236cc6db8453089a36ec6d8870f2416413c9ad84b6a1330c5405e909908a2115c22a8f611e923d1c905904f26b5426605e806900ca018c79d8f5308be3d5c987815a942b18ac50a4f5b9b9a37e427c85cb14253d5603184f708a6284c2e58e00862b01a40328063062a3d6c71a8e39089a4bdc7198f55096d3d6e034806500c6536c38784b71eb641c422d8f5520c53d6e032806308a211548338f55a09e0f1687f8160862b084c18a83c51bfb02f497b82ec940b281484c845f2139281622d845d21611c96228845708aa428a18ac5a90f1a051c2f790808427084c18a87251bfa281422884551eaa3d6a80fc0bd21461c3c80f84b29eab3d542eb90a09eb737f45028213062a1c947ad509b841e2a827adcf5b08aa115c228878d209e428c95290898d8a12ca824c2a910d928163928069140a084c1859070940b37f422f845b062a084c3928a050bae3d6c0349049213a414e3c6904f8926530c25950499bfa0c541098725140a175c9529048844b1d4c11250499bfa0c541098725140a175c7ad8f62a03f442c1744f63a4f212ca7afc5330a562822502cf5b00d242bc22d845f213642cc5038a049eb702f403487991eb63d7c2ef90af209e117c90590b29ebf1e6405e845708aa177c8294f5b9eb611542ef830b20f53d6e034806712d2177c80f496984ae25a27aac027002e13a4789c59d084537f610983150e4a37f403280630bc23c4c0b04f4b8cde2572795ce5f089a3952793c017014a3c76366878c9e270c2c1094f09838e07e24beca17139a0b544be4dfd80c60c2c71d4a07804e005c24884e908452816952878d092612ca392c3150426018c39285db029e38ea4f9c0bd05d9275e4eb89f307fe28124a2c58112891c9618a8213140e1c92518c705090e12ca503c45100d2176c5034725862a084c2ed8724945b009c00b84270d9e108a392c0690e4a281e0a790728e4b115c2f285e90aa61c924aad08926264122392c725214e41a43b492a50f1a246e25986cf0d311c960138017084e49b421144df8bb641a21eece3d089e38ca18ac4df1471084e031806904263d54032831509be084c1ee806300d236cc0338f25096e1c3c32d8f3287bb018c0348db31eaa02ec7ab845f1ea6176c4f28a35096e19bc33d8a31145a533c2e2421389be019c109845108ae11541ee8f611e9a3ca47b185db096e12c48408477090612447ae94c1146218aca758f6487bb084c22883dd1e8d196e12b895487bb084c228845507ba019c03280591ebe3c9c7848f4b0bd617942f48f1d0e4a124c241865b1e2652f42b984e124e91c9601380170aa6108a32dc0d5038e032423b8483092a3d6c74484a107bf064ca6943dd80c6019418ac5db0bc2056a109c0630cb60c544f2874b0a961e446db876b089a084c6d843158cb6018c0338dab1b72137c1ee8a35062a36ec314867b096e28c4a678a2c862b137c0318db90cb60f7418a8dae87bb019403185e10a9a056a18ac4f500c6019c6d5806900ca477c7378dbd1b5218ac0aa8a310e9e197439685208427275493a42118426084439243118c560ac43ea91c5088200441ef83dd239a0c5418887590e4a23ca32dc0631b7201946d28daf09be196c6d481551b6e13ec2f08a128cb7018c6dc806503de056c2ed8063294a36e226fc0bb00d2019c032806300b2172432d89e5140e246c6d98daf1b4a36e46db84b7096211dc0aa8da9038e137c2ac85c10b42156c26084f10906125420c8db51b12020425083db1bfa1194062870f23be220c6d68f2b0fb5137e0318db700ce36ac6dc80691b6617244f28027002e13d42a485091cde36ec22786291b62109ca4884de9cdf) (q (ReplayFast.packedGroup 6 0x12cc2ce8f629437051c1e280ed1436277e48b895780c601940ad491780c601a40328dcd0bc217ac72e84f91cb50f1627a806300d201946e68e35078a396c25884b7122e1da4a7f8558922f420425b84b100c601a471a80651b9a0f1472d84f51cbe0d542ac89df12ca19ec337895712ba106448b49df80d2018c72f80671c1e1a1ca568259149a38a43818656878b13e4188c52f0a66084e4f28a34828f01a40318213028e0f141888dbd1b5e277c0a78db293bf018c4ef8db09b4b18a412c82a3019a4d5c220800d002652124efcda500c6113c4ef4da580ca018c0aa814f1b4a36a427f8e6e9e03168425f84f09b5f36f425b8311078a084c034806700ca018c02c80171b5e38d47048dc71c66129c1ee81d509fe0f5c8ef870f136e388c315844110e63c046ca929f254936c60a78db09e071c1c8814f0180f60a8c06387da9b7b051c6ddc5e51b7536d62f48db50f1936ee2f4878d0d8242226dac78709323c9c2594d8180d2019c3a78658942b12cc36489d693bf053c6dd4919861e047a188c14700d2019c18889192006053c7924919828e277c48c89f38bd217943c649198622051c48c89f300d205540a78f1893e70c440a380691e7605247ef4919896e1bb425889f3007a117418883c5028e084c034805903de03240e58a1529ba535c8ef870f00da41dca6a87b909560ac448c87d0942b072c06484b7096201a402c814f1eae28548ef870f1eb23ccc255825700da1ee4a1487d11ea201eca764d7f862623a24efc9f308ba0c440a38d7f13be01a47ab891b8ed2246a6bfc3c500d2537450bc7052111246e382891a940f17ac84049f386220f140a3806920c6053c7a249178bee1882405c8fb0ebd1bd6151880a862327cc22b84510426129c1e2814700d2019c03180591b6a075427f8a0729ba400418884b723be1c3c4db90330c56032c12b94d91ea90c4603390011b0235fc27f81d5094e149c02c84ad0bd63f742a685570192285c48b895314320c443af94090de9281e1098147078a114422b89f31b6a019c0a78f231e9a36f43b4859d0a9a281c4a98f309b7b3d1c7a64db78b6222dc3f64db580ca3e140a78f029b4f17ac7ee49f38426051c1e2845113e6369c0a78db49b4f019478184ff1b4d36d66da89f308a20f14109806700ca3e1480084b312a61c3c8194db5828e36b62a684b09b4f129c033806500b23c0c7918f4709661c2c0ea85e50e1e3c9c7988e8100f63d5250dc5e5254927ce22b8451078a051c03494dd029e3d321e2c147004e005c1e284e18846154c25843c5878a051c0a7814713e61382503c6d10e1927ce2ce8a0689c3018c27083f5042601944f984ff1b4a115c7a38f0a93e7084c27083c507ea051c50d84571e8e369a386d3150e1a27ca6d5c61d0461369e50d8477094e019c0328f291e16120c24a84b71eba3a2c04083db0072030c6d3942d1eca1c0c79a8257054653c40aa8f1e9b4f21ac511c87b08cd286e0318477094e02ec033806500b2008c6d28dab14361244241849503aa36d46c483db144636ec314890310d621ec232855b0aba369c0c38a2582aa0702511c4b700c6019c6d5805923be1c3c6de8dad285a4714a3a4a1b80f602046c4848d1b69285603380691e4a0a8c15782b11e663d047ac83b70dfe27ca4efc14f028d21de3d9875e89c3051c27085e5140d138651c8147042616a41e2806900ca12c40a78f0503aa120c7a884a313be413c24884e10ae628542a4841907ea149c50d8a23144a19ec3af887708c1286e2d58a1a942b1d9c3c649df80d212c40a784951d0601ec248904f0f1a01a40328f0500ce3c940318db3096e01643b387110ab23ccc27a8f54878b051c034806700c60f1482789df1c6a4ca425b94d70f1a4a943c7870120ea259432b8f4a93bf277c82783c500c6051c1098a151b5e4ca40318027002e108c2418e37092a11dc25b8db724ea38f26dbc3db00c601946e381d500ce382425380bb00b2008c314890310d621ec232855b0aba377c0c392f70352388ca128259290d285610984a7004e005c4ef8423092a120c1e2814700ce019402c8457142a41e47c6900b1dc202040ea84ff0186281c25b8db71eaa40f26dbc067201601947c68027002e108c241907900b21c0c84182b11cae50b250ac9df24e9281e827932893bf018c0a3821300d2019c03284e71b5e3cec7808f2108ae3cfc4ef8f150bd612dc387854912a63cba4efc06500c652aa1e2c147004e005c272849108450c56398872b0a49051e0138017062a051c1e289df0922108c2cd84b093bf01a403189cd87be38d422d906287bf11542268e32878b051c18a806900c63cf471c9071140e11448334147842616a4a028315028e16742cd8027002e108c1ef830b078925f639f875c87bf0d547af89ff0a7228620a3c315042616a4a02806500c612c424885a10b4a051c1e283df02b60d5c88643c580d2018c6db8f5308a23d220a3c3150f1612c43c4949b297a121424b85a50b42124423b857d042616a4a02806500c6051c1aa835107be0f144be84ff1ba211447cb497d942627fc4978a19139a4dec32dc1f30ba90f7e4ee8f5f13fd0f16034806700ca018c02c8e5b1f3640747f78eef21563f140ea80c9094603541ef431580ca0f1450a831508aa196c1858f068cb7084c18a84ff0b52426218ac2130b52) (ReplayFast.packedGroup 6 0x116c7c9901310da421248dc0cb00d2019c0328f9b203a4234436c257054648fa411d0ff096212dc1e294e087ef0fdc05e8f03140e1c1e034904f14090fde97983c3078a43fc97b84b6878b02ec2d291c08713125450242998426051c03483c51fbe21b47eb838907ee0a64383891b10463fc248dc06908be3fbc48ac4610961208e00b80a30e1a1f362cf84b08e0f0fdc14c8069123a3fc424b870c87ef01a405e8017014202942d2891d1fe21c3438382e8871301a401d8eb301860e241fb87c9012209fc05e891487ef01a475980c300ca3dc406880671f9600ec3de87e700da4cd412d8fe526263fc21c4c0691d6601947b880d100ce3f2c01d80bd0176008c0c78fa9030a0d643e68fe503a60abc18993350fd621441c483a905ce09fc14783f71f9d1f3601180bb030a0d6405e8069076e508c7e7920907ef019c0348fcb041e0aa4061807b00b2009c00b91f71046209c3de87a50f9a01b4470825b08ee0fdc7f8925b1fd121b60a3806900ca0f147b880d100ce3f2c10980bb0046498c15187b9103e1f8c99a8fe51236063c4368eb31f52508c0c28fcf06b24fba436c14704260f140348fdf1236063c07680671f96498c3dc87c1107246ac15182570196005c05080a304fe0b6c4368ff1123b117424a8fe890db1bb403380691f96018c03282911f9e056c43687692989246e03480651ee2034403391c91f9524561a882e68ecf051c076806500c605621e2c3c5038e019403481cb1f3a07147b58213028e018c07687670bb6056a3b3c06500d2019c7bc80c9007612c484084b708ee0f1c7cf845d04b63e4c03684950f763a443e389dc878f4a9438594d0878b084c0a380c9007602ec0348023078a12c484084b708ee1d9c1e3891b0b4216942cb8491030e3ea448a892b143611741fc8da90f922774779870f1da2095c48e4da9819200ec034806500b21ef403692631b323e7c3878f809b331f9c0688901046e1e9250dc0bd017601a40328ee91f263f0c4ee80d124921f2484287e72669246e23b80c9007601a402c878d254a4bdc380891b08ba096c03687b90f761f1c4ee8ed11dea3ba4151848326a63bb248dc03b1de641444ee91ff24c50f1e25b9081096212542448497019200ec03480590f1a4a9497b8701078e0ac448d845d04b6425ca7c806c92370ac4064806900b242b4828935325451d9e25b84b1042601a40a3806720061d9c75f8495092e404c952845d20411d9e032806900ce3de406884b108ee4204064803b033a277495d87c90f96134c3f39213101223c480e81f709ea15644f287670b561e34a4d85a5126121d60ce918f13b90f1e84f845d21690f160a383c7078a018c076806502b611862f28db4878b084c0a380c90076201c3de806d100a1f1c076806900ce0194031805926820f1448a815b0a4e154c2a68557125624bc49f873909721cfc343875911f623cc43a889908c2140c1fe83f901a227743d08ebf1ab208421e3c5c9042603240fb83c58176063c0118069028e084c1e28fa9030e164c0ce8edb01da0f1c8278ee908b61174777891b1de50f1e03280630f1a17a40ad43c5831e005c051859d01da01940318db502b5084e0348063028e019471a8dcd01a20f141098e5b078e37e40e3811b0fce201c50d85e51b5203146cc4da98bca1724031806900ca37340e381f7033a36666da8d989437018c03480651b9a051c71a83c5078e37e40e380d102361f9403180691bf212c450d8da9007e010c6cc84951c9936a623b87c700c601a40328dcd01a2019c707805913ba366424a8e4d0912295c72c8e1d07b228224eec19d13b9295e00b8a2d8522028250dc477232e1f1c031806900ca37346fc80d1031e27fc6cc8495253a3932504c07f041e1e824ffc03f13bb031404943c780d2018c10981551cb5084e03180690176009c00b852713fe134c29a84d70a723934211821314ae0f1c2ce820b06ae28d21e3ca2d0f1a0f1c88685e30f22501450c421393fe134c013801700d2018c26b8e4d084628b429c85350b4a282410980ed0381084e293878d042616a4a02820513b9084e03480631cba178c1094a09804e005c24a842293ff018c03480650a4e03b405d8023140228246cc89ff1bc6061c0d5815a93ff018c03480651b9a03b45008a091b32149c0688017039a046c3f287f11436028c05086d314ae36a424b8db313fe2844279816728f63964a35878d1cba178c8894db38da601a4032851d0f1a0f1c2f1910c9b5324bca77892a94af018c032852701da056a50dc06300d201946e680d1039a046c3f291970fe228246cc852701da063c079816d00863934a3d8e590aba39740ad91af017606d43c685e30b852826031806900ca37340688a091bc6073494989d6941300fc031806900ca373406880671c1e02f405d8023030e0e840c780f30fba1f843f187c9266a046c72180ab038e0d9c0488df91c3a09fc140942f1c512806293806900ca4ea44ff851d0b5216dc4f289df940214ec50449d7807e065c07949658fc21fca4b0c027002e166c7894917833a4b1a1e2c3c500c601a40a380ed004e005c48b89df0aa6155c4b084ad0846393450a92ff13ad258603480631cbe2594343868112c1259603480631cbe295c3428964922f051c0318065078a245c0768a1b1b52056a6d8c03f1b5f031495d4da98bd2))) (q (ReplayFast.packedGroup 6 0x10cc8d3491b89a61562411c19d007603449024767818600ec0138017004a18746d4842504621f8423b827f0f92238204bc14701da0194031809702b50f160ce81911d49025e3b383c50bc250142f385ed012e084c22b845108aa019c80a90a1203e254c8234767878a174e2f385ed20a50f1610982350ba60f142d484ff280a208a1e2c2130ba6025c0a3823501da0194031815b13ca1154228845700ce12c484084b7078a4a943c690271e9e1c04526862b21750f1603383c509220ee41a59015210e0c4c4d145d3947212c423b8213012e11540a3845701a203b403380590ebe23f445f87670e4a409c6fc8299216e3bec25083db018608f42e985d503aa162ca694767896e1bb40a380970426114422a80670e1e1d9c8239015214a498c15184a90c561ee443c86de8ecf084c04b845508ae1d7c47e88bf096211dc0a380ed0176019c02c8299092249d49d493970b821d9c21784ff0866409477c823d0ba51d9e0a380970426115c01d845501a203b4032806314261d7c0ad88fd03de22fc2e985d507ee161c2c592b70fc90f7e05d806900ca009c00b851d0ece108c9d485c2812f051c04b821309f608d407683df1236178484c491b89621d9c509853b10470d5450c476780d2019428e94ef0b5227944ef85350a7228d21efc0ed12ad025e0a380ed00ca018c0ad823506a2051c10983df096211dc03180d1017a02ec10583c5031e1d9c6ce803f104613d448d87e50f8e025c049827f018e0b9c716491b80c6019c70980bd01764cd408e92e91c8d208e03182130176051c1ef820b09620f143b38d9d031e208c2e28e689047051c01f80d104264ab41fb47a5876a175445f885c8ecf018c14c83431ca2113c73543df81a202ec0318023002e17242f094051cd2075425384ff07ee1fb410288b7125e16c42ad81871bce065c2ae8d9d1cc20f7624480a2846b018c11a82130f4a0f7c71c87670bd612c410980630f4a08d41ee83df1c721d9c2f584b712363654a7488229237125c1a148238426018c11a8e370942020423b81470f4a38cc1eb83df1c720f740328dc700ce382402c823d144637cc50385eb096e52d438783c71c46377c06381cd0fa51e960318065046a371c0338e090426246c23b8483092238dc25083db104612dc51187e50f4a075471d92a525ee38f4a608e230c5209644ae47a5846a018c02c814700ce38240328dc70532365448d84770426120c71b84a107b608f46f980d10176046c27a84fb09fe38e4a188e3a847b00fc03d80d1038e277406287c90f8a1f9c3d287d1047a0462411c767028e03b403280631045246e0a380ed00ca018c2588767104717ac0af4299a09e125425884b30f2a25843c64235842601a422b82350186032414c94dd29b63b847f184950e0f17ac2584299846a032406580c305323b3450b8fd2853308d406480c30426114422a870f096612dc14c84951b4e419a14cceaf0bd63b7211ac1470532084c2288455017a01a4033823529ba419c800926320664834387920b052e12dc2f2935a846b009c00b904f046a18742128491254a1e3425b87910d310ef682780bd0e1e482c25984b709224d6a11ac21308ae01a4013801729b608d483c848309c108d610984570532051c033900b24c640f40328f8d01a201a4a6d803b00da016404084a107b608d43f2933520be0ef47f18901038e366411c87d4877b17ac1de84b1096e0f1497b423580ca3e34033900b017a01643d08a09046e08d481787ab051e071c0e982e71fc60ef482f42998426115c03487b910c20a64a6e94db0ece17ac2588477090641e425083db08cd0a6614c87670e0e17aca72470780c6051c07684df80ca057a1fbc1d5071313fc08d42998f721f8c109845108aa051c03290671f0a034414c85eb09be3f7427f88f08533084c228806720021ee443c806900c612dc8ef86ed0e1e26dc81984a90c560a9c36d4213828e01a4033821305320e2480183f70e0e53742f584b1096e477c37694d70e1e41dc81a82a70196498c3e0883905ba0ea41e292a48e0f0fdc109814700d20e240339003053200ec383907504b6413c2f584b1096e11dc24884951db6030c03687bb0f8e024c0c7937d22191c1e1fb81470712084c14c803b00ca01a47c380bb00b217ac50b84b1096e477c76d84830dda535c387907700f6030c837806d206a0a9c25287b90f761f043e887c71072075416e907307524bba1fbc14700ca0e2403180ed02bd0e2614c821300d2009c00b83f7104624741c4904d08be36cc8284389923a208c14c81470426246c50b806907121c1c978491b9436034406580ed017601a403380591b6a36f46fc891b08be408485682a324c61ee43dd87e30f8e4cd484883b925de36ac859491b819602ec034806700b2407448d90ab0546498c1dc87b90f761f1c9778dab215d37e601380171bc7120c8798dcda752108a6decef308be3bba6dac027002e36ce92d904f092243fca7d4dab83aa50a26d4d27509a603d250dc0cb007601a40338065002e00947bc8f9b04ae117c0368f9f0f761f1c50b8e91143611dc04a827f1b55286e013801724b5285e00b931d068524760aa829890470a6410980691046055450248238532208c109486d85aa0dec1da4823942e21b42f3935b104521b61fb908110460ee4034806700ca055482180cb1236) (q (ReplayFast.packedGroup 6 0x46ca3d0c0631bee113c70083c7946227cc25894e9096d00961098097046e245416d823502aa051c068806700c6016401283c709420f6c3d08e0d1bee389c72082a3038e033491d47a181a2019c031805900861e846f68df11bea0a8c0e9933506261eac3f29425232e28243d18dee8f43010c068806700c601640e387a11c4a381c99a8313055e1f943d591971412031470d8d930f47496452b47a1838e113c06880ed0176019c0318059019a1e8470b8e0b0ed20eac1528461123613d427f81f903ea38542e4819d096215642e08d91092e4e823d0c0cd038e034405d805905461eac23084f509fe294426ac5db0b890f1e033806300b237ec7088e4f1c5639140e3844f019a0a8c1d583131cca246c0fc87ab0b9212a48ef8e66804b084c04b8237122a0b6c11a8155028e034405e806700c6016401283c71bf638447278e2b038e0f5c02180cd05461f043f887c71412387c26a93e104fa37941ac819127f9135613f82912692366a230c1c7019a46ca1e3c21307b6128411a8097046e245416d8155028e018c1e384610962420425b8477093e1e8c3c485a50b2e1684021844f297a52dc495893109aa10043ba893712a61e842a789e509fe24ba3d0c1c712561ce411b80970a4e051c068806700c601642ac893f09ea533c3af811b127623cc3f2873d0f8e1e844ee82111b21254e03194b700ce01646f68df11c02375ca1282a30ed20734480446182aa018c2f285db0bd2154c23081c703aa37fa230c78d09421b1423047a380ce018c02c8e0d1bee08f46cb446180ce018c2598a15254a38346fb8e271ca6395427f8da4878f128406887a308c20f1a48ec1d509fe033415191b2878f128403184b1210212dc24b891d12aa071c4b48953019a0f1c7174969a54a019c0318e2f0546385a4aac063078e38024a9c4b108ee12dc84083db094202ec031805923661f0427a84ff10f611942ad85c1078e39b248ec0bd0176019c031844f1c1a37dc713878d0c52071c066825905460eec9748a748f4703b4033806300b2005c23084b1096e1e8c24b86ed089e06ec7068df71c4e02840e380cd04b20a8c8c547a3896212dc24b80bb00ce018c9528e2f1c0237ac70b9251019a0a8c0c887a31cd9245648e808100c6245424b84890932393c3c68461089e12dc3858e64923b01f4040807b00c6365c6c68d9b089e522c6d092a514624ca425b47c18fca1f043e9490181a246cc3e884f50fba240248dc80710061f9c3e887c18866046a16dc237012e08d410982db028d1c261db83a485b70554034806700c608e416d87090e061c4432b89cb0ece1794a4d84b1297a169424b94b7127618943158e168ecf4bdc16dc4b3096e0b6c368c5e50bd2442a16dc0bd05d108e605e86d0846f025c11a81550426051c00b845108ae08dc11c82991fda0b6c7ea927f0e1e1c342f284b685b7019c14c8fc901a2498c3dc87e307ee3fac2ed84b1096e125c9524239846e084c22b8451028e025c11a815501a2019c11c8fcd1f921d9c7554239846e084c22b8451012e08d40aa80bd04720b6c7f686d18ed21c3c90586d1096e179498a42dba09e138424893151bf908e611b8097046a0554109814704720b6c06180cb1d590b6e270847702aa03443e092630f721f8c1fb891b05b63adc37685db096d1386013801709c1246e93187bb0f8e00ec48d80948f83115c0688ead0ece3f6216dc45700760344931825705461eec3e0919710720b6c48d8da91d71246e13f80d124c61ee43f193350f76465c3e38457007600940498281032e36a47d68fe727c23f4211cc2370426114404b823502aa25a47ea42378426115c22881470076025c06880590192071c11b85e5096212dc23b8491092e121448e823913463b3c822819d0942534a11bc21308ae11440a38097046a016448d823912a6420425b823725b60a6425b92a5209508de2588477096e016411c845708a225544d182371d9d268e0e380c901a21c3c3818eeb2152067425494d292ab12c423b84b700b208e422b803b01a225543f287c7232e277497b8da91dad25562588477096e016411c845701a202ec1fb88f109ea10bc219823d0b8a3bf43878ed492a7071c064803b01a202f401380170b92176c2f4855312aa254c2118477095a245c4d183f7266a3bf477293131da9268e06480bd0fce201c0fc83a905da49d476b4953838e03444a987e7100e07dc0fc819d07523bac9058ece92ab17240e380c9002e0a644d1895387ee4cd44aa90a69237071c064821308ae11440a3803b012e0344033891b0bb617a42a98953136e0fdc14c9016936f1724064801713471f9c40381f7031e255e95080a092a7025c2ed85c9038e051c068821300ce254c75e9017033a468c1fb4953812e176c0a3821300ce009c00b842308ee49d40688ec5205227749a583f69237071c064803b0a4e034403384b108ee246c48e848329f63b14811819d13ba4aec25083db0f921f143e587e10fce218440483f708ca07dc2bf94ba923b12c423b84b700ce016480c8ebd23be1c3c03d89dd20363fec3e284a9054e1f4248dc4b70962019c24a92a52031240648d80f29047156c2324239838e0324068926304ae0a8c3dc87bd0fc646ac478843708664d5211bc19d00f6032401d80d100b2208c03692ad038e032401d80d1120223c411c8237085e) (ReplayFast.packedGroup 6 0x46d26ebc6b50f09375629a85371969374647a87589b9707cc2ea93c30345327629a85370a5232726e1c1d90415370615291ec937316444dc4dbd80ae496a6ddc0c525891f5e0e787d68427198c1094025818a00924dac671136936d602f94269b6703240fb42258a9208926d7c1d526992816157931e8a071cfc281487586f221d24ebc0d313ad1c963928a049b570744a3549bf8b2e26fa2ecc1df0bb136a615c9420949b077ca184269855609a2486c0cd121924262508908920f0ab4483490380c2240a50dc599149928462ca8a1a843f087c5084da783ca531a1e3c1e5078d277601f89dc9b4b1e5ca534a3d8b3a28f21abc35728b5368e0f3922a9b431984a0b4d9d858a50026ccc1eb233d365e2cc938291c3030c4704d958d864e3a2b6c1e50ad9364e3c88fb09b23041c9d94d8f83ca4cda544c04d253d295e15e90e693eb15fc2c489f494a318ac3cf4a4d82fa15da51fc17d0aea1cc41b84a398582030251ac5071f1d28c647b875a943705f448a4a19842a093250bc2fd0679285633386bd27b1284e15b825294230c7c1284a09842a0942503c6b50c192806397865893ff501c35549e58dee50243af49df8e620d024e5c0d1007623c48ce806e936f0bdc1b649a387ae10f24c8d2cd02c51e7ea58879e92d307ac2e14961841e51924aaca8906ea0de454c45038a5a12e428143c5878a3ad47d549538b3613b23a1c7430e7e3502497c677125d24fe3a98751089524ee3a885f70ca524de49b86690d062bfa49bcb030cda32ea498c92f196a1a0c57e492f8d0a1a04595492b997a0ffc673456d81d215b248ed1a1023d246e0228076922f085c1184915898215d2480c1e5278d21d62c291788f83180c01a47a186e20e9a3b3c63b088d1bd607485710741174e3c783550ed91386362860508de1aa21efc59f077b1e5478e431183ce0e9214cc2b7049d08e69038170846b1aec30642138e7a17cca26875a828f1aec87240598c56520200bc065028e084c11a801700b208e422a845108ae3e5c7d0904f053212dca7184b08533016400b8213028e08d4032806301da056c11c845500ca11442e98f968473019403180ed00ce37446e1844d08a6372c6ea8df9209e373c11c896121fa50146e984f705324ebc50c429980ca018c6e880bb004614e45008a1102b6157410281871b7d08e61ef899109ee0c4202cc06500c6005c11a82131b76016411c81551b8108e62588451047201940aa84911edd08e622b8065096e05549528f7280b336ec00b82350426051c07681ef077a00ec228845709620a64219805900ca01a40339081096e1e3495287011d2a3dec7d18657033a18ac49d405988ee019403380590f161e242cb94bd092212147bb8f991d1e3da47ca823900f6128437a8f7e853312c424b845108ae019425b8299254a3e621decdbb0962051c00b806500c60ef46c5819d007e07bc6dd821301da11dc4ee87c510c210cc84084b709c212442428dcb1b9e0f5c250846689c3018c03280671b8601a43c692a50e02375432b8629127510ce2d281c0877b005c1098dbb00c6019425b84b10532125c6e592a5089e375216dc5a109e108f60d580a2846f06ac0c340f582361f948cb80f4812f160425d84d8804b00fc48b4017812e051c11a8213046e009416d815509c2009c00b84270aa615542a4823d077a109423b80d10176018c02c82991b36363c04084a107b610cc0e38d93019a0a8c23087c109fe21ec6cf87a108c90ef603380630532364211ec017004e109423b842709a603440338063007e08f46d78dec847b022c00b8027084a11dc05d806300b208f46fd84b709420f6c3b383bd1be2509448a81d5295d0ef6034806700c60ef43818e010cae28fa3b3c2a3056237c43818e0289c324040aa84e108ee124420c8767007e03440338063123621d46f6491b807e022c068806300b208f46f88dfb284a0a8c25083db122a07540e681d31bfe375c6fa85db13ca156427a891b10d61104a1686291c06477c700491b80c6016401187c71412024c6f7818f2845245602c823d007e022c03d80d100c6008c3d587c106261f1c5048df5012637bc0c79423296d08f601f807b01a2071c062823d13b924060aa80d10176019c0318059053213846cd8d8f1b2211dc04084a107b6071c2198d93019a0a8c23087c109ea13fc43d8d9f08ca1e8e2ed87a18ab61702219c4e109221d9a16dc02505b6025a217c6e30cad08f63e487c70fce1f0408d80b3085e08f21e3c56f030d0b6e24184e0804b08dc04b823502aa051c068821300ce018c02c82db122a00943d081c70f4612c423b8489078e38347138d97054603340ce89ff0f8e1f021e3c4b1091211dc0e380d100c601641eb8043089e10cc2d489e5078e02cc05784a90f821f1c4ee8da123be368a1e3c4b10912018c48083c71b4124062588477038e019c0318059033a031411e89011c2e381c15391df1c3110ce02183d700ce018c02c891b09fe10cc6cf823d1c29246e0e380d100ce018c08d87e50f8e27746c88d931b3e0a8c25384608f47055448a87a101a217242ed85530f460f5c021891b142a27ca48dc1c700c611dc244891b015e129c48b8d9e9237019c03180591236381c11e8d929237071c068806700c6033448b8d91123a367a3d1c1c700ce018c7068e271ca60a8c06684ff094e))))) (q (q (q (ReplayFast.packedGroup 6 0x7040df81fb07413dbe90292031edd45f63a9917ca4131cc419e5207a73e156264ecc9d1886317c29a8c6e993b327429c8537187948166618d0b0a6a34ba901c5390a6e32ba8ffcbd11832431463051ed8b3205dc2bc51df825a4e728ebc37506c547262cf93aea387037406f8732944b168c51284eca383077c2e251b583ba0e8a8bcd1791fee096c71151a78b4a4ce28ccc937160232e43388cbea31f133c2ba518b85760bb28bcc25904ba3822898c81f100544be1c992e09e07167c9ad4eef9dde3c0a896c04f0149446e61c853318a94436243878ca2071d3c32a50e98e822f92873d3e7037525ce00b8972a1c705f42bc50b787c2112a85ac67b0cfa19d458050b39082056a631c4bb0972318a854c407215115862b08904a15b3fc414650ab8f2a167c3c648cfa386233a854c4011911429e1ff867f295133c625d84bd19e142962d184eca1430dec5c9509fa7be0eba84ec797226e0f4a84cc74f0e661f0630087c0a12f3cfc01a508982fa0db2841c41309e1420602b84251b2f00cc118480b9016183a2dec17d1b2e16f47c94fd38a623f4a3cec79d24d541e61d282c70586195a829c82910ad413e26486011e3141363cb92d8a08f21843e2480b9196202a822c89911e5410e2008c8aa053101c2008c82a04b02d445985b09dcb3b9467f50238222407e04d8432a037161c2bf8cf8a033169480950178802334275cc78f0e9a0d2475c501580a62082379c2d90cf21bca809c6cb08553fee1458ff19062233a475c8eb0ded3f5616a90c71faa0eba472c8e50ded3fae11d862e9fd304540e0498b86f643ba490c5a302fa248218ec05f063a262a7f2d32108953f66076852709b53f5e16294729fab1ec442d4fd38e7e4d7a143c2d10f0a43bc41883811f920a1a7e8c2d121793f3e26490ec9f970e047e4c26526c93f1616c8b509f870bdc7d8c35123b13eb616986f29f5713243994fa98d060b4c4f24fa382ca26da7cfc381136d3e768cb886a9f370d248bb4561a27e15827ccc051037d3e5e1fa80969f2b0d3c3b84f9386e24efc1b64f4183ba3d027c6c2d90de53e2616a86f295e30b545784f81842a1962578c2d315e13d2e47d88d50c5d33560b28f4a998b33546624f7f89b2221c4494f7987fa025a67ac0a5037d331e00e80330845331666385890afe3312663ccc70b0633d27bbc7191d7d3dce2fb93e89edf33fc29d8c989a370b4c1434d0f8b0e160468d4c9d993a316267bc2d1075d327629d8c38992302140108f64991b324464e8c8d1edd326e7af836a9923324464d8d0e99df15fc67b4c9199de33f42998c90993714b429c8c9a9ee3445c32b4e558afe3952687ccad0a56343a7b7ccf10a5e325a7b5c7410e7a2f8a72ad1fb0b5639524cbc735132d3da60ee81ba9ecb0db41b780871ebd3d8e042808706dd3d7e181830500693d7604293249eb723fc9b64bd38e7e1d045e94f5986d61a8c3994f5781e646640fb4f538b5639548604f51a22e19627a7c1650ac53d3646c882d10b60eba7a5c1ef03753bae3ba8eea9e93230442b83b49c3b12fc70e4f47809a02826e5c58b1b953d162d58bd69e8301dc0b04e1d8a8e387279fc7510c061cca79ac72d0e523cd279ec5490a353cee79d857f0b12335a79dccdf0b063472533c57f14cd2a7654d857f15393cd6124865c9e671cd49b54f318e5e0daa797c3f509e13c9e87187589e4b165426084eb27520f8c02a84249e47023c9b04f1f8d9217dc34486209e331d3c3994f1585fa0e641b54f139e26337c2c88aca9e2716242c58abc9e1f16542608f0b80ae3c1e02984f09e0b0b448774f0399f2160c6684efd85fa1d343994efb85fa0dca77cc6bd11813bd678788cc9de714d420084d89ddf16042c68cd69ddb232442c4eeb89763afa774c407274933562c0858d0b0e3352772c5810b0e347276bc74b0e653a5e0c38e9706dd3b5674184ff1d1123b62c688ec8c5b10dc33785330c5a1d72468c8d111e518b647d88d50c593b462f9873d23ad3b3e3a883409d8b153c92e4ebf8e724ec275ec7530252147a75cc68d0ed93ade23f89bd0c253aa639e8ea8957f08242f74a3f8b3228fa1f8c3ef07e12aee047847e87230bf41c8836c95732aec75b8ab90b122afa75bc58b0b22331a55dc58d0b0e163c55d4eb5809e028a759c1f323a53ab633194488767200442f81f306fa0dc41b5816507024d841d9808b05960a72715c1f31c553aae26781830ae93aa6331875a9d4b1aec1094ea186ca1cca74bc18725c93a5617e839b06d53a461b581e3030d3a3e88d860e9bff01ec03e8ea91d4237fc03e807b14a650fc3158e969cdf1d2432e4e6d8d0e19bc5934e6782ce2ac2732c089219213ac27683e3020200d2730c5cf225e1d6272fc5a108364de272ec3831bd527b600b89ec93d7005c4f549c5802e271272cc2bf03c60e8a72ac8a7270d383635a8e0c9c9b05940de4e2d899200d2715d2030eb938a60fd80c09c4f1c5c3ac4e1d8e96146a70dc8951199386687493588f5b00fc3d64e158e5a1c9c28d4e1383c203840c34e118cea1bca706c6751c0f230447a875e9bff1a2c2fb8dfe9c07093432b4e0187360cfa6ffc7490ca53236298853b191937f601a83051bf7132c3994df9a74a23d26fbc99102c137d6200912c9be3445c32e4def90ae455a6f6c1f31bd747a48664de780ba) (q (ReplayFast.packedGroup 6 0x2a04534823b1591087610e82bd049954e615b82ecaa6f0fa4225552da6ae10eca75c00d00262a8218dc6c329d5005618d952d00ba0052a9ac4711f7d54ce1628252906f032c41b8070a75716ac9d547b38f6625f2a54c791295154c692c803501f60c32a13c34927954cd61a382f5284e4cd2a97c6750d6a513e39b944f0e2e1c54747552d862e0c6c0e9811aaa57166421548b1822a4ea22d8c5b102da1fc4458546d8c424974241946caa5317fc32a5527870208cc19e552588e615ca1a2c34522ed548e1bc88c0a6c30bcc2c5837926c20e0c3fc91cb06c1548602b9300a66b0d1c99a521380d645e4909551f8aba3ebaa8ec1d9010a0302a8dc6cb0da60bba8d2c1dd23491dce89287732a331e3c25b55178c8643e2a8ac03b01a60644064816d28ea01baa89c1d509f24bc2a88c4a72905543e1f493f90bfe112aa86c087057a0302a85c4a107b610e2a84c0d3038a05b2985c45b08f24c2aa83c5cb039636caa82c0e1078d540e2448eb48fbf00ec3ef54ff839a046aa7cc3c10f194a3e0ea928ea9e70f5c22684d7081553c62ed84b0a9db1224051801f08e953ae2fc86aa922b165448a54e5819601c2a71c5ff26dd53868c98244a9bb21bc88f811aa9b71cc41b654d9a0c218ac82c54d788c61aa2a6ac5890b99035e06b80d109b5534e1798316a9a312e428054cfa3a201baa65c53b23ba45eaa04d4090eb5531e27f9008a98b163c79954c39c1218ac71a5453a8a61d62a60c2f307060c5aa5ec2fd26d152ee366879705ca1c4a9b7c6c726dd52a63a594a8a77f16649df54238d82508a8d3c09f234d438e2cc90e2937f1b144df53c98b264f228c7c599231d435e3a690d6a96f017ca6549d1810227423d5c05d0f552fb63cc8beca5bf0a3c96f528585524a1272bc05d1cad42fe31590bf00b152d60e392f0a96320443df806d000a0902a15c07d28553be639b8ef883371cdc0cd54af85be03028aac16522a952b62c187a8a957180488b54a98a961daaa53c8c70c29529616c90eea93b0154211549b825e0bec18654918aa6254a8f4d1e90eb5173e0f9858b0b9d52363558a570cb939ae0418089093d396e04280890af139463928e511cb639aa857c12b068139a685c90af08ae39a2a45d04124bd4b9e394872b01d532460428087016e02e49738c90a88f3d7c01a80f902f2132ca2354878bf6105c31054819a32330c2958d0a9b83031c6e04eeb8b023baaa3ac7f10f7551c63268732a8df081c9a0546d8d9217e44dd92f2a8d707ac1d152c59ebe4b120d8c22d0361519626084c507414b162d190c9258a00d2a2dc1d907414c7e98f8c7ca89300d40bc8f64a88f048c0754fab8ea63eaa950c22f254150c64db81dd1f25509e10a917ca2370bd49f54c3ba23614b429c8c3aa79316dc9e4540582122682902c4371a3106c64f681b128093d4e2bf8f528f9b1dd43bb8c2483631f3408a8f5d284e50940d881c1083e08a495081552409509ea1284f1098a43b2a12c417098613c2a11c6e30d5537ee3a78dfaa82f02140438370a80f501c67e8589199d501e2c3858d19b93f867f08cff0b1a337aa02c5f90d92501ca02862125e6120c4dd540793da1f34364878d0bf206c407f822f280a188411493010e023652980c089260150163e692a4a803170c6d393ef83d60db207fc17901fe06fa9f4c58716292636927898c8bab161c2ea53e18b0e162462353df81720b9a9dfc0ff02f606fa9d8c657220649c29cfc6870cde2cca8c7c17b231d4e7626394469ee3440c7b8538f856a0aec35553878bf21b24371941b0d554e0e4dd8d94a6f70ad413e537985ee4762764c6c90d123b223e6c5a50f994db605f82e6a6d70dd45a7535f85ee0c329aac1e307414c061f18034a5e3034408d41b1836208b402787970d9251b2972c23b1609498e1f784748363020c93181b12037168c08a84f109863f3e26289eb93da43b20d8c6c924c642ac9808f6f036125ce7e792f0836308b44b981b1254927161bd901a92e74b9417b89b712e607746c88f9292e71b24117897313d627127e7d25f1f9d25ce36492e5136e0e0432f822f0ebe23fc42f8973138b271437d946e938b08a41178083014a1694270925b037525ce4b9894b138a33de1bd8cf6a69b38e481c8257200d4d2625680a4a66f134406f830ca66b04a48be939b26530b0c12752e5a5ca08b402792f308e20292992c4ff28554c7e61a838317cd381e39a8e06a5cb4b9411692f3261f122423a52f38bf21b246ca86af042e4972978c2f5288d4bbe2398d94a5cb08b436492630bf6188497292e98b4a4a92972c01f0149396e2278e5aa5c3132c07552db82ee15d2962d205020205e4075813d03754aee3718d9483db04940f652b786ee0dec5f952a1a1da496495052a38ea2410439952a181fe0c3294fc03b00dd4a7635f828ca52732f43388b04a4eb0f8492c526d95c62bac1c18af8a0370b441424ee5a0363b92935cb15012e2c7a931c22d2441497e3a98dfaa4bb1abc372827ca4b703fc01a525985f20bec01a504185fe4102910c051244149260f48160a0830c0401a5011a082392c12b90109297005c4a5523f858a093a7aac05f1ea948ee2c485d49fc3161c2c48cd09f173e2c804903b1c7641746bf8fe09bd70e0c1ba8deaa45738f4909d03d04ae402a902c5a3219200d408084eca407) (ReplayFast.packedGroup 6 0x3ac441e4a218112021c95a49c38d9e270a4fcd0cd227a4312010c087284600824fbc79527a10f161e28d309387168420c8e6a873b021ca0b872f28460e724adc95b13f215fc4fb495b8b06162451040219386008241ec021107a256c3418a42907b20f40104a458106021c4124a418a92043ca77402180422982500c5871cd60fd48ae4021804200b42238021005a197c3a491170a9e280250fc2ab0f5528061aa877092db164c3c649678d8e258a4afc6d321d524ee044808728fd24b6395872f0ca5242e35c940c90ff023c240408d8106021c4854021811a197c43f892d004224ec3a680b90106021ca13834905da4a1c3b6493b92da00843a6892d0172022400c80870056197c173942706921db44b382310f0e093c96a893a80430d5401080b7017244e4496865f12be51043b649678cbe484a4afc65f01721e3c176921312d924b632f834d13360d444c388d690ff21fc4b3432d817202dc19649038b160de43bb81f31e9121fe0438eb1148a199c33c8a4f28462962046ceb101191e863a694268cc3021c04292e288d71cac50043738b8a164c2bc408d811a006403b432d93360e8a046c32d011a0dcc5208a4f08d6292c33c895e88d71d3432f942686e70cb432f8a490cce19844b3874d284e2972196c08d125a0cb405c802b04aa02dc04380851c0a37641ce872f0f42382c1b99242873b02e404480871db10cb63148a54811b02e405b8087010a0234196872b0ea21e82196c65f28fa197c23592b9011a02e4015832d1c1e0e72235c08d017202dc04380850cbe11ac39787a1284e2982235c08d017200ac32f8659065a197c32c808d1c1e4f2c530439d81720224043865f25aa1e1c3b6839c82df064c0fb408d925a0184044808300f2021c0428a612b8e57346e495cb1ece240c6df8d8b1b8a374c6e7855d094e0f6c23582ab0aba0d74440887f1106209c3f487db1b5605bc046800f04d1240e32f95c71c0657346e486230106021c04289031b3e37a4710835d143e21ac3f893fd032e0c2c6dc4a1f8112398c1ed84a1005a006432f8441087613ec2278e691ca6155421349038e92188c044802d0032021c04284a709fe240c6f28e1f06ba363422083d71c9e109c70e8a1e9b1b02140448de5010621ac3f8911d27f9240e3118083010a240c43587f11bb637746c6835d01aa36aa6edc90310de22cc27f84a703a6021c042921b1bb537763118903238a129c0e98061017201e404282ab29ba1f540638ddd22ca195c3818f109b93188c04480851c8a3784ae58dc929ba3922ae6c087010a0dbc14155cb8e92197cae587910bb61daaae5c089016e021492885c32b93165c25854dd839a035427f94dd1205380e3a480b90112021c015865f0eda1e1c3c792d51c05571e3a480b901060064043802b0cbe0d341a4876d0f0e1e3c176829d04614a1e3c3829c873b0e74522499b810e0214943439d873a2962496c92d13362982707c0b9016e021c04283230f41266e32f874906aa1db43c38962925b2954ae3892d0cce19944a6492d925a02e4015895b049e383c11d83491335571e522866712cd24b604380890172197ca20892d0ed957163678620ab871b3421555c1806213347df953f0ae5319e563858b1a392a7654e858b0b0a319aadfd35f00a65662adec37f0b162302708c6b51c213fc635e828d1fe2184aaddc2c70d5556e65078f16ab6f08242ac55b581a2075408d51138ade444aa0ac6b5282926f635d8481137a1852ad9c869113d56c691c950aab5f081c2f755ad8f8e2772ad5c1cb004956a63dc806cab4f12547b655a58f8e024aad1c1d325e156863a091e89bab34046ea8d26ab3b14e4ace559f99523754649559d8a7633eaa79c04329e5566e2ff86aaab3309dc13d82309fd71d147f54a13aa66284c38953cd86924f327acc3691b1e3d62acbc0db078d56561c195938eee0dd48775591a4e239baac7c50724e124067df89010ae556369d28dd0ab171ccc32e917f2b154a5e00e9296ab170b0c196c32d049956261bd83aeab0f08b417755858b421064275548ba91600d2472c8e50c29560e2388a1aa7df07949f75581898e498aa69c23b29a555fe02d80cb054202d2abec4c12a6945be25f875322dd44ce39f85ab226555ee2a984f29eaf03440e38f56aaf30114052557780aa13aaabac74112dd55ce363827706de0dac39780e7078e1abaa11c5ff284555c62d184f0aadf1b8c9a1556d810e28e2ab5d0590c523ffaab4c2af04854826394920894a312a452855678e8a08eca605565a18a0e0c3db55638b4213caab0c3ff0469502639c858f11813c6e0f485c69e234ae43754d3da22e007c03b4d319d0e3c440c98f1a8cd319a469e8b2b166a19845984b27a8121bda334cd312ac22ca43348b26aac3198c33a8b2e9a6319c433e86831a6134f669e8d370cda34ca69ec6670cf234f2aafc67f1a6d44e689c80c0aabb097403a555b84ae52c2aacc02d0849555e01c8090aaab035408d555381aa05b2aa8c22304f9553e0f18367265503de3f080f6aa9b156c0c3554b8c6e1ccaaa4c4fb0a79551e01c806eaa8b1ae435a8b66976f1d0439f8bb6aa870394097553d803654f2aa0c2f306c154fe0f281849d3301fc03e8e98aa7b00c421251019cfe39c47398e77220239e216ec2a105b954ee801831320b12b2636391c89503))) (q (ReplayFast.packedGroup 6 0x1f4474284ab094e3a34741890d87d21d9a419c3a9241519161c68e7103b639d406481e11ce601f40f48e89000a3a2caef8e770386095c1d5864503f2172425b95df1cee0abc02f81c30dda1bf44868e8d1bd220ca322c38d1ce2076c73a80c903c239cc03e81e91d12577c73b82af00be070c402880323621f44af58e051d190e36aef8e770626001474581c3017e0e348fe9227023e39cc73a81e51afe3a2473d84f9241a1c3c743829713e612da1c6d5df1cee0c4c15780051d16070c05f87eb10a2464c32282571cf60e349054645abbe39dc18980051d16070c05f894f231a032c1c4ce791cf6003e147920c800b577c73b825b001e032473a81db03b207747388e731cfe0c4c9138a050fd6447c00291930f7e579c311956880e31c0c25b400f801e577c73b825b038601c4741862908ae54b41578e7f0712467403a407180e23a1404095df1cee096caf78e89001e070c05d80b72bb23a34a7f8e872bca483c0368e81006e00147c783e121f21d3c28286230c8a1ccc55094851ebe0aa473d941b1cf1579604095df1cee017c0e187b90f7e1ef43f187ef285220246da82a9054639fc73d81dd03ce078caf287031cea39c473984b727ea15742e4817103f255961ba9564a9ff577c73b825b2bde3a2422f80750f721ef43f18db51cfe079c0f18e711ce613e49fa94fe80e30fa4aef8e7704b6197c9dc84450c4657c4740803d08ba01c43dc91ab209239e42ff86a50ca957c693893b9090612c425989d50d8217fc2b2400fabbe39dc12d80af2bd63a34af78e89094e128c7418e85001e11749dc8e8109061b8c259400fabd63a3405795ef1d12129c741800f0f7201d2af7d5df1cee070c0f481eb1ce2253c73f55eb815e02ccaef8e77038612ac74481e903d6457473f400fa3561f8c05995df1cee57ac31190490482090c73c800f2bde39c41898e7f03ba07ac73a8e8911e2128c27a92711d0957be0f48e89094657b63528e84abd71f8c40f80af2bbe39dc0e195eb1cfe381474481e9129e39c2af5c1dd03ce078c0f58e751ce24fd474488f1094613d4a9b8e849c0b02bc05995df1cee070c2518e8522ba078473986a51cf2083c70255e9819a032c73a81511b110e260e181e703c607ac73893f507123a22af3c07308ba115c74090f91d05489e0ed81d9244d57960f381e3244f489c73855e3864639fa459c7ed10e610fa2d9c4f72a2216cc459886eabc312a425584a51d063a24ac78e84801b003473c84410c4650faaefc0bf27662862aeec6232875576e187824cabb3016c15886272baf2a84ad4c7d1000a56a236cc069004203049fd82c3057239e473b86d91cf557560f3812eaba70a849148e7aaba3019c1988733237e039486484d0ab9f0f6423355cd88ba572e22383e11d014a9e1638767005a0302370c623057a39e415b8e7b058a3a3402e829f286e091645a86e080170eac0fc400983a6017418980090faa4734407800f04890026004800b254d572603f820f2b8f486ca425529853e0adc15c8e771cfe083c18994dd848a4684a34547f9d1a12a42558e831d12110c2ff942313fe16dc25b547d87561f4440187d910a20c3c193934724e639c41ac8e730f56388406793caa84f071c0e48e71066639faa0bc3b71b31490e27a84ff24850dce0f586a506e6171a009c0110026046c8d08240a81b21bc438911f2326046c0078240a7fb018c06053ed88aa176c74353cb831e061296ec07f05561f52190d2dd06424b8e09d8e7ca5bb050c73e52d585460aa473d922d1cf10c86094812500ca0c3c7438f491b12058c193832b064239dc96a8e8325b74c8488b52d5815e02cc22a84a109523a14746808901820b0415d8e791cf6083c12b823f2337466c03a52b9a37e4fb2943c06700da00dc10a803d006a46fc7405243825e39c2915c07304b6286473b4323864639f2913d1ad1ce5426e03f909aa43b070c0e581c71d1239c42ed850b0b8900061218a7523560004ad4415182a239f290dc257242746ec6c451838c5612a48e2880f0876004c02c517989063a0236cc62704b2412440a88530dde189c15186d8a2cb17842e2515da44e39c289cce7d223b04fc0a18d8908aa3a1a88ac0c91ecf04ec73a4f49827e39f276cc62b07ae12a42204e6b852a4882319c6390c6539a62769151278d279e36589e69cc71af435d8b7a9ca731dc618838317c5393e5f08c75070630b2724c50d0a0a1cca722cb6116820e0c5a74e21819207d270fc5190e653876093815e825b04b43a9851e9c1f166496d4e0586ba09b2701c1c709f6047a50fc07f143d37a625587d09bcb015c2144de181864b726eec2ad0db91e961be858b0f49376e37195289bb346cc72b8dd3802210e26e2c37103c60daa536d17924551dae360878f0f1a43f45368dc50ed5373e1d58bae9b931ccc1b286ae9b8b57245254dbf8b86264c0604db981ce06126cfcbd118320e0c6304d8d983e2f5c1c18c649b171afc1454d31897a1402543c6c1271e1b943894a6d8e961ca488a85c509620794a9a4a5d988a0df41ba8a8694b31ddc601419f833e26c252ac74d2305293e1bd837d14d905ae06a87c90f8a1f2c3f387ef101246b490e816a9497155c2a785be8acb26ec210448b89161594a3c487583e621d2524c4bf1e3120f64168288804320f47588020948700ac7588230907b) (q (ReplayFast.packedGroup 6 0x174017864f0c86479c10e824d1d1a3a2c73d8e7905861bbcaf4825d1cfe074c0729437070620e416e423f847e209c73f423f8a26047418780591ce200c41898e770c9e087411f48278a2600c40118029000a03049fd82c7047d1fde9148e768faf046c3d3c4f5222d09a602c8e71004600a400282688a2700c42234269a59e39fc91483131ced047600d811d00ee362208ec2691cf600c488b84cb09ea111c02c8e71019e04742838e8903aa048488f95e90c46016473886472ab639dc328864f01ce3a3473984ab285504761348e7b2bd200c42238623222e191c743811d223e1efcaad8e770c863a2c22f955c823b016473880cf09ea0472134c0591ce2033c0188269056e0ae415a8e771cfe39e488b844709ea188ca31838fa3422582134c029000a23e2072c07f00b239c432380cf005e00140e980e51cf609a473b82b7071a1eac9928e8d0c9e093a1c6c2b7005e576a072c0e51ce603a40738031005e09a473b8651089613d435080591ce2074c32380cf24ae518a134c0591ce2074c32380cf00620c4c134884f071d09a63f3880f02424a044b040e580b239c40e9838104ca0174067803102ca09a40b8855b01ca39dc10791010fae09641c687671d15039603f864700b239c40e9805d04ca059428980b5223e50dc45a8031005e039474687a70c46190c74586ef0db51e9e02c8e7103a6191c0678031005e112c27a91cd0d430c3c12840e5858a193c072451380b200c4017838d1b3a193c18092e108950e3674684ab094a3a24742950f27f21cbc289426980b239c40e9826500fe017432380310fd202d402f8e7725aa111c1628031047f51fc88b40e584aa112c18784f528d1017e3fb8851104e1fcc407820f062609a411f82d124e5016632380cf0062038407180e51ce601f496a8f1b00b23a3415d82c705820b1473d8e7f1cf239dcaf4835d00be1e9c1c68e8328e23a243508e851b56128c8d4438da5aa016474682bb1cf60b1473b838d01c239cc1638e7f058239e41ae95e91e36191c73e813f1b12447409d80751cea1ee41d5884d07150e3612b838c8f4f4b5402c8e8d058a39dc1608e79057639ec1638e7f01c239cc07280e30c4618cc745825929b9016678d92d501c239cc03e80e501c6191c02c8e7b056a0adc73c8e770f4e20346d7862320923d246c4825b1d16381431a8e829c0b39dc02f84a90fa603247028e749b5f1e9c96a80591cf60adc73b805f01c239cc78d807d0c8e36bc3e98f491cfa44546c447a781c239cc96a80591cf60ae473f82b51cf20d7415b8e77041e191c9fe405981ca038c018802f00b239dc3d38e830ca2112c09582508f4f016473b95e91e923624254802f01c603947df8e7d01c239cc78d807d0c8e00bc19382510c4644743d34fbf84ba3a2c73e832704a21904aa54059a43657a47df8e890956484c78d805f01c239cc03e86470fb2464c89c8e832b5201628c1c45f1d0d44e60188123222d3efe0188fbf09524cb47414fbfabd23c6c02f80e11ce601f432387d500624cb4741913923053c6e96a80e11ce6039407186470062008c01480ab03a207140e78e891cea39fc96b81511b520b0c7468d891cf639dc12b94e51d06294422a845127da3a1c74084b10a16120c7df8f1aa9cb001436c85171d1618d4225531384b639f49898e8aa9bb191c107835d2092521640693fda36209b270fc00504b64ff46c446a188961a8470f54718a2e112a96ac0230052497e00280c09b5f038c07084ab095212947448e831d0a144ca9b46518c9219443994647853e00bc96a824d29ca3a34a6e8e8325aa033c0148005061e0c04a7f86230c8e51c492f80e5099e39c42e38e891b5e3a1435294851cf153fe96a829f005e093aa72d2d5053e00bc12682b329ca39faa6ed2d529ba578c18092d500620acc1558e8d1cf2193c351925f0895539619192d4a9bb4b5414f802f049951c63239470a5ab008c73b800525a95216ae982a91ced3cd617f8f351e7d507e15884ff0c565372992c4a9094a3a0c742808911f148060e380cf00064fd49e592009ecf39fc0e98e7103923d9a915c4a90c5610ea007c2b5001d489e12b94e4a3fb0014384491987ae12a42268623087621cc3e1803d233a39d448c8e771c0a486c73d4919807a0f5c254844d0c4610ec43987c310de447c48c8e7b019601ba48cc44d007a467473a82b70786482c9718e8b1ce2483c91584fb015624628cec0c900dd381621686d50cae1c3c73e941f1bd30a5c87f84b6954320548d588730f7210ec0038072940b0ab4135491da87e39da419c313123a55a2322d19312c10e367a48d888713129c4198e82800b484caef8e7700be070c0028e8b071a39fc0ee81e703c607ac73a8e711ce64fd474480c900fa191474188330712447c4788e7d09ea4c4c7c78e7b1d020a8c12b890d807a46221c4c0051d160e3473f81eb1d12078c0ee8e750192191474188331ce601f4aef8e7700be070c1c480b4906712ac2518e8d121a3a121c4d5df1cee02fc15482a3071119161c68e7f03c639cc03e81dd1cea03240f58e8903ce39c40028e8b2bbe39dc0e180bf094e13fc7aa93251cf60aa40078e78871b001474595df1cee070c05f82af071a39c40f081e903b639cc7448e7500fa03243228e7b0e1e20cc502880303f2172425b4a05abbe39dc02f81c32852) (ReplayFast.packedGroup 6 0x39ec1c791bb1b12054473a95e90dfa0ee403a87bf101257a400284b7129a252c2e480c1058e39fc0e4800a871f00141c7838da43639da0a8c00502a236241c682570a2739dc1c7c2c50c7a51721c6c6451d0e57a41c685131cf21ee41c78e7705bb0b1416e46458dfa4952289c1511b1201d41dcc45b08aa3a041348e82871f00148d5918d027639c41898e7f058e0ee4942438d82a236240028087058255b49228069002e39c474181551d0e13ec03a92392a1657b216ec63d286909a61f08766849b3a2c37e82bb0966090473e920b262a1b4c17442418966167425b401380420014035812111f23a0c0648e751ce2004c27d8e870473055473e40139ce20084002806b024223e47418457015e02ac05680c100ce39dc70f86290026503421d41219b1257a473d80af05760adc15a8e8d1cee39e4313825b209204847418457154104866c480c91cea4b8c73895e91cf60adc73b82b91cfe0c4c12d82bb1d1a189c15a8e79209246ac3dc8811223e02ac419811909ea000c039845d1f1e3a02072c3a11ce502ce00280672a1a39e43dc88790042030491482c51cf63a3437784a51bb9017e0e5942880b3172c0054023805239d46c480af016202cc02c8067004639dc73d87031cfa017c73f9313282e0c3c409405f80d23a0c2508e85015e02c40338e771cfa02f44a78e1f05d23a2c14b870d21fa121425a405980520014074805e805300b404480211d0a3a2c25087671d05008e01180af01620034002806700d239dc74188e91afe095c2508017061e39fc74280751b321efc1d48029074e20249fa8e7306b207e42e4805880bf39d46c48e7b0046497a02cc0b10b8a25a427a855b047223c2014cda728de0f1a011c2c5058e39dc6bf8e7e801b0014014802300b239c40728e8300be39cc00684a9094e12847468e891d0a15bc87b8e7501820b1415d82c71cee39ec73f91bb1afe3622006d2d504820b7473b80e51d0601647388647049a00341c68e8d0c56002473f82b9057e39ec73c921b20922054439942d1db23a148798e80801b090416e8e77001a3a240728e8300b239c406780ab2bd239ec13482bb056a04847468e790fd618ac322438d84820b7473b80591ce2191c06782c7058239fc73c81d3062648f2126c24105ba39dc0068e8900be39cc02c8e710c8e033c2b78e85010209341c68e8d058e39fc0e99224871b017c739800d1d1215bc742855b04820b7473b80e51d0618aca19424d8482003474480591ce2033c05595e91cf609a409087e510f60932120c2dd1cee003474480e51d060164738800509ea13ec74382412bd24b5473d85db04d20aec15a85c11d1a39e4315896129ee0932120c0e51d06016473884fb1d0e13d40068e890482071c5268e7484830b7473b80e51d06090473f92d505720afc1638e7b1cf23a3403f820f0c56571a120c0591ce213d416e8e7706260034744805f1ce6001412080811d0a15bc2e3424180b2090473842dda5aa003474482bd1cf201fc32382b71cf657a402c8e7100ba0b0c73f81d30fb6220c12680cf000a48d48d9424d80be39cc0728e830ab615bc4848e84801b0b7473b800d05864b52006ce7f01ca3a0c06780591ce2093494787ed10e61f9c16e8e7703aa13fc02e8647071a473496e800c871b57a473d82b725a9093616e8e77071a39ecaf4830f00b239c40ea802f04a21b8412642dd8a2639ec0728e8305ba3a3431592d501ca3a0c02c8e71019e0ad415c8e791cfe0c4c1c7928e85bb144c16e8e7a8a27016473881d501ca3a0c27f8647019e57a43508e8d0a2646ca350d5e900b239c40ea80e51d0613fc323864f8c56486c08e451380fe0204af68e78823b4d5ca75844080bf017c08e8e8d05bb008c0148299800a03a615d80c080bf39ec96a95e9023a3a340748e7700b205949738e71039a03947418647019e001416382c11cfe39e4189835d00be144c0b884a70ab63a242e385c30996475208ec0e91cee016473881cd01ca3a0c323862b09524b5414c8e7b2bd246ec08e8d8906260b7473f4299a5aa039474180e91cee18ac02c8e71039a033c00282b5057239e473f820f2a520d74189941f09ea13ec4838e891d0e20343f887a302e10476072864f1d0503a601780e9023a57a414c8e7a823b03a408e802f0d42144a11fc5db0b8104760728e83004600a400284a9023a3a32074c02f01d20b0c191824c81d301640b292e7005e03a4745823f2bd239ec8f382b72376482c180833f1b120f0c0648e74847f39fc0748e8b0c6e18f411f80e51d063a34327c4a90a270164738807d039a090606786470f5508fe0728e831d1a12a402c8e71039a01f402e8647019e00c4187838d1cf657a410e87d31cf21fc41ae81710ab627fa074c16501ca01640118029000a197c074811d858a0302074d2e7125a194c39680ea81cb46ec6c485130c46047418780591ce2191c01880230052039473b83131cfe39f411f80ab03aa071c0e68e891cea39cc1dc80e701d24f8c6d48e791cf6083c12b824123561ee403a91171226141c8c18e8a847f0164738811d01ca39dc73e83131cfe46ec6c4823f0a26188c1878647000a0b7432787091cf5193e02c8e712376362428986230c8e033c01895e904ae52c488f87d685bb0ae415f8e7b1cf257a412b909a81cb46ec6c4823f0a26047418780591ce2)))) (q (q (ReplayFast.packedGroup 6 0xa8c03295e90f3e115474381c7047239d2003c0751cee01948dd8d890026095c151824323561ee440a8873000257a43cf84551d0e01b4003921d088239d427a813d1ce207545268e88800301d473b806500260a8c8dd8d8904ae57a400680050006008c27a812f061e0002032c62b0179008e0018065023a12842538e8500463a2208ec01300ea39dc15191bb1b12095caf4811d0c9e02f6314800b1d19008e8dd8d89000a46e4011845127da45e42584023802601d473b82a32376362412b95e914a23a3400582c10c5239e48248815235621cc3dc843d000e489a001c42d002601d473b82a32376362412b95e9000a39c473e80bd0c460544746800b0cbe008422b8389094e3a2401185e1043e000c73f92d70b8a0554a808d808007095c1899569102246ac88f87b928c6000c913421f89f605547434151a376362400980751cee39c415182572bd2001452884a90c9e115427a84ff1d0e135474440bd802601d473b82a32376362412b95e900b602f4746862b0952294caeb40bd802601d473b82a32376362412b95e9001618a422b89111d0a1a9473c919b209102ce2b3818680eb004c03a82c51d1a02f474586ef2376362412e82bd00ce003410a80b32a423a0422e8b0128464ee457f86251d0502ce10a80132376362403a82bd058a02e4033800d1d0a02cc9a28e8100ae00d41f386b0817b02f474186432466111c1f68a091f56087c73e40bd817a28248dd8d89017a01d41628e8d057a39e41618e7f00260aac73a8e7d02aa054205ec075058a3a3425482bd1cf201fc1618e7f053e02e403380132bd246ec6c486230c8218dc12382411d0a0914740803d07ae114405e9350848b508c235424188c61ac205ec623095257a48dd8d8900b6003473e80bd1d02114448c843b1d0e47140a187d503a639c205ec307257101d6033800501820084005893b2869004e73d80131d1601d438784b704825074a8d82ef275e08b434c407580263a2c387824d00163a340028069245a39e41568241283a11dc03a80bd090e124c7428e81094a0f6423382451101093603a80131d163a0c005870f1d1a09342598241056a11dc25491bb1b1202f424384931d0a3a042288467245e10ea15ac3db07ae3a142358e80855f12cc12084b70da64d6a126c0131d161c3c12695391ced09360098e8b0e1e3a0c8dd8d89055e3a142358e8108a23a0c0098e8b0e1e0abc742846b1d020f5c0058e8d095201d48dd8d8900b610ec1db91c526260ca41768e7f1cea0ad4064824c88d7120c259432980263a2c3878de905dd0abe741801300163a342548e8b0e1e01d48dd8d8907b60abc0648e75065210ec43591b105da0bbc15a827f1cf2083c50243b7895242fc107800f1cf10ca68dd8d8908aa12dc2f58e86855f0204009800b1d1a0ac474184a91d161c3c03a91bb1b12003400282af0f3e115425b8e8727da17ac7448e75039629d408e830f24850abe040801300163a341588e8309523a2c38791bb1b12016c98982ed05de39f415a827f1ece39e43ec820f24310a6615a94948243187421040bda62a39f203ad5dd1cee188c0098e8b00ea02f4746862b1d064ee4387941d21f20bbc1209338817b1bfc8c5407580263a2c38795dd1cee188c0098e8b00ea4bec746862b1d0643e434993b9283a0904367849e80eb577473b801305be188c002800b1d1a18ac74188f9005a111a009c0130c460ca40098021000a189c3148e8d1d060aec47c4013a376362403a80671cee096c4ae807500d2019c032865f08d6004c05e875106820edc03480670cbe4bd432b40bd9cfa01d400980bd23f9004e8dd8d8900ce39dc12d8065002639fc157838c80eb00848dd8d89000a01d412d87f680eb0a6474680210cbe46ec6c480050a26191473b8657245a030473c8121057201fc8248e7f101e46ac3dc80752376362422e845f1d023a1c51a95e11b6a3a22322c021000a48a2289c5130651093e8bf824e8a270a6474680212376362400282b1245a030473c8121209246ac3dc85131d0612a41c44513a3763624ae691bb00ea36221c4c4570f3d0a660108298865350ec73b4327854e1f52191c1cb1ce90aae73e83231cf60adc155807f284e03241878067000a0c9c73883291bce287c9fa8085248e23e476a4329856e0014992922900523a32191c2ab04ca01fca1380c9061e019c02d800d000a0b2c191825d1cfa3a2ca3e82150652191403783891d02015c289464580ce003401b803d1d02144e98095171d0a1284741432987561ee4194884d06b24d1a1c4c45108b60e247418e871d12190c9f24329801a00143dc87bf109a20249398e21279639ca191d427061e39ecaf4800d000a0c8c73f83ab0c8a144c73e832706520c7c7389287240250f2322ce7f1cf202147398efb06ba2522289d427061e57a4006835905fa4d1c42788510f7a46f494383391ce10ee612b95e924610e3673881d322b905462548e87054e57a422a81511cf201fc1c68e77243629421c6ce8708aa46dc5048e7f064e39c427d81d31bb1054615395e902a250fc1c6438fa772111c6ca83ed0d261c14354424d9cf2072496e415188aa294448e400b9d160014289824d1cf60a8c745838f1cfa054473a95e90dfa002c7438769096e1a5c2ed86230c763a2474183890396047427f81431ce1002e7458e7d049a) (q (ReplayFast.packedGroup 6 0x45ca73ec67f0e8e10dc2f9823b0c61286648291cb2a811d163a294d292fb47744be42c5858a28626eccdd9294139ee50a8eed23e139e635b86f09cef1ce49c04e758aa213b2739c59b0aa2435caa192cd09d939c63cc93db271938b62a991509c43502c3ad4e1f8b1a3ba2702c59f2b5d380629c8f789bd31d248a14de78be63faa4c7c2f3131d37761be94a49bb3386c3064db58ce608ec8104daf89823c3c94a42ab8f2e0aaa68dc6b91a3536ae12a90c306d53676691816715a136261a395311b03042c8bb4d0fa7c61ac2146c37f011e164486f828c99df16640be8cf4955b1cdc39c8c9295431c4c53686e3287d29d635f95bc94a31abc35482c10dd528d62fb8f18849f0cfc1a082c3049d28b63c7893a944f0ae41744a1f9fea0d747ff425585860952502c21d26ca0dc416181e3074927fe0b3954093cf476c26d49d1aaf20562290c4bf272e13ac02a842507c204d4290497385ea25ca4b7d163062d25a636290ea92bb0e04aa0494f820e058a477c77705e623ba4a6c2d915b9252e072872d2a6925261a7893b8a9e514201bc0370ca92476298897c923314a411c4911998632bc2988c9e921b499c95a44dd89ba101c82149098cee19d4661490785ea1cca480c797277523e638492889143071c0fb489f898211c448084f0910317e407289bf009e28b243cc79327a918f631e953290a70dfc1be8b5880d301a493a4851830a062c0f28572909f1ddca9140af8a7a227c4508869100e10e405880af03ed20e625385cb09ee10e4ad9853c906721ac3dd8439015e01ba413c3831889205622d950723a246723efc0d30fbd204e2519402902306f402681ba901f014c02781be901b1ea438d860c8fef037c71647eb85ea446c84b47d781b6061a3d5c0db03b2061a3d1c04d01451e7e582867d196d1c3626784cd21d91c263ca93ba8ddf496439946e18d8a533236dc21f0cf63c9a36cc03304fa0b0427046a18c0e0392327c041018a064c9ff816c8c8f1b344f34645805e006c1184641a15a183a2e0c77706f2265a289c6cb0f2a436a26ac68312de0b648fa4469824a0bf470044678dc6538a21ec6e5018110ee203823487cf106c16d43bb8e3643921dcc2f5068e4e521dbcd1d14561cf4690874117b21cfc6868a270e760e36094854d071209241c684c9088614821c6c347071a014c024815e871b00d407d93b287130bd41a3917c8653417c817835d1f790c9e17a85f712e50c8e2c78aac864302249a742c98f0e0f3215ec1e50b810ad63948731067d0ab691f86aa85570b941e6426d8d9a1b4c259400380ce000a126c50722b5091e2a49396848b1b5418d42438d324ec2120c52d047312e4203858d09b1088e9c493ef0b89087e33d861483a70dec77c41698d8e09dc3574151864a0eec1d2411d937e104c01a860704f603962389306817b00d486484132ae101d66878cef19f901963c4878700b3028424f40378e5e1c9c19e4029858e5082011c04f014a471c2d291eb26fa0ba2009c0cd064d00363c481c08017014498040098912029a003c6c5268500162ee91128007085495c4001800600047418069002601d473b82a32376362412b95e900b60014003800b004203041608e7900fe00243ea909b0f7a188c9a295ca8013001c0008e8300d20014005802101820b1c004400780023a0c8dd8d89002601d473b82572bd2003431190f91d0200f4003919110f9001e0008e83001a188c22383d50892001c742802900463a2c001846708ee12cc2588705006e3a240e590ff1ce900de28b85e11e7100360038e851d1a0004741800500d200a400493fb1cf201d473b820f0006004c15191bb1b12095c0069049101a20548d8887b10a609b436d83590dda12cc23b84690ab605a40724029800e3a140408029002601d473b82a32bd2001c74280812376362402d800300023a0c12b862321f2243474040298006004c03a8e77054646ec6c482572bd2016caeb4023800e3a1474680011d06004c03a8e77054646ec6c495e900b6001437786270db22744004ce7f000a074c0eb81c91ce23a2473a851722c9001e0008e832772188c03a800500023a0c03491b900260b2c00382c91cfe0fa404480031cee0a8caf4800d24e2111427a80091ce214541118035006e001c73f80011d0649c400180132bd201d473b82a309ea002473885171d12075c8dd8d8904ae016c4b59188800f000474183e9000601a48dd8d89002601d473b82572bd200149fd8e79222e4ee431182452092572474091ab007a1ee4913845b1d0e143cac78e7103aa3a22001c0011d06001c0018e8d094a4ee47424003800a00047418069000e3a342528e85002601d473b82a32bd246ec6c4825700060e3473f93fb28fe49c2003c0071d12004c03a8e77054657a48dd8d8904ae000c1c68e7f00023a0c034802925ad001e00980751cee0a8caf491bb1b12095c001838d1cfe00047418069000a12ac2518e8d1d0a0b1c8dc40038162000474191bb1b12004c03a8e772bd200340028321025e143c28b8e871d1212ac746800b0052117c96483b91cfe201c73e813b00b239d2000c00d000a00040588003004613d4190812e800301d473b806500260a8c8dd8d8904ae57a400680050f3e11547438001000e0c3c05e8e71025e142c09e83231d1102f600091bb1b12004c03a8e7704ae) (ReplayFast.packedGroup 6 0x452c0cc801717da154ca2f4017a2921cc4087802709e216542be87890f1613bc2a4852705b655c49398351229645dc0cc872b06ae0bec3978e7f05e208bc11686210152005c32f86db11762a346048b4706fe023c35f8d531c0d22ee39a877511762e8c6038a8b168a433453a88f491771cfc3ac88f5114e1cbc3989045218210b423183f28db7304c5488c1d18462d342d5808f095e1c3c1e992531dbd0bc68a48731021e009c27885950afa13bc2a4852705b649cc395835705e20d448bb914b095e1b6c6158ae9174e30046098c1d18461cdc33f86bb07fe1d1c3ba84bd0c2a46544628c2f227e3d6c23190c08db71b6c45d867b0d0e2b9a45dc8bb184244cc60d48bb91762e8c60387411e4d22ee39f91331e4e302236dcae517f62fdc5fc867d2265009e93983512296043c8bb819922921cac1ab82fb0e5e1cc473f83f500ae01a44d6822d002e009c82186db18562ba46008c130cfe16244de808b095e21043cb82e51b4a0aac366829d00522a84ac586948db70d448a5810f1cfe45dc8a4873105f6066402b89ad002e0f8c821822d07ea1b6c5cf8bfb17ea1d04a0a8ea517fe3d6c5fe46dba4e60d448a5810f1cfe45dc8a487310e560bec0cc8057135a005c1f19043045a01a41fa853b11761d043ae88fd117e1b6c606923b03de369425746db8eba23d4463867b0db6505430886bb182217cc7ad8c0e917714ec5d08ba50d7619ec36d88bb0e7e16a479e8ba2935b043c02b927306a2452c8bb819922920bec73f92231372005e01a8017135926e6087805707ea4524395835705f61cc41a8914b20860f8c20b8c0d13a22d245fd8c2b151e267429d8735011e26e43ba8d5d1842139442849ad935a00d2911ce7f00ae488a4e8c10f06a245dc2d1915319ea080c0e093e713a149ce1a8914b18513c9e33d83ff0d763c9c10f4e7f85f245226e0c5f30cfe486259ac74d1cfd2ca62d184f28f6b0e0ca6987b51de5011e02380769263064c6e044d18b26166c268492f925e42d44988cb30d0e2ca2497c92f197e557c59a492f925e24c433c8b02a4bf5604938525d9ece5662198c3310252489cae84ea380f6020475152578ad6498a92ac08521b2489c3eb5247966e2e64921c2d118f548fe16882d9172d48f639b87391a01444e39f9112a4730b6416a8a62a46b43242784fab9f56522a886c485221948ce3a8921185ea4842918c133276548be25e8c56881f135c021840ea453022456d8d88a44f1ccc90ec4cf24394896102859f03754876266803495b70fbc88d48b386a20f2a08fc4a91166047a28fcb3515b60b5457b413b8b261e442638d930e9616dc09d851ea43717e48be8a50a433232c308449b89363db2909c4731ebd48063bb8c34a3fb083c154826aa3eb3ea4a3a806ca3d71b1c30382750d55209613b8824a3cb1cd48f251dd89f23b628a1d14315254756926802907a547362d58c9ea05b40b49c551bd809610a28dbc4c70a3d46c61cf8f5f1f25445605f81e703b64c449b641b9837207042cc93549b734d7c8bb839e817736e488a80bb0b2e42b492c406d8076032403651ab8e660c3406f92b8a353425c917950a8c830dec35e82d10c8146968d28ce30d7e2e428d2c6bd0d762de28d0c6ff063546568cd85f32329466e33285f32ac1464e2388006a3234b6c32e496f92de0ec28c6c7370d6a213a8c5c383260a559a421c383108645727f5d38f05d9091e25f82470a923fac07e83e109d5460e00c95589de71cf4338875a90ef19ec43b8ef2825b16ec09651818d6e1ad4672517f84e21ab2075c72f0e5a04ac075413b827617ba8bec6e9268545be8b78806a2f30ad416189dea2e7015c30e921ea2df1f9c76c5143a2862a928b6c0c3255145ae25f93ce9d67162c75951639a862ce416c8c7c812b031404a515d870655028a8cac30b1633fa8a1c383150944e668485871a594476353873281c7038caea485190a215e288ac0e70315411639f84bd0b561d648228500a2271d045eb51018e8e2f9a086c549222d03f607e810d006905be0e2816e9f131ae47c44e1f8d76387a86fc1c52a29205601e8814a17f071c08f4ef38b0e3bca856c46d2b81426e03f957e9b83073c6e05097894252fa73ac59b1ce937a63c98de89c0b1e6470250838da6451a824c29122d5410e2d09082a043030caa34feb8a9245ba7eac2b923493efe27b95109f530644a84406780ce5432648c02d19213de62ca93768f5706a43d54f678d864bfa7adc6c12add3a6603d8e98831b07840c64f498d82497218ec05d06393cfe1bd8fd49e731cd47ad4dcb86fa372a791c37b1e4518b639f862c9d6f1aec75b4df18e9237c25f6c55317d928960848a249e371ae47d44e658b463992648c01919210bfe17f8f3e9cdb19ec7364f1987c20fac2784db79b6e4bc251cc6a914721aba77dd47712ca275a15ec56f05793ba6029916c82df03140b74ed9839a5552011c29500453b5614095569d1b01441f1848d08493a2e0f193fa8167079406d81af01650efe1df878c9d134f2425849df8e52277a743c7270e5e3f926ecc5f30cc614b46ec4e8587c21092741c589080e14dcac64e27821e091a45dc53b29aa22ec45e88c711ee389c9694e1b918e1cd42c492d30d761c6c4604df99bf21d7a3d2c1f30f49151e70d843a8a43151c29091809d031b349914e7f8aaa))) (q (ReplayFast.packedGroup 6 0x4d6c6228639185655cc55b8b6f011e306c66082d50bf21b0c3ba8ca714b21de43be92bd14a215e413283691ee60a245e19373105530ae4f6859302fa438ca4984730bc620447b242418eea329c50d85b7193e164c64c8cc1196e090436293af198614b46154241996e1dd46538a1b0b6e327c64c8639198229646458421080e09043c88e7f02fa524c844836f0d3e1cc48714e7f991629645d3d573156e151e5d38b6e84831c6c66189090a8e090250dccc114361dd465385930eea329c4f88c2f14b21dd46538eab0ae639de2398d3393da27c48764a1b93da1dd4653859313e2296465b8a1b08e24e2c2bb872d03024c1c13c80c09437326450d8c8b0e2a1c6c6618909282610ea4c6cd8506ce54d231ccd3303d618e43ba8ca714b212bc2cb84711b0a0d9c4c64d858d8a11c407286ad0bfe4a22699c63914b21dd465384af18434e2cac1872d184118e63ba8ca70c721e445f684b2997732dc64c8c8b0842101c6c24a1b993229643ba8ca70f22286c55b8593275e2fb436186c7191632dc2108b6f080e2e9e04780a71aad18e63ba8ca70c72149c65d8ba71edd32ee65d863919861dd465385b7193e14b464c877519df137c6534cbb8c721dd46538cbb1ede45344884cbb93da18e42938775194e27c452c85931d5632ec64c84c11ef24e2c23990ed1e4932ee3ba8ca70c72330c2968c9f274e12ca45ec77b0ef21df48ac885f1e7118e631c8cc1117a32ea1abc9ed1e1e13040be811506ae54d467748bd83d616a452c8caf19861dd4653871526ba30ac45e8cb729aa17e4645859708e203941b39250997729644f88775194e308c31c8cc3198230ac65b85f9184212ba611c59918191c366158cc28bbb22c408a85dc8c7327b452c8775194e18e40f58593198633044f88c2b196e1b0c9ad870d06364bbc13d82791b120e92386c9ed05ee3664944870d1ee518e63ba8ca70b26330431c8a5913e21dd46538cc3185632dc18d8367185e15d231cc9ed14b21dd4653859313e20b1c31c8c99122a0604060463994b227c43ba8ca7181a0bdc6618cc109a6308c3c38c2b196e17e46108c2f0ae61ccc4dd8639251130be4f6870c98571dec3be952e98471dec3be878d0d8654bc65b4c0d93da05f4606938902220bc2610c59708e20394aa78576983b19c47e84c1b8ade26da609cc97215232d2608c27b13da4874a928034981b0bdc0be9583101e4e4467a4a1b9436524c34f8a3e98130f8c2124bfd8ef21c6c756866328992fe63998bf793da499a139c22b04e52fd62038c38848b09941224bed8d8a451a5d3c10f27512e9601e80c927e109ce4f68a3f271209cc90e4ba3a8b607022afc7750abd2e861b38188969327b4088925a968f1c5438e9452968b12e473b4b3186a21e647964b2b8d964df2573c8c90ff92b9633394f49543164c3844a8f8b2a4e82546c7951e192a2e2ad847494eb156c0b649d1822a2ca24dec6c70f1926e63ba94ac935b02ac03747b38d763a0a272c52d0f66163c27249a186ea4572496d4cf03ed17762ee949891af0bdc84448c5822a3eecab8484f8e921dba36dd59926c919968ed89448cb317cc7a545238b0a213a277c6e10e5a4e2a272c52d2941137e08789a086af05f417893912426438a178c7312252487216fc0551f310a0e13b939106de1cbc17e81eb233e4dba0ccc4c121a5043639983692aa1018e29186aa802f005c0cc914905f61cc473f810f06a2018c2788057006a50949984063821a005c03191490e621cac39783511cfe452c3c585a10b2a13943108231003e0a0a164c2c905be34cc33f8cba85bf19cc3338cb485932c0c595866516610a0e23a82f0821b005c8a48731021e0d44141810d09e10a0e02b861d266104361a8914b021e018c08691772292152407180271cfe005c89a872f0f161e241e981ff2b760e9a086c017021e4524398872b06ae0bec39783511cfe452c141810d26f65484278878b25f61aaa086ce7f021e0d448bb91490e621cac1ab828323ce066400b82fb0e5e043416486990d2a1bfc32e42c98c3a0fcc8764283a49a0f3427887970c3a1a62086c063021e4524398872b0e5e0d448a5810d1e321e2c17840178332018c2a491490e560d5c17d8e7f021e0d448a5822b045a00d41418f1907d20b241558699002d0b263c4878b06a21cbc8bb80e3004e0f4c0ff8a38804f46ec7ea8158802f0d448a5810f22920bec0cc8e7f045600d41418f190b4616540c5822d002e1cac1ab82ab249a24bc013428386a24524398872b0e5e0d5c0cc810f045a0a0c16494bb05f639fc11580352086524425742c98592043c1a8917722921cc4395872f06ae018c0cc822d050615248a591bb05be038c0ac81ff074d0b7e26f8a090e560aac78842c9a2921cc408782fb033239fc115803520860d4416f82c705821b6c1e582c9053a48d41018f6c89bf1cbc39587310cb23f5c49642838d321a546d282ab0052562a0ccc06322921cac1ab872f0e62043c1a89177229600b405c8f17021a51cc46b822d141e1a6432c4063a2921cc4087835122ee452c277806303320a0c420815e80c7018c26f4199821e452439884ef00ae13b41a882fb1cfe548401a8417033122ee02b93308db71e2415d91d485e31aa435782c12aa106663c4878b00ae1cbc11886a925be4752013d41b0651005e087835122ee) (q (ReplayFast.packedGroup 6 0xd413d831b0dca3d7c0be8ab703024df46228381074a27dc215939d195e244445e8cc2848327b40c185950d82130420f92bd1b2a09ec01a94b90df6521a0b8c9ed14b204740548775194e27c412a82f10b2a130420f857908e63d7c1b889ed0eea329c52c89f1023a02a412a82f10b2a13042bc84730bf21b0420f8f5f0e6611149be891505062dbc64586ed0eee09ec3528241289200d455b80a7019e023c6a38d5f1aaa356425482b30dba073c46d87f102e109564f685f908e24c1c370827b04aa48745f6841d0df63d9a178c0a90eea329c21d8775194e0bc42cc8ab7191602a42fc811d14b20dcc2b38569257a4aec0b4827b04f20da41b38b6f014e04340478d550a223bf43a5825317864f9c26e45118eea329c2c980a90bf229647b78d5d0ab239249038511178636ac26ecd450626352a1b9c775194e0bc42c98c99015217e408e86c114b21dec38a83731376197c3478b0519863dbc5a3875901da23fc4db935f045a217c1c0835116de33dc62243738eea329c1788599156e164c64580a90bf204743608a59257a36540b4857b16de023c05389b71b920dcc3a585091ede3572178c0a90eea329c178843b899a133c69942f194b202a46458775194e0bc40c18e7714b21dd4653817d156e059408e80a90d824df46228c990bf21dec2b981690b522dbc2158709195e3dbc0f98f23278652ca178ca59023a02a4360937d188a17e43ba8ca70e2a15d42bc89bb0cbe1a3c5828cc30eb623fc42f828316de3e7c67b40a9823a1dd465389f114b202a4260825514b20bc421d936513da02a43ba8ca709ba11cc52c82f1030627c413d8f0f0069137652c8775194e0bc40be843b01523de4ab98b6f023a3d6c65e85a9156e059464585950d824df462284c1196e1dec38a871b13ee10ac6578cc303e63c8c33187fd1cc223242939385046910ee52c8775194e05f455b811d01521654360937d188a32dc3be838106ce27dc2159423195e330c65e81f30cc656845e1822512225182178ca59136e1dd465380a90b2a245452c811d0d824df412083710e5e0bf46cc86aa848324540f58595098215e4360937d04f20d94353843b273a0e92054c9ed023a1dd465389f114b202a4178872d098e1b841208181087909063ba8ca708e2165c08e8577048210ee384915a85e329644f88775194e0474054825593da54d40c0938b08e2165c36084ad1b7e10f413c86ac841727b4a9a938b08e21b041b392d70d5902a664c8cb7023a1b043ba8ca70ef61de46458421080e02a412a820b098e327c12085711eb632f46ec842b1985095664584070eea329c52c8599156e09042b48547049b09dc7988168848326dc52c420b9932322c2038a5904162e9c52c877511ae329a105ca59023a1b049be8c450eea329c9c48575156e06041208caf03e6082c6b342418e120472054c9ed193232dc6458407084204743ba8ca713e229640548731098e327c12a939116de09042c9859905e232bc55b8529011e32ec6ab8559009a4582120ca590eea329c08e8255098e1cb436082410ad63d6c35488f922b5090664c8c8b080e09041268ab684ab1cb42b88367256909366c38775194e131c64f8731191629643bd871d0ef215dc9c8846324be2dbc6c1808f09ee3dfc23f424194b21dd465389f1181902a664c8cb71916101c210811d0eea329c3bd871d0e36090455b80a9049a164c2b38caf0b7235943b5865f0876233444a84dd1232065c0c88c9f1aae359c8a285d8849b04743608709085616e2054c2410842326465b8c8b080e1dd46538a59049a164c2a884730ad216e4054801d04aa1cbc353837084ab047452c8efd04aa508c3a48ea084ab2f0c65e825525ca35ba054c9ed156e322c4f88a591ebe4e445b780a90c73023c6ab45b9993232dc6458407023a29646618f6f19762ff42ac8cbd0bfe508c3a78ea08aa327b408e86c10eea329c4f88a590af606041b3926f0d59093608e86c10eea329c52c857506ce1c24215942319863dbc5fe8cbc8483326465b8c8b080e04743608775194e296438a85992a5642ac9c4937d19863dbc65781eb0f6632ec5fe865f049a32f46c89078823b27b452c8775194e18e412084c10b2a047420f89f118221544239856f1ec915464f684c10b2a17e420f8551257a36542bc827b04f23d640c180350dd6192c20b83f28aa327b40be892108e63d9220fc41f1e0d04763ba8ca70482130431c89f114b232dc2a88471271654d44908165030655cc55b811d01161c3450d8bf7009a0f9a08ec9ed023a106c4df4551895e27b46458775194e09042ca84c10c7227c452c8c110b7216dc64f869f2ae62adc5b7808f15ce15449de8e731e4a13ac2bc9297133a01540c18d5d1a8a00d427d83e11ab12b9e6458a590eea329c31c824118221a7c55b957316de023c65b8fa30e1b33044848775194e09042ca84c10ef61de438d877d0e1a149c9d484eb01da0fd40d38ae70c191a7e260817d124230ac34f836e98231dd465382410b2a18e44f88a591d564d947878c108483090425b4a1baa6a11c498386e104f204343a486ea851309e4060c9ed018109064f68775194e27c450d85b904821b0c144847124360302144c2410d861dd4653859305124ebc661428984821dd465389f1185e1dd46538a1b0b6e327c64c852d19160904361859314b2) (ReplayFast.packedGroup 6 0x322c422885f06be0ebc13282cb05aa26cc5b7415782ae0472178c7990b6e2afa0abc157180224bc1bb8b6d06ea310c65a8c9705e2080c08393dd0d321084854906a85e30dd41a88c4282af035c601837502ae149c6228f6f06a2081a0abc37706ea32dc6608c99188a2dbc2dc8c8b21061e6425b40d7998624bc18b80d702ae0bc46018323155a02a465b8bc31982329c7b78ab70d6a059c48291cb12ba2cc2178cbc30e822ab41788cb6862f035c08ecc0306f22ada06bc92f1986035c0ab811d06a20c5a178c0a91982326465387590d6a16048f1411d863a1d043ac811d19322ab40548cc105e2329a08ec8f5114e223c0548c931942160425d8945012e381c08e80ed07ea10ec325431d955a02a45df8bbd0c16383218bc5270406041c108d1bb02c5081e10389471aaa381206bccc302ae26e447a8cb701ae084445387830f02300c1bb835b1932329c5b79359274a387c23183f5234e322a06bc15701ae08462938f6f06a2041c5d940d7937232dc47a83731806329c64c8aad137223d4479874110760bcc18b89cf063a0ddc44787830f02063c05493a51c3e035c25d894507ea10241fd821101da24b44ec879c925b23d44538b6f0877169421d4373914e223c3c18781176a2e7c5dc89ed274a0ddc25d89450b4a0fd459e80ed0875055e49781568483399c650415782ae209c52e892d064629744138aad015226e447a811d108a230412086b506e62ffc65189ff15650c8e1918ef515510dce5df8b9f14fe3a0c8c64241904e2ab46498cb3187e2fec5de8ca106e60bcc120492d955a02a464b8cb5197e2f046008ca5156a0c8c35a898e82af055c29381071dd23dba0abc827073e24bc34c892d09ea424c82f81550286055c0a78fe71f22392c7a180c91395242665b890919812ece2cf8205037606340ae49b98eb61d045e1460b976a16045dc411d91ee23d455680a9023a23043058c8f137231fa4f6cbb5177e16e45d9492d904e0e7c34c892f125a2edc4f68cc320be149c52e8827073e30ec889875b11fe217c1d8830b1dcf07bc7a1819d03223b9c7e0891b2676056a5dbc699125e24b452e8827073e2ab455b90931dea15645db811d0da2192a496c827073e24b48498c8d020e3ba2496c1071259192e3259545196527b64f68aa89deb163c2c28c8e976f02a446088f5176e330a5d5c6e90181209e76f882717553ba62cf8205268206ec48d818d02b524b60c7839f0ab217242cf8205268206ec48d818d1786209c7258f431f223f9c064803b038e24b2413cedf104e2fa276fcc0307062f0a2ecc5d926853afe99089129d5b168c9dd470d8a621c32755c3471d1532c63388cb0914b22942b14ea18ef613b2745c10f22ed32a652e8bfb187e2ac46548bbd070607cc6fe4e8394fe16145dc4aaf955e16442c58c82955f2abc2c48aa69cff13c473bc4c5098608ac11380348dbb0c3411582270e62410c606411d823a1b746424e7382ea306a732c5a3275213b426292029747168c9d484ed09e6131426184251cca01445d140bd8b46027c0df81791eba08ac11380bc92a70454594895300ae4f5a738c11526bd399616f8424976f2edc3ac4e6182ca4572714c1e70a4937f665a8c3f2b422ef26ecc72d0e6246426e8c1e31ed137262d18e2d0212154c10285ef0ada06ea555c645030d27b655a852d15550cc64f683309b7f27b491a4dab93da49526d4c9ed244d36264f6921c9b0f27b47d54d8393da48a26b7c9ed23a9005e4f68016848f27b41234d6793da3ba26b2c9ed235503f64f680fc9abf27b48d84a3993da28e26acc9ed1d15355e4f68d889aab27b4738490d93da24321c6c9ed07190c9e4f68326864327b419047f793da1fda3e0c9ed0f81352e4f690988ddf27b437747eb93da1faa21ec9ed0879351e4f692a69a8b27b48dc400b93da002a699c9ed257132ee4f6952081d327b4074402993da00a205ec9ed0179326e4f692a28bfb27b42fe4c8793da36fa640c9ed1bf930ae4f68c9a983727b4a574c1193da5472606c9ed2a612ff64f69448974f27b4a234b6b93da38a25b3c9ed25892d1e4f6930095ff27b4950497393da25ca573c9ed225d2a564f6925893f727b44fd4a5993da4102527c9ed2139286e4f68f5e940f27b47b2499d93da39924bec9ed1f4925be4f6922c924327b49a7491993da4fea487c9ed1b5123e64f6937483fb27b40fe48ef93da4b5a46dc9ed259d22f64f691368f6727b4487477d93da43c201ac9ed00691dee4f690c88ed727b4868471997ee4dba386c5ab12f91b7635d86b5190d1a7e5278a9506fe2d42325c6bd0d6a2daa305c5810b1a32022ecd2710cb916e633a8783080e151c38b87191dea281a2b5cebf0e32265a2b3c10727b915463659146846b163420387b30e2e1c6477a82348a8f387c6e84511847625ba26ec4631eb510ee04f91a7037e118c7a7441f8bfe5232191c58106450dce0548ca1187e2d9c5de85810706242a1b4d1751fb23e6a1b0c8ef0c16025a178c5811c1909563a091e484830dd447a88ff108a217c1b0835f075e059c13282cb13662ac20b8c67d0cc62bfa08ec6b70d7632ca054c9ed0eea29644f88ca7023a02a412a82f10982165420f8171030609042398f5f006a09ec1b589ed023a02a452c8775194e05c40c189f104aa0bc42ca85f90d82130420f824108e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc325dbd2b726d62d825dac1eb03ce14725d9cba31586163455e4ba38b1e16446684b9f86fa0dec53c4b5d9f021daa1cac39526c92d2e6b7860a967b07cc8f84b2f8b36389a580c5a3022a50947e784ec95fb1b4c9764af39b3a30ca559d07108ae38e2527ca4f06ea0dec5a54a4f96ba0ddc5f7456b8ad624de38e84d88fd70dfc1be8ad48f3b163c2c38aca8cdf1e5c1e683cf03fe22f220ac4152b8919560278053038115165b581c087cb1064ae2431f989e1afc5ae42498ef60922096c12d063e1e74361879d0cbe17dc310875104520bd401083471ac90d2e3c58787069608240ab83cf11b617ba18fc31f0eae24dc580867119710c7e34386810cde2cba124c0fd292104b6124879d07ca0c7c364865f290e00843a88f1f0bee015c32a80c1149e12fc2a2812c87cb1e74124831f00423c7c02b8ab300620f943f54ab38bee197c2568ab2855b50fc15646e7824a0e6c19d46558ea21b9c1258654957f07cc91d4ab3a5964c0a124c249063d2ac675a829c955b005c2ac4aa98b5634aa53fc2291aad0aaea5d802905550cc61a088e7067d0c7e9cf929284931d5c3ce86c91e3e2aa412480570bee1d44010865f14fe015c2fb87510042197c6638423273215641f0948f23763dcc8878331063e057a124c79d1e3e015c20a80210ea2197c2fb8aa91ea2092401a8a590eae10642ac91bb238636a4ae8834702bd2aa63ce8021064d29fea438a4f9ea209244884a118d7a1ea24f6cc730ce22bca4e7c033003e08c24e5c58d19f526e633189978cfa2cca4c7c03304f905c673681711cda32c457e495d82ba251e0238160925b161c2c68b0892231dec64d490987320e6c06048b1a02a0c3220dc5a109861dec07e841b09e520fe2e281e50af11e7e32b94ab0ca91e763cf86870cf62cb2386cb490381192eabb84ec8c171e2c3c487128bbb07ac06045c18afe1c32204d0b508110a3635f828c8b7b03b49d940378ea20ae415d80368203040401a45b98b12161c664449d8f8236a221dcd890fd5102669c868316590fee3d993b286e70df4a0443618992352a178c47302d1088e1788ab7196e330435a8bc30e82242411180a906c247942be858b0b2232bc9d68c8a86c3088c00b8c9905e22adc1bf8b6f198224244dc88f5118e08e45e18741196e27c4111836106a24d7c3d994150c02101c0b4846f19150d866608cb71b4232f2178c23905ee3ec4111c223178602a465b8cc1156e242462286b506fa09542c5858f0b0a32bc6778c9884e70bdc115939102f21c62111cbc30e8208e465b8cc1121226e447a82730b4631146608c9101520454111941507ea39fc5948b6f06f63be42a98f3b0f3625a2139c741193226e447d88f5188a324417b8273194e05f446b8f9303d6308a139c8c70d6a02a42c091e506f62dbc1158273013e0bc436a85a501fe1c62178c7b11c220b2c41242739916101c30a42238982284417b85dd0b7a088a120c17d05ee235c13981eb1f2508e606b8cc2823b15148b540d79786035c1b995b90482300c08e8017156e32dc3a087970e6a32642c782391ede1d742e088f50d661aec4478c8b228e329c25d83608473326455b8cb7047214b464f84ad0842322c203840904122cc41a88a4f03c63eda11cc23907022cc211ccc99156e1d0411c88f506b61d6211cc845111e55042048c9f04720bc21b9c24101ae209c1b98bc314ba1cd40548c03196e2adc622843b07f632bc4888eb303e612fc35d8843191605940b39535194d10ee55b8741015212b464586bb0b220d6c8f2437397861d041b9824114ba035c6018cb719322adc6228f6f0a5a327c204915d108e23dc41f89b91d52530432f8cbd04661d3c6ed440982ca059c9e48ca686e7090452e882701ae2f0c1b983fb956e31146f68cae86e72f0c3a08c03196e326455b858f0b821aec178c4ad19150906120801705e10d6e33e8b0485e3035c12082f117861d040548c03196e32647b78caf0b0e1d7447a835b16de1e5c582867d046a257c645435b86ee3be2178c24101ae167c4804241904e035c5e182f118063114120835b22a624421adc3750b46433472e88f503de21148aa954085e32f0c41380d70e8202a46018cb7193231141ba82f11ede32bc8668e5d0b0e23d40f78997108a3be435d954116de322c0b2809f0b4a06f2178c59f0e1109063ca8dc881af330c49780d7002e2f0c1ad8c0305e2209c120852707f60dcc47a89b887f7209c1cf80d7156237f408786991dcd09064138bc30e820d6c60182f101ae1d6447a88452a8209041b9c8452a82330455b8c45231a0654ad042419952137c120435b925e035c00b8bc301ae0bc46018115104e0d6c29388b116522e8c732849d1dd20d7e3cd90ea86b71d042d1875911ea2114aa08165037607bc72e8c44863b08749d843179746027c73242f181ae300c1ba80171889055e3cc8fa681af330c497831702ae035c1ad8527180632647b7852d0b260c741788c9e86b702a465b8bc31982326455b87410d6a531218bc92f01ae166418b852706b6080c08383510382246c0b1435b862e300c0ab80d7063b2f0c64c8c451ede14b44dc8c9f11ea4f244228e60862f035c0ab8317196e330435a80a9178632643a085471e66322c2c38caf0f322fb218bcc0302ae209c65b8cc117863264622874105e643342a388f511fe) (ReplayFast.packedGroup 6 0xe4c375434b80c60bdc34c869306a617fc3a4935f2b7e1ccc8e19365072a0dc46c78187184239b4257406386a2018a1a2cee720f5018e1a28063069656dc0ff8f2700a603ec1cb822d04523d9c77492bd1b2a0f2e160827c872f0d2c1a28063125e3c1a1a5c35107de0d14031816317f60584184834b07a63c441e581570f0e0cdc64683971d6208b46ce93991e710e5e4978efc86970fbc5fd834528360d2c75885f90d863674358434ba836058c0298bfb055e3bd44108231005600cc303839706964e3c459c6eb07850d2e362834b095d1ac64dd92bc87df0d140318559278212ca1e1c6ab0d5a02245fb43978ea23d42031c353222224944c3872b0e4e0c340a4879306a61ecc6af941b0d8e018a1a2c351072e0d14adb8699045e08b41148eb10d2e07fc1048c0d1e4e0c241d386d9095d0e9e95e831b07de18ca1a2c39707860d4c3c983cd03ba0d148b8876f0e521cac3938749074e441494482bf0c361aaa1a2c793072e0f0c1a983cd068a3ac4114822d0c2e186c89a94f91ade1aaa1a2c3c30d2617fc3c98353079a05241a2915f1be225f4363822b15622914357846f15290f0ea0d86b107861a62358c22d11650f0e1e181ff0d6205246f48f230d2622ce97d831a8d630d148af91850e5e22cc97d831b0d62564434948b3a5be022460d47b386a61e4c1e9439786a21ecc1e988b30f261a6434b8f11045208b41cb8d8304fa4af23d9c35128361ecc7a586990d2e4af4114822d1b063bd27a5c8791bd239a23d9c3510f661a642ac822d0f32357a3d9d41b06a21e4c43c8763141e39a418485ff0e66357c2ff86c712ce1ecc1f786ae9e870a441b84ed586a21e5c186872b0ba6283c0ff82090ab23c9a507c3511daa0f3a155ca0f05553cf624284b09e4f45dc793463f889218fc88b4f3980a644643998d670bf608c2757c0c301923aba798c61d1b2d3cbe81a903308a2388a796c49705393cae22483f29e4f526c0af4f2386a244446f4822d0d25365e6cb84269e230d440ab88b30ab22bba77acaef1dea0f2a783c2090ab2323477ec35120f918fe31f93209deb058488a8df69dd332ec1f18229084d3b9e65391cd195d3b5618680e302b137c68c393311e2e007c0148df09cd339a43494001807600e40004ea3819207e2741c7251e5539fea6f8e3c96bb1cb43948b5c85d30abc1744e399c72419a736d0d70aae46ec1a8820915de2cc271cce3908a241c2734c2b9045a48326afc3d3144e0f3a468c8d10eb5315e561858519f107f60fe881095332a642c28c56963b04246af4a6994d2161458e4e67a7d639963e08c9a9cc3312c2038c5894fb2f442c78a848a97152c53e49c3847635a220cc9c3083139762ac90068833043c20c45d583e61752406c75b11ea23dc463880c9c970eec8f24927810e020c4934e1fa94e23d2708c37d06ea2a4a706c91b1c11381e04f85a50d961e34083899b001a4bdc532897d13653816630858f15492a6e2c78a9a97eb0ffc5fa4dff840a159a6aacbfd1aaa00d26b2c59b021e08148738d649bfb0e0c42a495b9282256a6f6c165134230b205ec9e1021e332415b91d9017a4f740aa83169bb308ac3bd4dd18b1a33aa5b9c58d16e5318e2c48c049537160454d4b0f98c62c3a20cc41919923f3c16d4dc986e237143eb4d9d882a27aa6b2c2050aa642cc5944d5f840a167c0e0809927ba38b42a993d7165128ce2c983bc9177231445d493d94664d8c49e48c5918a278420b8afe9aab05e46e88d5e996b095c81848bb822a22ec4624b4386ea0dec5a14beb96a60ddc5f54a7b88a238f22b5c6bf0b1a0ff42b54a7186fa0dec538454b86fa0dd453d42f9818632d215bc73105f100de15b803684471d5c1114273933609ca05ec1150179035e3ab80d686af27841ab42358a6e08d2164c171059104ee2a5813a8f6b1cf43da4d4b8e7e440267dc0c31da90eee38a83ba99e7278480d4b0193c22c025d0c1e3174133be2cb90ac882b17ec20a4cd980fa3a8a197c7352479038e19780e29993130c8214cbf8d9251b21c6c74f0719203639b880c9973016c8c443b38b160eca290c74b0a4105ae0e7816a996b010498545b183a216c21ddc7790775227e2cb889e8b67129c2d94cb3a8ca39a2615cdff1d312e767b18c2a94fb2e741bc8a7c952f2d541bf8a9894df29bc54b837f16a529be1bd837d14dd2e7e5cf8aa506fe2d82658c7291bb132a636689f6994b2b341be8c7488871d3c39784431529328e5e685911509324e552859118a514b66498c9f0a5a3262221c4430cb93286a2a84c71a95324e299853919e5323e1858f2f0c2931ce54985851849319e68185871a513156633857f0b0a2b2a1f3d13d06c50be617c80fd07ce2a52587d22f18a913ce27584f3098603f2496c92d161e16245834c3f852a0292577c16117f6575256bcad705aa2bba611cceb0b222b42600c16503492ffe104816297f7058c06c816091f30bdc47c4af583c6467a1d2d3651b8a0e92532c9b726ca298e0ba8288939706044e585770e624fba4e5c1810af123e647c828f1b8916e62dc89cb19b127b64f686630cfa2bd23f5c7eb14ca0dec5314a7397f629cc1bd8a9e97f70df41bf8b5a97df2f342c68bd0979f2fbc5e4858d179d2fbe2c4858717892f06638858718c12efe88a83cf03d614925decbdf0a6e2f425dccb49152a)) (q (ReplayFast.packedGroup 6 0xbb26f8c78d038208143cd496d8f2a25b26f4cc6117062b0c59e8cfe9bab2af435f8a789b6f14e404b4dab9b561ddc5dccbb923c936ae5d487411c95107e360841e9b4b4dec8d04d978cbe0c744974d6f83aa36da5afca6b0b0a2c7a28fcb5f0a3d357e1a081372765351e05c82ed148934de2c784d899c70df475945d98bfe17625afd23f18f248fc5af4ce181f62aae085803495471ae455143d385ee0dc46e28aaa879f203c67a42fb8b12161c5b841b99f62041c101835105f60f4c1e781b9187f013c61f484386ea210a18cc74105e60c625afc2d316bd333e36682e1057e3cb45584c5f860e4d3260dc26513f12fc61c18ddc972f10dc6da419587062684ad083af032a48e25bcc77b29210d2e322834a95470b4c7104a9198362de435b8b9694ef29dc901437995222a8c1bc8bf098af09dc6e44c27a40a330a609cd89065a48222aac55518252e0639b9276884b1cb4302842509e12b065c08ccf011e2b025eecc2707062f72548c37d06ea2a42610c6ab0d5a181423a4c1b8d7e1ae46744c17a38600d2221c44300e12fee20b80fc97d710f43554b4b9cc62d2a36ccbf70db200d25c7cb8f14412efe01a847312192ee638b8414972317c41e5479d8f3a4542573cc570b1e2b9a5c7c72d1cb52d364d08b4d218929de0288a768feb071406a816d0fea47f25bbc58d182d2dd65f9837915492d36132816512952d2e67286bf17252d0e3ba8d24944f317c1bd8b808efb1df45af877d144d2cc65f982f317612cae3ad88f523ca3be435a8b9881674fbc0598f9295cf16045634aada44243fc9a0494fa28616146348c7307062f620abc157172e1ad45c8437786ee253a54cd3b9088e0f3601983cc874f2ab454c83a6955b42147208455210d2a6e9248df69533116c2268e42952f393c2008d9e952b17fc8be94190d5d1a6e5fb869b010e0f0a53bc0a524050dde1bb837b17e129c60be8599099a11cc2bc44c989923b5a4a7cb4d06ea2d7a1f9c7290e4e0fca337c66f129e34da459c6050db31b6417146a3985231c41c18bde8d372fdc351869b017222ca1e6c605079929265a18bea9487567cace8dd483ff07fc6954a2786fa29da507c77517b1253e35a86bb19d115562aa894f1a01273654d8a98930f4c7c29c8d9e87971b1498383cb0d51253e1fe840119c515561ff8401199d13b62aa84ed0f121dba45eca71152d1df61bf837b154519be35b86b519c50e5617b8a950db20e5220ac7371d1d0f363608f490d510bae05f82ea874f391c228908c872b1cbc1718a9485cb33bc2cb8993006907ae395873103d638a2171c46f260d0abe2e285748437086c35c86b70d6a2dd210dc21b171e1afc670421b8d761af45bb41ff9a4216ac68a41578d721af469b408d9ed61d6a013d1bb004d018e113822b1771009e013835102ae009c104808d05ca3c5c17180270f320d4403183cf0a9a4c340b0408d804e02343cc90dd09650236013835102ae289c598802680e3258c3d94027896212dc3cb8027011a01c41a883d303fe0f340ee8b2b0436351c270844684371e5c5a541ff896212dc1d38b2a811b023478b4027804e12dc17284b100e21c3c2238415139d009e25b82e51e2e0d4445e9115004e12dc1a882e51e2e01c403188bd222a1d3c02983090efa08c40ff821b02c101c6258835100c612dc3cb86cb228e01c41e990f70cdd01c615784b706a2018c038830d0e621cac1ca49218c3a1a521cac2e305ca1e5c49088bc80e3005c25b84b10d960b9402980fb0e1e01c41ca477d86121df407d8f38924b0a3c1c842af9e2e56e4157466f8cde0c34398872b23c119be09881490a39009e337935f004d01a602b8068924344545df89210a49246625f921490f30dfc047929c8437086c724472580ae365a22cce510e4a116474147b38bfe0d866fd8361006903d606880f48f2717fc52446b18062109a031d1bb00c61ecc3c986b08f671ecc0318aad0f321ac23d9c06306a2080c4a746ff8b46169421046b18406041c5074063802e018a18ec6e31eb60c74a11441f8dc6107a31ece7f20f9189648b942287df087431e831a868b16fc1a24397939a38e21c9c3930c4e18a483b4393a00618948064063a376018a155d42306361a52031c06307263b5407d810b06a21b041cb81ff05560e54521843c872f018c1c98ed501f6042c1a887970d8236941e98703072b0f0c043891717ee36749c1439380c60e4c1a8879727761b041ca820903fe56dc793805301f60e5c1e683a70d2a3ac430b843d12321aaa1d3cf3d1eb50e5e36086ff12de0f0a1cac3510f2e1b0450783d3079e014c07d86ff0786021c573941a872739b41a8879727761b041c981ff072e05243b7872728820e521cbc79727761b048af95b90e5e0e5621e8f3d0d510e4e34783510f2e1b043d98a0f1b4a1bfc02980fb0697245c1e1406380c6266c1a8935f01f60d2c1c98d9d09650e4e031899b06a24d7c02980fb17ee0bdcadf839506e21f5c07284b287231bac355434b86a20d2a1a9d2710c7636521a5c3530d2e0d2c117822900c60bdc4cd8c0d074e09e41cb8063069608a4117861706a61a5c4cd8c0d072208b41c98ef487234d7c17b911b0ea236ac1c8439386960d4c30d89f30ab10d4e031834b0d160d4c13c899b07260e5e0ff80c087270d2c34588791cd21eca1a9d3650636) (q (ReplayFast.packedGroup 6 0x144c62a8f6b0eb623fc42f88fb11aa23d4447827f08ee182431680d70fd60b5c1c28e53159e455c69543858436009c31688ff10be23cc41d88f5108a144c13f86ed070a14ec2d683af076203340f983bb152516b647e88bf0cb6450a1c2c6a3164a1d1461442d798aa23fc42f88fd117e23d43fd8bdf17b22b8c4d38a85175214ec0f9887502ce173ca3083b5034a16b42d7838505ae1eb23f5cc7715f22ec46348e7d04aa31945208e288c5b1b1417b8277125623e4372882509121ab2277cc7715f228545b043bba18a53043a2883484a3082c013821b04a23d6ca118463095a0eec5cf8265004e1c5462a875b11ea23fc422888f114e217c27790c50a962e345b78b8715ba2d3c860825505ee2e143c98de88a971af40cd44ef941e3be45a043bb804e2e7c0138a9d18d22d8438a8775101509461058f6b0eb623d4463888f11f6235427783bb11fe217c3168251153e2e52128cc55111e009c10d825116de2e1c56e82551cfa152c6f44251918e074c50a8ed484430944a1f822127ed18b67b5875b11ea231c44788fb11aa29a41ddcf6b004e086c533862d0fd60eea316cb5716a22d6c56a82551cfa2d542a5ca41170913be256821a8417086c2388f5b0b2e2e3c277820b1112420c518860901ae3dac3ad88fb11aa23d4422821b0a9618b45a68c1f186239f4575462d8a96182406b8f6b0eb623ec46a802718ee009c57c8e7d18c9152e10d8cef0896182406b87570d2a3dac3ad88fd117e2eec5eb8be30be6009c1cf821b08e21b1431684370daa424435491430d46162c2a544ef804e086c2388f5b1ed61d6c47a88c709de2ae43f5c7eb142a29ca277ca83043611c47ad84ad1ed61d6c47d88d511ea231c5618b6f15ba2e345ca821b27b21dfc53c8ba503e61b5427794ca9587009c5b04ab988e23d6c256875b11fe217c47a88c70d7a0eec9ec8a9f959e2ccc59e8d2a87771af457c8a150776310454f944518d52a0e013821b08e23d6c2568f6b0eb623d44638a6714d32d047b5875b11fe217c47a88c715c628548f88a8303e62f6a533cbaf1676285456f4a3188e2165c4c984c7249e4e2c0f286c50e0245fc06049ff9b1a307c4ff8ac492ab17cc316492b84ee0e92444c79517d91c5e13d8b9c89df16a427747158e2e1c543a08b4117be2a1451886bd0b161052428c77918aa2ee23bcc7790efe2caa306c5a1098211c444f885107ea00bc5c8860c90171af48f246e98daa538a105c47102d20934396820a8db709dc6c293668a971cb4816424394d2162c533421b8c12152c12186090dd208ac2a5821b004e337c5e68abd18a607cc1be95a107020e0c36d8c148dd318242a582430c12152c10d802714de398c444454b86b6152a312c27729c61ba41d2454b8eae086c01386bb1da2189440586c712aa28cc2a585ff0f3652e476b86159c222dd22a5c757004e086c35d8ed1101625542a5875b11ea231c30a83ff125528ce63b837d159d24ae11c84671255255635d88899e262ee2405c21b004e1aec7898b9f1771189610d80270d762ae45dc880b0e2e1892405c6bb0eb623d44638615080e2b0a312c6bb028e202c3a08bbc8437222410d82438cf619f457d421b804e086c31288890d8e1d5c6298bcd161a33ac73f874105b2135476890e51c4208cc67385f10daa090c9a146258436222436389f714662f3466b8cd10e821d6c47a888f191609562008db684370eec013888914de095410d8bb9157a25542c284df19ad0956013888914de0eec7318bcd157a09545d185851da2335c6738f0f0c4925565e68abd161a33ac5d98b7b0e820dfc4c4488991120d6e33d835a9113308c36389550d76088c1ff8615119a232c463888911f6238c3ad87411ed643a465185ff1cd92b0e561837d18c1308e01389550d762e7c5dc85911846328c649874124723a0a4aac0270f2a1b046f38f1d146627dc2be86bb1772152c0a389550eb5152e3a08f6b08ce152a4aac8f50be2231c76b8615080e25526f3c6c113ee009c5d98b9f1bcd3b5e17b8277272239e46e28031030d3b563ba8b1e9d674d7cadf82f71b9128c6542837f168120d6107883490b31cd442b885914622302756c08f13613a0e35d8b269bcf1aec5dc4c9b8bfe326a406c59117710f4639a880d0e2e1c541e84cbf8d8202fc15f8bea87cf059c1f346db845a1b6a0dccfc303712e963338de6817b08b405e40bb85ee02ea171c60505c52c0637e8cbe931b016c5d245459eba1512120c99b048122962c288a491f3266c47c46dd821e1b724a9cb0112a5082e105898c8177021405d48778a6e21da327c1c50c9d39fe35d86b519d539e623a816895a3348c5688523186539ce13b8e7306dd2ee61dd8bb88f2f1e5c7564e5b880e0ffc64c4e4b8e6a396c46049419282130464d4d118b1a14e41fe8d10849f392c5bd412b8256093a588c6b90d6e2d4a56bcad7162139b673c847d0daa535a734c5f90d8651e43574e5b8eea2e1a688c735126e23d43ac87151eed24de44789368a633444298853b193d34466888cae9ca3168c00d8113240537466e88d089a2314cc6884e4b8d7e1adc5cc4e4784f62d9a721cd23012e3422720cd8d104e10dc7294e3983e630da640c74f190128c638a8a3094a311c45284937926e230255dc591157538a660c8c611a0a2c543da8bd0930f261c4134df78572) (ReplayFast.packedGroup 6 0x55ea533d12d053643f23b8c74b0ee1296631d84488a5b14b4a4042e9817e1c3c174920a94af145c9f34a458fc621a427f84a71ba60fda51eca3d05b20b4c5aa4a3d96fe0b4462e4297852e0bba51cc51307e22a8423a4a338f224372358c01b0d61283e1f8847493ff0dac15c83a49373167493c49a78d9e436a15ac0c1248a077415a4989a006129c804412ba2ee014c114812b12e5257e9bf91f90539253e345876c9247322447ccab516da0b44146405980b212ba2fdc33122ed091ea1f932906d504ae39685fb0ea629640958034844b091c11242df8ea60b7a18fcb11063d227e36785f914a122262fc8b0090eb48045a182fd0bf24e72370c5f90dc1214674390b70c4120d67cb8f6690171dd468f47eb842a0ab2178c60505e2315a3d6c46312191e6659c86671a811e4e591858716251de63a8942314ae376a198c74d0f1e3ae43b7813705ff0bd41984247897e0bfc12342df860242ba089c5a302260b7cab847459cbe2d9a38bca3117d9028602780a08e2b49c47c7849e8df733b42038d0a85f70bec5b98b7c8403396c80b4125824a08040b0434b89860d2a32dcc271a8118b6697858919d918960c891fa8c2b4fa4592460d971a161c5c1441f9eb649c420f45cf97564fda2d7c6c117d516b60438083053914c604c8e508a4b1b1c56d93428a472b6c7ad4519824a3d02277ccbf26191096366842527761bec8f586a9181236fa209c6e7024a0cec8da81608697104c2378f2a83ff163462c413f832a07fc04f813f0b4a257c97b8701136629142708271044e2d242a241ff827e1d5c30481ff0cbe08862a582c883ff0654013813f0eae0d2c648853112d21c0427084ad056e13bc28c85230442111c396872f21e6149490a9401191a156485d90b12172409c31581fe8a9717fc18e434b827e18240ca86c50b4a43ac08387010c8a0d2c04d8057137e480a298c13f25d20652292c2b70e5a1cbc393860728022e9c70a8525027a408a291c6c50b4a1aa4356827916d603e48118bf68a330e140fd82d689df17fca1186e3070a09e45b543858b4a0e12247c60727ed04fe09f848f080a065209fc48f004e28f409f85270d8a06542d28757040a041c8118df1037601dc244815b01c207845fb8a38827f065409f8dff091d10168a98d64827f009c202848f032a081417785c90d8a16940c787570c12088c34c90b520fa41547f980cd020e408c0dd8aad00ee04fc0ad93e70a324ac2202c48f032a1b142f490ea829705e41b8413f88b2428c09f814b080a10047d08f571ec1123e01386c5032a1d5c1af441b88de00d21c2d02301f20e120dcc7990371080e08383510406408c9ee933081f305e407c81ba87cf044c80f43d38ef62fe21ddce7310490e1627093f704f600d216bc28927ed0ade2d284712b0605f44e5925080174a5ca9e800a84a31c5c5fe420b8d7a10520cac60904161024013820b043618240ca82b705ee18945cf838507a60994adf827b07760f9c3a0875b0ef223d446384ef05ae094457343e78e6e2f945718a85141e2f645a086b505b2161487043bb8436009c0ca82b7070a0bdc3128b9f18d21dd41dd43858d8a258c2cb847122fa272c06042b784161d5c013821b07ce0e143cd90830e2a0ada1f3c0270c2a082c39b87cd07760f9c3a0875b11ea23fc422885f091e1ad420d88c0891f30cc57989a087cf009c30a87cd0776082c39b8be515c62a145ec86b505b216149da43bb8416009c5d8874107750e1601381950bfe082c10d86e101ca4e9c36a826522261d6c47a88fb108a1ec41f3848f169a2bac1c28c32891f211430a8c7b154a2fcc598918d06c638140b2957c87cf2f945d88ae3070b1ad47c642b7804e082c3ad88fb0f6223d442288c7043606542ff80e504ca1b8436a86150ef218348ff82b7070a2d34549858f1b550e1663d8af915462d8215bcbe517623e245a0419584161d5c10d80270d8a3dac1c2879b032a0bdc3c68bed056e0b5e5cf8850832b0e14013820b1ed61d6c479883b11ea086c30a82d7032a1f3462a83bb23ca1ad41f34195804e1d5c10583850f36086c8418194870b082c7b5875b11ea229c10d86c5091e0bdc4cd83850a464d9c13b939118ae4a249fb82270456059435685f108c643945bc86b51a124d6469145238436009c1058f6b091e0e143ad88f5118e18245cf877907a656fc13d825115ce13be2a58e4a891f086c013820b1ed61d6c47f885f11e620ec47a861505ae0e143e683bb07ce1ad48f2841b96be253c42a43e7966e34fcab38c32877731ec57c8aa518d21ad42c28988870b1b14528872d21fa4e2a16bc8c70e6e2f945f18a8517521ad4a7a918d0a460fd453e889f17b10656013861504163dac3ad88ff10be23d442288c704361cdc277877905ae0e143e68ad11656065463943858d8a248c52842d797c62d0450a8ae2856f4d9c13b892b25121ab415c848f104909464cd859d0aa6106c647420b84161d5c30489b90bfe365a105c21b004e1b1423b86090416094413f8513070a258c3718f5b08ce508c270846304ca035c30a83bb07ce14ec3af88f505ae211444788a713f2309412a90c1183227fc15b879287cf1d5c5ef8c2913f214c45208f6e8777185457c8aa518d231c45f98b3107ce433a1c2c0271ed61d6c47a88c7070a1e049ec8a32870b082c013821b04a2)))) (q (q (ReplayFast.packedGroup 6 0x41c0138195188632b46e58ab4962312dc551810f02923f1c09b8f75029a3824064855909ea1e0c800845d1356402c28386fd0e1e12c42829009201a3fdc25582a728563ebc974810b017523c601e80c909ea01bc3dc87bb0fc621944788011125a103257dc699125e402a551c10f15463dbc8034aa395462bec5884aa3a0122a8c57dd51928a1011e0238e0895471d5c803878320022bec7e385cb096e2a8c89d844920052bee0a281311c123dd422d84f9193d282e232892d88ee12c23c1c055125a400c5058afb200e2c8c80484f70f052c8e57d8a0b162317148e081e912b92bee08784b10922282c2ac9013096d282e4969003021e13d4505814d1c122beca4e842107c640142a784af03621e8c75d86d91603115c090900a95f7282c27a892d2006043c2a788e0946f05247e348e19c12125475d8483200a1b6422b900b09420f6c47084410c462482470ce0908ee015443587c711c209fc7984a0b89ea24b48019007134a3824258849509063aec3bf9004934b015403b4783993e11543c1492d80aa043c90f884701ba43e42fb8dfb23861d246468e5c908f24b402a8847243d24b602a8eb1243d211e1f089ea8feb04cc70447b782623f1a10dc12d04351e7680183d90f2749c4802478380ee38223bfc4550db11c4622a84fb0db356c481046a184fe0a0413e8ff48c2b05147e3460da1be3eba2dcc1930ab614363eb8fae8a0b14342828ebe8b0f04c47ba457d833a468ca5a441d838e0c660a08f7485f70a043528ff4856f291409b8f748507142c7ba41ff8e6e1ad4482417b86aa40c2033cfe10f3a019c15b8ee480cf3f84362806704fe1e742be82831dca11c40bd899318ce10740ff42839dca0c647f0802700ce11c42c38f5b05062f0417d8b4d108e232450a86148b0f0a0c89c83191fc2009c033878317820b54275c3830f6e2d3224ec78f25350c663bf8b0085f734ac2c38d04850730a42c38c1884b33bb450a4203934a2852033c0670f3a3f84306822d040507fe36c82170d41019e3bf8067198a156c0ff82fb280e183424e879d031e1e0c5e787410eb623d44798845107601d457d8383063243144d094c10fea568203ac17d04ee0a0a033c25900ce161c17d807514161e74306809f0da64efc841835f0456089c01a870109c1096630685b90efe04fa033c2fb0c1a16e43bf813f0f3a027c369857d00ea28dc49684eb06be3c749df8793073e08ac11380351b1211b438892a523da26cc033807704b124b603a82410f391986330890914c916e61168c66893b16e4116849d1a02161c693449d8f3a16e4a03809f00ea008449682f5277e1e4c3338d410ea208ac113849c925b16e403a879d048216e411687930cfe08e22dccb11125a08b42dc492d962219f44964b11825a08b409f8c6685f70bec306477f9b221e720bdc17b099e54d217dcee505f608b4633877f1622161c5924b11962a1dfe3bf8b110b0e3422588cd2d0eff1e747f0877f0cf22f0416c809f137e0fd44724b0197a2161c5ef41ffa7c207fc6254afb95f62ddc6054afb8b0e318a17dc78f05f615f4ae142fb8f3a4b6417d441d8136107424f47d183921f42579c59b2af528fe35c890b1f964382141c283147d03fe17b81791e8603fa56fc22d0d292b566ba959284df09bc14e4ad183062efa562c1831b3906e69e081b8958724ac9b482c704e52ae613e9422955b03249464555895a15524b1c963175527fe17b89fe954713dc2268fbf10de228c2a04a778ade11d2503c3d908f2204c82380928cb31cf432c8ea88bfb17f4ae2499d8ab616fa21fd2d1087e41b431590008ee3153c3b844ed821e122c276494f8f22435248ac6b91f59244627083fa920f0d5473848378e921a4a394c3551b251bbe1aa8e8a8c971d244a745d98bf61a4a2e9c7490a131a342e944f1869217fc3a8917723d614940298c1689d72f74637448b8e62457a151c75b0e7a32f212dd0571ffe41647189031007a0a8c2288257106d0006000806e82ff022436485f91ece096ca3c83e309621e542b28a87122a35140bf89ea84bb1ccc88c80e71975096e7b3805701120f8c2fc825d0916171492b825b0a121bba245c795150e030212dcf6728f21b242fc856527523d9c36485f90aca122c12d8f67011217e436486ab042e2fea12ecf6728f215bc24584eb04b71c047864259a022096412e825b1ff1096671282591c1513ae05f8f6700ae0f8c2fc86c90d56281c212c22d2831107e030808109421f5218ec37b1e0900362d193a9214a2ca42628a768017508c005827704f9002e0058523001a17fc3a88906801b1d442ff8a210dc6130425f841f0bfe47ac2988910801717fc18e8609027e17fc7ad86e3284608742758a210d82168c08a93bb084a454c0aa85d9001a1ca400584f0884b04542d188bb04561092275c5a31e4a449c32e87290c9613ac94b899c8dcb38dc71d855d1bbd19560968bb884fb09f42cf87951e1a245c10286548d4f111c22c42d7901e245a13ec4b104fa16943658217010e06c448b89cf0c8a412402b805327761c3424f89bf037e1c04353920303b20b5a13ec78f15461a3c8b4821704fa506c37286c10e252a8e48b8053009e29cc3c786c121d612c2528c6c514a12a7e9c8872f02d12a4e34286f691db1ce44764a838bfe173a53ec10914e708149a04a698212) (q (ReplayFast.packedGroup 6 0x31419b886f1cae064c88f88091f5e380c78487d7070e078c7ff4095809a015424d8ebb0072401c05d877f09ee175c80440558072401c02680bb0b92025480180612b4e3aec03d8055200a128406f80e31c124084061877f0f721efc27a84f709f620248048f750bc207a47e38a9b02de3ebc04293c70182242414f87d11ffd038e06f80952006015480284a1009a569c75d8039200e02ec2e48133028a3dd47e384fb018a0cdc64f8193266614742dd850c81bf025406ed0030072401c22a829080ab02548018039200e210470484550072210470483e30906022402695a71d7602548018055200e40843dc87bf0fc6202445180dd09a610a44f580d901b63dd47d784fb1db1037601c9007009a02ec2e495490a7a3dd427b80d9026240241e38faf02de3f1a04ac095007202ec7c78d93108e138c06e84ad2b0a2bea06ec05501763a1454684b2812b013404a80d5ab4e3aea04ac3e101b23dd406d8faf039a037c06e80cf0072401c05d85c90f4e046c3f3911f100e1efc0b78fc7028a3824810845f1226402a01cc0bb01aa038c01c900100aa139c1f08847243e527406e859d0d9e1c5422385f71bf500e60d480bb029a38240718ebb0072030c03d805b0b9217ac2f285db1f8e40240e581ad200a128c1ec847903663ebc04282b71d460ba443e88830f7a1f3c04a87da85d30ea4802804d08ca156c3eb81e31ffe0eac7fb92f705d50ade061803903663ebc04284790396016c403880510061ef43e39429012b483c8b68095053e0b3480580c105d23fda0d9c193140d06b605d80d50a9a49c20d4c0bb04da27ca071c0bb009a3d1c36887a281ab400c05d814d1c12176c80480d52002139c09b854d0aae3dd427f8c9f11c22c0206ac0bb0bd63f1c2ed9009029a3824064900308a200f403782b70f7101360d4900101c63aec0d98fc7035a3ebc0e280bb0b3e063c2e4804d1c1200f406481f7100e1ef4907806f2016116c9529007096612644f9404d81c63aec0d68faf009a063c05d814d200e04cc7ba80d5014a0f7c25940d581aa17242448499200a43f4804855d09f2128c2d841a981c63aec0d98fc7035a3ebc0e2804d031e02ec24a856d03520a464208e088353172406481f7101206a20e4d27f13e506a691084951cd60a445338ff71fea262484d40e388563ebc0d48fc705f63824071900100aa02ec0e4900709ce27cc30ac493087f187c21041c9810a030c0c785c9087e15b4801845520421eec3df87c7101207dca8381c920123ffc6ac88db0b0f3fd467d8ff68adb3e3c6c98e85036212ca21fc039018611dc249809321fa1f2c80488092a0d10ae0d4808b0176167c72641a981c640040c780bb03523ebc2c381cd0bc217ac804900723ba1f943f895530ab615741d0d0f320090cde0e388a109f6004440142fb81c626948004207a01a0a9c7fb40e381c6030c06286151c11038e05d80e3200e081c7ba814d0082063c2e48e090bd63f1c0e388a11b76201c40287bd0f8e483c049900b08ee12cca0e86a11fed081e21580e3840e3dd407187f5020b3ebc05d85c908b640843df880902de1eda071c2071eea03641fa818f017617240f081a91f8e038c801844d020a11e48028d450266382440a902120121ee43df90fd0ade21a440483a103ee09e434e80b11e2a10fc27a92cc820b010426d87f481c706a47e38085040e3dd406c8041031e02ec2e482fb08ee024c3e5880903ee072c0e490091ffe145c52b80e3066e24240828fe5264215b473242fb83523f1c020818f0176172432380930f8a1f2c430880903ee02c40e5900928ce573c80242078082063c05d85c9040e13d427d84f92006402417d81a91f8e228440287c7012611dc23c946720090bee7d780d5039a02ec020818f0b920bec04987c50f961fbc404816d1142156c9298fc685f711e43c942078176149c1038041031e18d443787cb05f6024c80184770c8f11e4802912701762a842594635831e02ec2e4911f10123b644508faf03523f1a17dc3d7089a01042e48fbf0872542c80480b1095240142f0900d1f8e36ec13f92fd05f63fda26dd02101864c22215c137200d0af614f80c080e73824039902114da471c75d401190d21f8c21c8011023506de0a28e08835f01ac0b04023a35e008a05dcaa3146e2a8c0a68e0911e21e0c800892d017611744d584b720161a342a7844881772a8c0d78027026e3dd4478854f193e02ec6418e39154d02ee3c1900109ea02ec1eb879c8177043c55184f5021605347048783200200f4064806f0f7621943dc8861035e149c03380ed081612e426d888d113206dc8019271200a0af47d780bb08563b9c25188228857400c27a8527201253449f28d8f0e764c9c31a879e857b21843f191ad10261d1ca6841b7954605347048783200200f4064806f0f7221844788a452012292c2ad8597212e264c80282bd08da3ebc670807d01aa08344c641af83de23c4551814d1c1203240d78b11036e12dc323842a962306bc3c1900115460534704803d031e23c475d88ad125a024c3e487bd241e408480589ab096e1a3425893b90b4a127a0d7c78320022a8c0a68e09007a063c0d781ad1d7624b404987c90f7a483ca7d900a91e32a8c29387832002043c2ac814909ea053409b8fc71c123dd4064803d162201bc47887b90fc642fc76c830f01da) (ReplayFast.packedGroup 6 0x5ae02e80391e4200fc04994fd02d60a7c2ee8ffe850300e479084f50a1e56d47ba41ad8bd606b47e34267891a3db404483e300c650e211fc1f1090600a410dc7071f8d07c60f883e3088a4ee4241925f0bfe0972104c07b00723c8406881d523664bc414f87e518221f1c4ee8fc683e3120c9388e89224d06be01c8f21032e034c3dc87bb0fde1f1c0d7816c83c700e47908faf032e382406190010fbe073e3839006835f00e47908197039e3ffc4be890f0b0d064e01c8f21033a00fc7ba80d1038e05bc27a81af0fc203cc0c9847713ba00943e2852910c2395484b81b79a7a400a0c9cf7502de071c01c8f2103de05748008479032600920aec4f51eea00e47c7815d200653c4a6341af80723c840ce80c50f92201c4ee88a108ee064a0b7c0391e4203440ce803f255a52d204ac47700723c8423184830912038c8008ebb0f921f2c3e3807b018a1f9c404816f1f5e02540a092711eea13d4a5a416f80723c8429380d302de193c7a98ed90631025601c8f21012a07942b7823f09ea142c0d4d4b51ee90256801806100723c8480489890396011c3e992f1053e3dd40f08d448053400c04a81a91c1253c425984b1201200a475d8045014a0f7c99e41a9812a400c01c8f2100d603240d487b90f7e21a440481af031e067475d94ed2b4e029c2b79001135640244c483d7148a10e47ba84f503c24cec9f38d4504ee3c520d7c4b1035b17242ed81f7039640220d4c0c900723c8401d806b200601bc4d5845707c636f48054095a00607bc01c8f211f5e034c0c881c5012a382401d80c90352201c40287bd0fe201bc0b680dd135506a60f79003012a382406480391e423ebc0e2819103ee064e2e484b0812b3ebc01c94f1096240242f280951d7601140dd80a281bf00e4790819101a6401c06f928b1c120516025900081c700e47908477091202ee4ee8eba8027351401c8f210fe649a40098ff712de0ae450f401380723c8406981c50fe605b42ad8d4501c2403405d8fff057e004c80183e927f217fc2234013838a01f403084a90025038615d82c71fee02ec7ff404b87c6012c6f140df80723c8406380c92a0e1f7c8049001265e43cc801855b08aa437a06ec55b21e5031e0f780390a4e057205dc0cd248100a625385c9011200e4790808b007e02ec7e385eb03b23044803829f09ee031c05581d703aa3ffc7ba82bf0052243c0708ff51fee0a0406e8091031e06141ac81391c12115400087b9103e21a495f91f681bb401c01c87c9238a3efc80083e321e6120c9d4831b1bc9031e803807b011200e406e80c3018e38247fb80e912de16cc80083e321e6120c9d4831b2379037627b84a700c21f5481291c50ab63efc8799000817701ec253806100723c840e580c5033a4a340fb829f100e35143f381e11eea13fc978409580723c8401f807b094e01842e480d303a2065c04a90070bd63f1c062816f1b764a34402827f053e1fc40b692690ab60d641338475131e3fd204ac0391e42034c25384f70b62156c879900100ab3efc7ce928a809b1574a3b404789ee13fc18c9006807b054c7044039807a011c7ba8055200200e480381331c12116c06e80e31f8d00f604a9003008e3dd406c803d222e111428a804d201600846b3404d808e3dd404a9003222e14541848912807b1eec43287b9012a400c0238f7500aa400401c9007009a0f541f683e907d6401409981311c12009c7e3805b08b6032406f900b007a1e8c259941d1d761bf47fb847905f240341538c3703e24d4a01ec0552002011c7ba80bb007204cc704803d200e116c23b84ad081a18248828afb020b1cac4a740df817600e402a801f008e3dd401680d90cbe449406f84ad0bfa2bea06fc0390176197c89280552002401c02680471eea025480183eb279e04cc704845b07d240141f687a309663aec981855508f2086c642404780aa400401c900701be116c02340df822e037c0238039035d037e05d80df0bc2402206fc0df1f5e00e480391dd223e1efc0db80e3809a02ec8108ebb0bda3d1c86e87a281bf017401c900701be402427c81d501c601343d581451c1202ec104855b03b21724608829f00a6498487f8ebb00f6408406187b92852409480284ab0d3a4032071c039022e251a06fc1170072251c2f080ba81bb00f48ce4095809a02ec04a80dd1d763d1c256822d14662bea06ec039200e0154800844d085a013405d85c901ba3dd427d8c9f0a3a16dc2dd85e10fae3f1c06f8fae81bb025405d80550116167406e86c5093d025601c900700aa4004226804d0f463aec04a900508f2038c7ba81331c120be4810877f0f7213dc43081312012425c7e381e90b71038e04a9005094201343d18ebb00aa400423c804107ae00e4803844d0176172427d92d1235221ac437855b10ca447c451840d1db215047d7819501b61f5c373818a812b01343d18ebb085a00e480380bb0b9203747ba84fb012a26242f08fc701be565c7d740dfa2de05ba06ec039200e0154800844d009a04cc70490210f7221a47df90092a0a041204ac04d0f463aec01c900700aa400422684fb25a221cc3e190212376382202ac0bb00aa164c06f900301ba02541d040dd81ba037e05d80550b3a13a41f0949c812b013402a849b1d7602ec2c98039200e172425083db012a38240998f75028a13ec7e38439038e))) (q (ReplayFast.packedGroup 6 0x1bc70481411eea12c425b86cb08ee3aec24f819d03261694494816a815f21ec0009005096211dc4ce8464807b02548018001200a00e479084f50a16542c01e8f74812b00e4014403f907e16fa014c5070bb612c425b911727ca16fc2cb8f190ab20016346849c8003004c00080af2b1e4022000c0051d7600047e380391e42067401f90010086004c0148477012a38244d584da815f00047e381cb000a3aec01c8f21018a004c93884f50a1e0a047ba87e50afa1f1c2e480e3096102ae02e809380b63dd402ac1411c1100162448004807b4484a5a400580023f1c00980291b5a49c2000c01300023aec24487068003004c0a9800509ea022c03d803f2002004c01c8f211c12030c01e81971f5e00041f485070a1e30448048f75053e0a0406881d5223e46cc3df84ab241e40343b3900a8003382427a803f2002004c01c8f21200626ac00087b910d21f8c96880b113124bc4141403d9c12030c01c8f21007e400402180130bd600f44d5892d09b500f600280391e4200fc800804300261c1c28384772012024c9a58280800b00fc0098153000a49c44d540058072004c01f8f21000a3ebc0cb81531c12400402184db08ee078a002c07b002600e4790813d1eea0344002900903aa304414f92712006262427f803d2365012e1fb84ff0fda21cc968403f847e004e01c803f1d7602ac02280550026400424682ba802702bc0c7805507d2012c7d780132012074401c8f2101a600fc75d900725161f743f7816d0ab64c3a057c03f1d7602ac02283dc80ab00fc75d80ab008a0f740099009200e400c01c8f2100963ebc069803f1d76063c02a8267200102ae0099009007e3aec2318e0905f6032c7fb8489187d004e01f8ebb091200e4790804b1f5e034c01f8ebb200e03748008013014e0294abc818f003e382494587df08ea1f74055855b2565004e01f8ebb009e037480080af00723c840258faf01a600fc75d90070146063c94587dd00263f1c0da80de802700e4790900700963ebc069928b0fc2004c0f480c681bf1b1c0c792571f5e022401c81bb137a0c840ef85e304e23fd49758fff11de0f0435583c318420abc075839e81bb00fc1338eba815f00e49af404b807e3aec23184890096402406e8569015e063c99e80a71c120bec06580c91fee3f1c36383c921fe370a057c0dd0ae200fc75d804b2012122480380af1c1e076499e95a71f8e382440a9000815f00fc75d84891a8a3ad406e803f1d76012c8048489200e022423181ab231e3f1c0e580af01be382406482fa81bf0a7c0229579006a09fc138820d23d63fd4135913101c102be2e580391e420f541f183e92002400c26b844d09ee02ba06ec03f1d76012c8048489200e00e479094ed28f6449c23a81ab2002400c1ea8fc709ae113441c404b891215bc0f28a77003e029436390fd0b8500fe80380391e42022c01f80dd1f8e03140ce804b2012037c7d7856f21e6400426b80e71eea3d5c2e48da681cf54149a08da681bf03747e3804b201200e4790819d200e034c0e280c703d2004c3f0928b01be400440290f30fe229d2009c80700250376803808900723c840738e09018603d48018455204205147d781970fbe06bc06e9000828b039c704900701ea400c22a90210f7e228c3dd88650f7221a4231838b201200e4790856f21e6494c80084f509ae0f5ca4189a30a7e103c25486630cb103d623180e707164024704900701ea3ebc2f08da681eb030c01c8f21032e1f7c0f8900081cf401c01c8f2101ea0fa4420900109ae445c87a8319056e04e427a8f7501ce3ebc4eb92911db1039e2ff808903b2304407385cf04f2516a073d3b924e20224017801b01ce1eca07ac039028a400c80381391eea113480183d700723c8426b81ef007e35ac6b680d109f607dc0d09483016203d20d0c4d7007e21ac4378865232e228c205928b0a7a162423d81a10ba107dea8991211f7d012e231838b00723c8401f9007018a072c0ce85cb258e07dc23b804b100e40048e28fbf0632400a15bc0391e42401c18c84832002135c243847707d211149dc9271098e0cdc80491b7056e12dc2e490ff2b563f1a1c5ce0901860bea15bd00900723c84803900109ae53bc256913b1e3e290c75e813f192e33f422d85cb056e382219bc55b00723c8428b856f1eea3ebc0e68efa8633449c2598aa1096100f6061803c85f70bec802430980723c840ed81e10c1a3f1a17dd0071c120bec25880391e4200ec23b8489090a120c2438ebb2002116c03784db0f72063c0ce8197109a1f8c7e38faf2a2630446e18f75053e0ea4a7c933b1ffe0d640eb838a85f7401c01c8f211c1200ec2e482fb08ee12242419563095a3aec800845b09ae01bc26d8cc11bc21eec3df819d03421ae45ff8865114630e4208854305aa19d447542fb9c1200e418490f327520bec23543098b92401c01c8f210076400422d84d700de1ee43df886911463efc29e900309ea49c217dc1ad0d82159430c842085f356c403741ad9c1218740d687950e0a0bac3c641ad8c3a015c01c81ad0842460c94b877b1cea2bea0d6c46b0c3a00e479084770922125475d81ad031e06740cb8fc71f5e44240ec935f265506b606180391e4200ec04987cb101206b457d86932246213a175c4910962166c21042e9a5563eba15dc3e31b9a449a15bc1391f8d) (q (ReplayFast.packedGroup 6 0x3c84ad381ab1f5e07340128ff71082382401d80cb039e115427d806f00221ee2012d5a700a249fc98c4023812a01b40119001007a072c000900500723c8403080471d76031423c89dd004a1f243e285ab0fce017ca5a8092808f02540368023007a072c000900500723c8402d9003015e107c05d87e7008d016e02d84d3012a01b40009005007a128c0e58081015a143c1408f75223e017405880b4817701b401c8f2100464004021803d0396000480280af083e47143de80ce80c3016c269809500da0004802802320020f6401c8f21008600f425181cb01763aec0639003015e107c03091c50f7a21ec23283fd019f01bca8580d51c11031e0009005094600e479080ad09ea143c1408f750fca35bc43d85c9141502ee1ec847913ba411c23240ada22e007c05280a3092e02aa051c0a5096212cc85580a2814b126413680a4815727cc3c684b70f1e1562030c06d0002401401e84a30396020403080af0fa5016e01c8f2100464004021803d0002401402d8faf01a606442ae80ad01e5016e04a8023200200f40e58001200a00e479080ab0b92009475d805b019203347048ff7008a072202dc0ab012a02ec7ba814100b5009623c802480b702542f285c900da00e479080232002010c0009005007a128c0e585a90102382402d8aad0faa063c3de8e1300de4ccc2b989ab099a445a05dc095015617942f485c900da00e479080232002010c0009005007a128c0e5808101a23d5c06391b3031e3aec27a84ff2006445c00f8956815702ac25b40479356050402381a88157008c8008001200a00e479080ab03c212c47ba80d1018e3aec05880391e42034402e847700da0004802802320020f6401e84a3039602048d987d309ea13fc43d900308ca445c2d58cc919fd02ae04a806d00723c84011900100860004802803d0946072c04080df019e02ac75d80b10176382402d87d50f7a1f9c037920f1356402c140844901bb1a342ac40bb815602ea058c0c91c1902ae04a806d004640040009005007a128c0e5808100723c840628479015602c2067d0010002401401c8f21151e06640c382db0036033c05180dc81bf037c0c7806d00723c84011900100860004802803d0946072c0408e0900b6032407b87d481bf059404a8001200a246c75d8141032502b64b28fa880db01b427a80ad1c1206dc06ac047007902b6035806d09ea008c8008001015a11744d5900b0892015431d8007096502b6011806b00da13d414f8039200200f40f780ad2006445c01680c101be0562056c0391e42010c056806f0f720a7c0009005094610b499f8a450c463dd406a8ff701c61c0c37540e3a01a0e4c36b900b00aa330206fc001200a0784a8f830880db02b401c8f21004640040218001200a01b47ba91bb1c12037c071900313560be2071c29f0a1e445c2248c9f005a1174986900b1ffe18ec159900c81bf07bc01c816281ab0a9415082a71ffe3fd48068087259101b601c8f21296a01b4704816f017501b688f87bf0fce201c056829f00723c840119001007a072c036920f2016015425b85c903f20ea4167920b1fed015638786fd040d008e0f78039004621040ac402380aa03540009005007a128c0e580811082382402d80c900463ebc04281e101be402c07590070122039c801855b07b6384c0718aad083e17242d591c50882188c490876512d212bc952868f0dfd03ae02d8001200a00f425181cb0102172c15e8aac81cf01544208e0901be402c0118faf0192016c06a8001200a00f425181cb0102024480180eb086e039c55687d30fb2172443d88b5212e11dc25786ed0dfa1b7c80640eb9082008c7d780e7000240144208e090192016c01e84a3039602043ed88b70b69039e0f080e3810a0af206fc45f08ae401c80180918a1e3e3a011ce09019200e4790803b00b603540009005007a128c0e580810aba47d47d487e90fde1f2c05a8803053e07d41d482cf1fee0b9c011827f01223aea02ac0df200e039c7d7808501c6078402a8001200a00f401c8f2100b600ec064806f0f720af402f40e3807a00e47908f7501d6382401d80c900de1ee43f18a4501c503ae07380df200e07bc000900503263aecad3849502ba327c2a4854d0a9e10840d884ae81cf037c803803d0002401401c8f2101a6157486f8fa91c121fcc3f381411eea0fdc071d4b52006038627a8f8e81bf035401e81cb00723c842e58291007646748e88db281ab00e4790818f033a035206ecebb018f11e46d840b1ab5a1f4a01ec03d012b07bc01c8210807b00f48048001200a025480184a100c2020401c8f210bb612c425b8477016240044d5844f083a402c38786fd1fee403406682a70fa61f1c4ee80bb92363aea058d0090bb612c425b86cb08ee00f40009005012a400c250852700723c8424884951d7603140ce89dd0f921f843f380b1083a05040128f75032652d427e816b1402275a058ce0908ae4a94805403da01200e4790803d0162382401d80c900de1eec3e385db096211dc24a80ba8163210401ec03d015f03140648e0d1d7500f60009005012a400c25083db007a40042ed80af100a1f943dd80391e42010c030808100de382420e87d3053e05047ba80d1023202c404180c10bba07947ff8faf070e473a058c03d00723c8480080430002401404a900309420f6c2ed80af0f76) (ReplayFast.packedGroup 6 0x1afc3d440a3815232245b68ab51886023c1688d4f11f1001e00380998bca1c22003c7952776025434780130f2a3b2400385f90892167c2c9859b004e026418d8d95287e51e423a9263015e0e9c056827901620bd451c80a306560e5a058c755130e49b462f83f0815f0afc34780130f2a3b240038eb1084a24241b28755147102b6a1f868f15be50644db8e13021a1d54051c3470675026637e809580261b243ca8eb10bf218845438ec9000e1c242cf85930b3617942f39479084602548dd80990616056c277822d136e0f3204cc6c90bf2188489593991cd2062c0b4810d068e0d543aa409580261b242fc86210e12166c663912b2732164c734879528f217942cf8a871d92001c3b980951c26062c5d08169021a1d54156833a812b1e5436480130e1217942eb85e70e263ac421e80950a3207b204ac79500261b242fc86210e1217943b9859b0846179c76480070eaa443c420816280271c3c00986c90bf218843ca93d10ac9004e3818d94800f46ec0518795012a08b42fc8eb112e6009c54c92f3073e05fc30e854d000e49b41d38b04800f026436490ab014608b405385f91d6225cc3ca80950fd64bcc0138a99073e05fc30e82291b4a153408e801306162a8438484750062062c2f380ad130e001a056c3a712662ada009c39f269a261c00980a5996a38c2051c02705ee08a475885f9045e0d844b980a3014a02bc4db8371057e02b2057c0a3014a1b243ca878d0b2642ac709854d0a3a449c37e8d94815b0c442a6851d0dfa0e3a051c2291d620bdc2fc822f06c225cc3648621014643e44db8f9313e62ed2052c6c90f2a43ea051c6c90f2a1e342c990ab1c2617e42cd8621225643e40c381e513e6147204cc68f295102569c38ec88127417c7de8fe3205e40f44988ee0812315443ca8597132611c404889cb05110246365859708e22e3c4a586ad030210f2039cc7d1a5e07cc569406f9756538a036c57121a5018611d800080bf1d347ca405d90aa2cb202dc38126ce393a02ac4090ebd014639e88d10c5d0136915862b29c221c2025c78f28a1011e14c89fe808b026414e403da98638fa01cc2d90cf21ad40cd881710ae097ca938854805328240004023aad6417a008cce10619001e1e29142800346ec704801100463f1c0009005010200e47908007200200a427a803d2012128c022845d08b6402c803850f0bd63dd425b80d103aa015438791b301963fda022c03d201200a401c8f212376382401d801100463f1c0228281223e1efc94f902101963aec2f587071fee126425b93190e1e01ca022c0072002008c7e38001200a011423b84791d7612c423b82051d6901160148039000e3c84800900709ae46ec0af81231c3a0004802803d2012128c1ec8e090076008c7e3840b10c6219c43087c308ca204c810855b1f5e08dc75d403d805246ec00880390a2e141c0af402980463f1c01e80292012077c8b2403d8022445c1f58449000e40048dd8e0900463f1c01c845d08b6402c80385eb0e0e12dc16d80dc8053004488b801f00723c848dd8e090076008c7e38029253e40840658ebb1fee4c740529319068601ca014c001200a128c0148011222e00c4003900107b2008c7e387b910c21194409855b1f5e07640c382051dcd00a60089117003e001c8008001200a11dc23c80a31d75001e00880e1000e46ec01481ad096100a60088f8f000e00e423b80291eea024401e9172805300440288ebb000240140038269201a1294014804b201100a68dd8e09018600e4790803b03aa08249788faf0fca065cad24007a376382400880231f8e000480280391e42402c7c790f9008a3dd40288ebb0186001c22f900700521c1c80484770946075414082090fca3ebc3f8804c800f00e479080d1201600848dd8e0900463f1c00090210f721f8c08d95a303aa3ffc80488ef000e011a028c49500a2028a022c01121f2402c01083e100723c848dd8e090076008c7e38001200a02040ed932f248a402414f84a300b63ffc0eb804501d23fdc53680cb1971016e8058021259201162ff8f70807b53bc012c9d5096100460118fc7002204e40118fc70022400c704802508aa04f4803402580723c8401d803d031e0094000900520060f6c0118fc70db220cc75d919703560ba201ec02500463f1c0088001200a400c1ed80391e4204e4704813d0076401c3bf84551d7620ccad38865200253cc23b8eb4804b008c7e3801103b6400c27a8025200e13dc80485c52006009480384f72012008c2f08fc6804b008c7e3813d002346ec7ba90030002401401c8f211c1200ec0128011007a542a008c04500723c8470480111eea0344000900520060f6c25084572016012c80483f714461f92025c0231f8e011ca739108804b3dd480184f509fe13ec8048025200d011601c8f211c123dd40688001200a400c25080231f8e01148004025804629347e3401180723c847ba80d10002401480184a100463f1c23b8025200211e475d80111c1201164d5804b2012077c2f094c900864b4401ec86f10e6447c3e189ad25e1004601c8f2101a2000480284a100463f1c022933d047a054c0c78faf200e073422684fb251600443ee40259eea11dc80180251d7600f414840478bc212c201ec001200a00f43889006807b008c10d40259eea11dc0009005200612840118fc70072))))) (q (q (q (ReplayFast.packedGroup 6 0x15636781b106bd002e3048757004e065409f80d70b46037435d800b13c207e490a83f52a7a4a5c0e982390cf601542c4853b04221d7a02ac6090eae009c00580d7032a04fc01289e103f2485494b953d03a608e433d80dd0d760fd45e982210eb5002e06e86bb00aa009c0ca80d704362d6459f8b650e8219ec1ff875b042623ec5c487b100162e2c37b82d90359086e06e8055032a035c10d91532225086e0ca8b6f0b121aec2d1867b07fe14ec3ad821191ea23f444288bf090248ec04581ef1fd1037602a813f16f6065406b813f004e18243ab89e103f24854a9e929703a6037411c41d3997609dc363824d153e2bd435640dd832a035c06e8f0f0a6103760ca80d7004e04fc304802513c207e490a81d30a764a5ca9e86c7168e2fdc35486af0daa0994108895518a6037460789f91795037606b81950b4626f4013875701b908466248c0713f22f1a0fcc72d098a130426181f91cf214c401a41d381ae19ec09f802517a61d6c47d88d519a62f240e98e7d1611074e013819501ae04fc3ab85a3137a336c06ec00b0f35035e09f80dd19be04fc06e8cff2052019c02a86090d763a940bf80d716c905fe33d817e81af088c655846701ad037606e81d306b608d20e9c13f1916037429b867b10ee10043af871f11ea231c30840dd81ba04fc0ca802700aa074c63f8bc5043608443da8b06843714ec09f8bc5219a23fc42f88f3107623ec3d888f5108a1d0433d8b71199608dc66686b504361bc43748c04846f119ca118c1b1809074e0e9867b046d074e02a86090446035c5b181d308ce325211bc6bb0a760ffc3af822191ea231c10f40dd80ce04fc01380550eae32741108237188e2d545d68c390d762fd436387410cf6084c3ae8c5b11ea23ec44280dd08fa137462e4237827e009c62980270c121aec5fa8235042619ec11180d716a2119c6204221804e1d5c64e8067027e312c7308cff187a1aec33d8df884370dd486294c11bfa237a108cb71031630120e9c6bb1da1067e17b8a0483170bdc56140558316039c02a418b80aa04fc108819f0d7a09fc3048ed1159e1d4400b8b9f0caa36bc62a40558422086c1088221031608dc673858900aa08f447a879718ee0dec0e98e1b015108f648e91531a2908de108800b00ab084435e8609081201541fa8e1f0ebe1d6c29391671b22444a02ac6090812084408a818b0b461af413f89d112322a3c29383cf1e760154a27816511ea0dec01388a718d247ec632418b8442084466f8d2b001634b459282d3031632ba110c6bd1da1086e75581948423009c3ab8f6f042204b43af821b06f6311447a80670d7a27a4630421b825a0882108c27f032a084455c821a8423009c108813f046e0dec638802718a619d411a8c60846f19d4110c0670d7a2ee210dc02700ce1af409f821b1da2265c5dc421b8d7a0dec768860918d6316c62689ed0469084601380670d7a09fc59b867d027e2ee41bd90cb18da08d4627419f831e0654096837f0d7a09fc3048bb900ce005c1bf86bd032a04b45dc858b0b0a019c76889cf033e1d6c39d8daf076d067e2c580670d7a23d447f88c710be183c2f8821b033e2a741088c6a833f067c8f8421b80ce090c59082119e1e2502105c20b032a1aec096821104360dfc406421b84162b2c35d81950b122e7c32a4211841629e40ca812d0d76164432a8853046a3aac45e420b97262cb46948c75159a07cc16891f10413414c43c42078c5241c2012c10f0049080e57e94a30a4107e601986c70c0e09d40fa41f78112106a0fac4750d5d07c626583010ca20b7a0f6c0210106021c0428329288625c20f4c5f30cce082a0f1cd4b1a31076e74984fb1de1075e26390d283ab1874a0841d18bfe497c352865c839f4a9422c40ad815a224a0e6c6fd0dd5072e34c86950dc60aaa0e4c15b092a29f20d9cd7121dd010602081b2838b2c1466082d31f8906deadf941a809b0ac402641b5804e561a0d7c7af217906b65788ad88357059c42141359f4241f409a8f6083534edc41b894e833f0dec35e8829033e066a0d0c73724f9067631293aa833304b43ad41978cce0b44101419384b233da0c5c6b50cee0ffc472417f8a7237e2095c327025505ee17a836b136e4d7c10b943f0306014c21d416f81221b6a0b6c0b9197d05ae51085ae825f1644097412386f6048a0b1c6bf1575057e6c8840482bb0c3c09f415b8b4629a20acc95b00cd054e0438e46828b1ddc5f841418a7215aa09ec739126d04e635b86f6825f1afc43f41238d724dc208dc5ff0d35046602b8f30821b266c53240f78f22364c00dc55721ae17bc54d807712ba006c0f4812e81eb153c82d40f386aa2312075c221125d03a61168cb681cf364409f40e187be03841de40e385ee570c56180e1a6ce333c49540df873e05ea06ec6b70f62221c465956107fe17c473640d582ce30a2069c6890a95033e177905081971d6c47a88fb10521ec4063c8d9048a3e22061c2e104dd02ee23886c5152a165c8c9822f072a30bc3198ac50af1019603289a6816b266c5388afe80c3282403040b19c461da471740af86aa13b2056c4011b81028e00384b2812b1a3c0d840078f2a26e411780068027028c581400780ee001c58280950f2a004c364868f1d92001c855822d004e1a7c053865f01462dbc55b82a311ee1cd40548c8b0b22) (q (ReplayFast.packedGroup 6 0x1b1409d8ac72392019c0a1837522d230920a1cd23163e0b6435a8737276904ee6918b1f05b21ad439b8609031e163c1aa8eb3184a05145ec90d712063472091c3551d6504166918b1f0cf20b6466b840702071ad447240798d7207ccade807881ff35cc0d940818a2a194203fc293122d01f67bd8143204d01ee282863e80f3215c43640758e724b02031c37f03d101862c08a3e8013002403088f500c6066439e8a530e7e04b43af8079143a3aac5068537071a28ea031c96b00c223d400489a90e821d6c34389ee80c303fc040807d00c220a43fd817700f601fc031807502ee26049b1891e80c70d5c8a9806281ff0204030882902ee01ec03f859b0e1203fc091898481ff05dc03d807f1306271459b408180fa09dc17b8dc500c208ac9b38079044e04149af80810b4609cc07f89bd058e05441e9408180fa0184113810526be01e417b822b0ef64e449b38009045a09dc36387fb118e04ec018818301021ccc2ff8a530422198c00480790456089c3bd87330bfe294c39e85f1020502063938325010207d209dc10526be09dc17b8dc504564e449b386c700f21c641e98187058e0544a5c410585ee01e408a82f101f901f603089c1108a05dc03e89a10319040e115800900f2089c30881470ef60f4c1fa89fd02060b6a040c177001201e409f893904924d8c5174061941a018408288a700fa02049ac89fd145205dc1d480090eae01e4113822b21063624a9a938b03ca04ec3cd8a310b8904ee2ef938a820b229c03c807d010204142fc813b26b205a44bc897f0dc203941609419012202ec44f4169905205dc03d807f00eb0dec03a8284827720a40bb807b00fe25ec1bd828505a22542082ca47105205dc03d8985136225aa030c061042220a44c2817700f601fc1bd8d8a80c322140308a0c80c7002403e8a2914763f4c50e4061810201ec35d93a280371d448e18adb0069002601389d3003626144b5813b05a20df403d807f050a20bc3ff936302d2297c004835500c6296c002806114a5018e03d8995133e001c9db8005020a2662004c2d114be0d5400d80270dda0bbc031808100f63b34004903682d304ec1be801b14be018c013807900fa01ec03f874d02d21bb416a812305de20b442d83af07020d2417a8fb3067e0cf499d817b1c2505a609d837d14be018c03d807f02d22cdc1688285105e1ffc86b893c82d3297c3a6813b06fa01ec03f834905ea4f3475c87a114a6197c0b486bd0be63fec307416980f601fc4ac82d1050a20ac416881910b6097ca9383ae8277018c4a1410594a6197c2f986408037006c52f8063004e01f4040807b027628a44a189d3147616141be8169141a4d644578801034e03b41aa810522bd05a652f813b14761e440318943004e274c1be801b1452161403e808100f6166c1018a1d097a158c45288af03de20040d380ed02d104ee0318943004e04ec1be89d28277006c52f802700fa020403d8a2913a607cc45284bb097a283450e80e38e9602ba00dca5f00c6009c03c801b128627044e9837d027628ec9b181f301c61ffc4d4885d0e9a0d241d8838102f6285a09dca5f0f22164c4de40e392d6009c4e9830f00c6250c1be801b1382297c9b181f30ffe2174a4f80e314b5006e031894314be06b400d859514761e444de401b835a05dc1ba8a5f00fa01ec51d8a0d0f22164c09d858f039e21243ff81a503de0d5400d41cf94be05dc03e89a121ae26a20d6c17706ea297c03e807b00fe162c9b181f326c21ff43fc87ff1122472c42e83630e46063450689a906d225ac3c7949f14b5063675589a882ef009c4e941738e6e375a0b4c59b0aa62bcca4895a721e617bc6c78cd880c7297c01381ad22d2018c6c889c1130a274c5db807d13520e0caa0884510ae33dc4b5407585a225aa031c4b10436020403d8173203245a452d822d00ea3bdc6ad806303d6453c4e989c11452291c033837502d207fa0b9c17300f6086c03f80751d963a646a6916900c607ac51d89d3138228a40e983750afe05a41169019148e07fc52d417380ea018c10d807b0d4a05cc3a5874d0e92294ca9b90c303d6073a0b9d16900c605cc9bf817727e61bd488e4177a2d2086c03e807b1d3a274c4e0838313520d2474d41738d4a086c03c91eb02ee16942708173169206fa0b9c4e123d6086c03c81d902e62aac219417780ea45a4031821b00f6498c8939479141e05dc0c681d3143a07ac0ed8a3b13ea07e445c85cc82ef01d48b48063043601f403d8ea718563a7c0bb81eb943a28ec2d58a2882ef01f403d914f03d6477c74e8a97104d01d610d807503ca077c66c8f3d037901d62e1806380ea0884369821b00c605dc4af808100f601fc23889bf1b223b1c771821d283621049368ec11da6095c6cd40638b3201e40df8cd908da018a110c5992b8612d2031c30b00c5086e04f93170f1e1b34740952b00ce01f4040807b145227f450693591156221c10d847f080e084210dc6bb042308b452341f9945205a68e5913f00fa020403f85631382274c39191d68237046c0b441d3831a449c3a58315141d06b656481ac839f3b0c77f862b1de106b601391c90d8a155c8e486b312a606b421f81d32af2167c259913b039e4d2400f844683a7041c53941ad80f601fc05489c712ea2c144ed89d906f60b4441e88ec81bb0bfc06bc13722ed) (ReplayFast.packedGroup 6 0x29b204cc2ef038a40f2018c02d00624cd464f800300be0d1c7558099237641f4646812508922a8483a85c709ee41fa04cc34705ea0c3407d8eab0006017c6c8802d160a02a40138021025a0b246218c97045a367439c89228063000c02f8d91068e00b458280a905ea009c3a8830d1d56014c07d8031004204b43e08c43192e1ce404c88f91912367441089cf07123d4204cc0210a460fea018c0310103089c6c18f5a8063000c1a3907d05ea0c3407d80531d561d4402f87791336045c3e08c8d000e20844e78f50800702643d08347004e00c4051821501020bd41868eab00a603ec09b833f065a00440018d871e3e156441086cd13e50266018809901470d1c17a8d5e81330d1c040824b042a00c46c882f5004e0c34755805301f604dc19f832d00220414001809908d2497474b40999b2200b41918cc1068e2c1417a802714ba3d9c65b803918890206018834701b900c6018834705ea0c343a8874d0ea61c9c1a3802d160a009c0a6810f026e29b42ac833b057202641778297124900c601687510e9a1c9c6c8834705ea009ca1d943f066a50d49b280bf061a4f1c0b58b051982466481e832905b22fa2016c347010200c401691bb072e4ecc05580a2822f0bd41c49335042a00448278c80815704dc07d810f00a60bd405c9179096e399c19893350ab1028e09b810f00a6009c051832d0bba12dc19892070ab2277c10a87f681470cec919943481034ecc018802d23760e5c2f290d700a627cc0518007254a1b3437c80811042195c16440a3a1ae03ec018802d23760e5c09b89f3004e02ac919832d022e186c05141178d3224bc04040aba37600c401681470d2e0202049c695000e1a5a040d06b14f641d2018c081068e00c408b802d05ea015c91893b301da043c09b92c30e9a1d4434a82c901550206018834705ea492c0188129068e045c01682f5004e024c0408417237e1d3419c8001061a03b409b8921015604b40a38d41191a081a055d0751c7a115409a4081804e0204018409385ea1d448df8081868e08b417a830d14fe04c430e8085010e020c010832d27be024a018c2f5004e0d1c6c880810ea61d343a8803102a20cb419a91bb061a3aac49080fb2b4e028c210872505d6124c0a280ab017e104a051cd9d014612c20a8c347067600c404087510e9a1d4c6c882f5004e0c347558921286a46eca1d80bf278e569c0a891070c2a43fa0a8c347067650fc0b080930ab2051e09681471a8100c60408751068e0bd40188151048e0cea0a8c39b07320bd44fd4031806600c2040c34705ea009c9088341065a46fc10a8d56806300bc00e899b068e452c4f58426805b02041f683eb003e00c4016803305ea361c733844881030d1c04041478cd619cc1648007166d0516013826d12bd050e1b085f7046102060a1893f088e445c0408027065a242417a8649049619446d18e49056a25720a1c93f088e445c0408027065a07c417a8ecf0a2a359c0138db881030bd49cd80810679004639786010021011e023839e824706dc9b24105842a014c6d440af815e043c9e240e785ee372410b836081c707cc91b40ad994e041468f80ad004e31a40738cf901c63aac5ec40e3820a347c58f80ad1a4a1a1c071875f11ea231c187874102ba002c0ca8cd70a8e429c67c8b1d170d04160568d25020a1d041878b1f0d0e038c3af88fb1036009c1168c69170e30740658d2101a6348a082c1051a422f6458f80ad1a4a1a1c071875f11fe217c479889911f6206c47a8829004e08b46348b8705a2562412f838104660e241a38d911a1a0cec5638437022e21e42818cd7083233e2082cbd9020a1a246918b1f015a3494071822d1e362e1a082c347015a34940138c69163e1a1c0718a2b20fa08b417a822f025608a45c38f730ef60b442ac903d000e0bba056c0ad0e9214240828557096d04160568749020a0d544a74105815a44ec25b40ad824602b4349810502862f62082cd1f069a31a408286ef19f102b60918d1f1a422c7c3c7814317b2435c4a48b3500ce343467c80ad1be9050e58f8d2104760c3c09d41239a422c7c0918d230f1e1b243478a551d8a284c5ec8d0d10a22e5a091cb1f1a42048c68e90d70285048e2e486ed096d038e0718d250a7214ec2998cf91a3a2cbc68640e3963e149c515802718d2048c5ec81451a3e041467c80e31a1a051c691913b1a4239f411d88d3032e231c5c3919b19ae0d5436e4147828a347c0718d0d0a5e347437683550351038e0138c69020a038c67c4145828a33e429a852b1a3a1ca4686414581c634342978d1d0f22166c361878c8247149c51590d70e9a0d3c68e876f0a6a14bc3c48cf9044a3432073c12301cd0416091810501cf34940738cd70d76101c0bf8ca6820b329c0828b1f0246100433f8145028e224c46586110be6174c69041479bea153c68641458f1e44ec8ba8d2102872f6411d813b86aa00a2073c105027e04b40738ac70276144c68e413b8a6e1d7c47e88bf0ba9048e08284d300ce12b4777410589a60414692812315ce039c77741239a46041469286750d6a04ec66b8123158e0df45dc413b9a462c7c16c81051a4a19d435a8235080e0edc1e882131c420dd41bd8d210daa3094a718b86824704140738d24820b182408287cd024645a456341238f9a063c09141059a462c7c33c810509a6))) (q (ReplayFast.packedGroup 6 0x32dc042822d036a33045b781c500f20d546b840df83e6037c2c58b0500721d2405480fd020b527c42f817281bb037403340fd8a12330207bc0e3197903a639b86bd0639037e1be80de81c7188c0098b05178608ec009813b0071037e0138c4481b300e400980d881bb02bc01c40d9904e037a043c909297900e60438039004e004c622837b06ea2dbc06bc18b1805021e01c8cc3004e004c34f819501d100e666180870072004c1114039810e330c3608013007102ae084854481470db4531836a811b24541228d1a810f009c6228cc3160a08b400980871982001c0d880030d1202645b74003845a004c013854b0005021e5828683045a004c5b78bc30e82032a03ed3a70e2d00e665b8039001501460438089260d005629c801480771dd42b040378eea1614460402d9a9205546a94003800e02140d88003141200b401d803700fa000c0558b8d172a2d0453c89b5047607cc0aa8fcc806f00ec0018007010a1b2401b8789005a014450481b1011a02ac8138b9504762d02046c00700fb0dec04c4051845e08a475885271ede521c07e8ea0807700dc3c48007160a00ec29d85330a722c5c7138cfe80772ccc582802d00063d9c1fa85f9000e02140d8917b11ea23f444788bf164a29ac57181f3157e37ac5868aeb07ca0244935402d80063d9c87c8a09000e000c57c8b6118ee31c46228bb10ce23bcc4da823b0a762e5c6da88fb06163ca48138435103601f40aa825f01a23f34166802c806f001c00186c9142617e45438f6721f2210401b86d5011a3dac0518af918ee31c46228bb10ce23bcc4da823b0a762e5c6da88f30616014470b8f29086220ec03e87210bea00ec0688008815719c43438b68814702347b38007010a06c436480a3160a2ccc5928a6b0a7645ec47e88bf0f1a2afc2488b0c814702140d88b9f011a17e45438eb100061b24509800701322dbc5ca8b4114f22e3433989b504761ed40f983071f9a2d3ca1881d9018102667b582d101323bcc04988ff150a038c5ef4099997a34ac567853b1c55024e60e91f31de5023636485f9150e000c50980850362001c6a0808d00e62ce45f38b9b198608ec168867300023f34a178ffc811b31f4042c0270d1e1e3c042822d0bf22a1c17340858d1e001c758808522c203ec6ce84b0810b08b4347878f0d921c4c05782291111017e009808c809b1b040098039a156065201bc2e70e2500c612786bf0d7233aa00ac53b19fd00260048014805b0024230402b801252da010c0091ea9006e9239217129a2d82009c3471b02006c001802d0466004c32f8b05004e008434a822d19860a8c47d881b04be2dbc1688c44804300b4001801b042a27c401082f50ea218dc3998da90ef64cdc00d802d0006197c0108c9f0466004c58280270056208434481c504be330c40e873f289500ae001801b05ba1492010c01b0026000c17a8027004208b434a8227045618dc6c3832d077100868bb801b005a0bd401083b900a608540a188e680432c140138085010e266c19689af139225dc9ef82d10055006e1c48d91004e0bd400180130042024c3a8833d065a3b3c311801b005a00c49af8eab021603ec09981310232399c01b8229000e4b6c6c182ef038a40dc0328e23206a40cc05384a11d5e4cfa01bc0030d32273c89186c109a21e32018c2f50006004c01080931d9e1d4419e81e7004e4dfc1d182c719623dcc0e54021a2ee3644016802700361a7c02980ed193e004c001865f01520bd407d810f0ab204646468067068a419c010822918263dcc3a186970062029c76e803708f6322a01bcf33168a2b02018c09105c9008648b81ca8037004c00182f5004e0c3411680530d2a1a6411387511d9e0cf406c832d006a1f0499086fd0cb9004e17a874d00260c34029801b067a009c19682270682036401a932103ce08b40018d9106621a4c008843b1cde1f5c9c8927a8037004c00d899b044e0bd4001824705ba13c200dc01300060b74116802700361e1c3c7892709e21a4a00dc013005a08b465b82f50e9a000c5828027004202dc05f9435000a18dc6608733056a436400d878b0da60a6c4568a5d188a00e407b8aae8037004c01080b705ea0c340298227000602fca1a863700360b7435440218e9a0bd4013802123de0cfa010c74d01ae1dba009c0130006009c38782ee802700b40098003004e0c3c010835926be014c48b82311042083400083310d260714311902b12c20aa4a424021805a009c01b802d004e00c43a6800305ea0c3c01083411efa239c16182dd0c46190c1d1946b207e40d40e1903b09fe047a010c013005a273c3228027006200843a6800305ea0ccc0f3930d00024dfc163902b041e017c026928325b5013681f830f206a3cd40268d3307ae40ca02fc5d9000500de2fd81c48063004c3a682f511620cf2015cfb320560d748184021805600641184013805a27c40958027279a0bbc01681c500061d3401682f5045e08a430b8da921ae16fc773903a800700c4001805f1b220d1c01682f5004e0c3407d8037004204b4497822d1b3a0bbc0538012806f0d1c17a830d01f6014c75580a3005a00c4660800300be2c14013907d0132089c01b903d05b2272462187c11b0e30ea01bc03705d9028e018800300be0d1c0168b0505ea009c8cc91bb013208ac18680fb1a8e2fdc36387eb1fd6) (q (ReplayFast.packedGroup 6 0x8b47588009045e0e548ec8027045200e430e8697028630342378065002a025a02dc757045a08bc1ca80390a72022c05d805a80630024005822f1d6208b401387570072046463085390eb223d44478031072a017c8ec8027045e0e5463082290116050c05d8b0f139a279a04bc2ef0ab2006c81c408b8bf2294434b88350159017e0058eb1045a08bc1ca80390a721d5c0d880d300062484440805b8cca02b2018c027023200e4005822d18c214e43ac88fb0f6223d44478885105200243ab8031036203f2018c22d004e00e418f803115da2d4c627808d14de4de452440318d8617e41168e010b1a0ff468880ad1cda237405a8a4e8013002c1168eb1045e08a41838095004e00e401880090036016c3ad88f511f623cc47f8829111e206c3d8889910be017c5cf83af0116098c12f8099018e34245f28539183a0c4c69f81430176345c04b8e4281332e0c5a08a7904760c4c5ca8143170a139404bc4510a05022e59b80cb15b9017e3ab822d1d6208bc1148307012a1d6c47f885f11ea2114414801b06161b0c2d280551be2081404581bb02ca025c065805f15b9025e5cc8be506f656244d0828507023f2461940959ed6050c889405f82ca1b0c2fc84d501962d044d0823b169e2e541c2817512c5016e00d811916c2037463d40098016009c3ab80390362034c00380031ed6248400a875b110223d447d88f311fa02b444788a71036235441d88bf009a2be45d88c61154a31dc6388097128a03bc11d819d08060fe413084510c621c842fa8008809b00e400a8027001608b45cf8f6b0eb623f445f8117009a026453585d5164901367b5875b11fa22fc53c85d5171900c6005822d004e00e4026805b0062025434480071baa017c00a88f511fa23fc44288bf10be03f408f86bf157e2e3202dc04d001608b4013803900b602543448007173e3c4c7b588590eb623d444280fd022e344455e811f99be2c3459e8b7a822f009c005822d173e2c5404c8b8281fb314c6308b61154a0ff4097405b809a002c114822f1d6208b4013875700721a5c00d814322261d6c47d87b100b62be45498c7a80b71d6c47a888f164e34245cc8ceb06f60502026c00b045e1b0c2fc822d004e00e47b3800313764c6c17780310036365439d8d7d0daa38846848c7b17322f946e88539281d002e3ab803900b6065433d800b022e013434c813f1cfe03f4210811f040a041c9a08fed043e30fc465904b11f60eb43ad83d10e822fba08fc2010071045e02d800b032a045ca02803900b6009c6308539023219ec09f854718a504663a08bb0822f00e402d867b004e02b407e8c610a72095444a88fd13c62ec207ec05b0016065453e815b163a488202ec53b0d021ae416a89e480b7016c013875701d6046402e811701fa168c08a9153062e444c293875b11ea21145f0811f03de37ac616411f9bda06ea08bc18b01f9017608c80270eae03ac5f08b9300ba1d043ad88fb11fe1ec442f8117218e0e047278d3904fa4d9208cc02718e9016e0138c75004e1d5c07580fd17c21d043ad88f51052016c08c83811c9e4d945c9826504fa236469c41198e821d6c47f885f022f2e4c67b8b2c80b7045c013875701d603f40838be100b6062cad0839f03de4f742108d030eae00e429c8ce507fa422c0e58c1b1859045e8508375004e03f40c58c2c81fb01745f040eb8cbe03aa03cc64d00f103de31e8ab308a6117c71a40f38d860b1403c40e784ee1b1c1b583a5058e3082071c3ff007103860f7856681bf100401c40d9814e353a049c607005e09ec181821901ca3a4202ec30f032a31d406c830f032a329456680df00ba2e4c0498b2c80bb33942c88623061e0174311830f0e82016c0b88b2d141247a43da823b000207cc616830701c234a202ec7571a7219a48c0885900b9037e1878195194a036431187410eae037c0718d390cd21d6c47f885f00bb016c02e40e381be0c3c0ca8acd194a0364311874100b605c407391e881bf0c3c0ca8acd01b2188c3a08b9301be038c47f885f165a47c4073c1f30a2634a2071c74102e21d6a06fc7571a7219a416a80dd8d722c9a06cc30f032a036432f80dd159a037c20485ff061e3d6ca1186e3095a11c469480ad03e61704689821d2205037e1878195159a329406c80dd0cbe037c204830f28461b8c2338265051e393c616860b218a1c244228def1a51037e1878195159a33942c88ca501b2037439a8b931696037c41887851016082c550840881bf023c43c828b05aa0994a118d3881bb0c3c0ca8d3481b31d0418781950eb623fc42f88fb0f6223d445380d9194a2b3469a83af076a0e04727805b03e626dc5c98d2902ca03748638d3881bb1b047ad8aa113ee118c05693591a0503663a0830f032a1d6c47a8845165a34d416c82d11a722e4ca11846704ca43146164079843a566a01cc0e3007201e43c883550aae1dbc3a48cbc81af2bbc4db40798026009c03c40a985ee413c2a7916106aa3384a28810b01f6180c3c48ca101cd01e662280f700721d2428480dd01be32dc39b8079160a2f0c1d48cc105b21ad4054959501ad02a658280df196e330416c873700f20ea401c80a916de0bbc1bd80d9120e019c51f40df80f20ea401c80a9010a03cc1168cc100ce32645b781c50e720dec4858a3f1dbd01e665783a901ee00e40548ab701be) (ReplayFast.packedGroup 6 0x20e1ce893480df073c0378089016e02e464882371e06321a037c1cf0f1a01bc10c805d01061cc40e9836d06e200d415f81fc8107073c02e8219015a178c041406f80de09e41b8836f0e5e56ea037c1cf00ba08640378083902203e401a406f839e01bc11b81df24a101be0e780c106420774a6d80ac80bb07640f181ea808b01741ef81b900de05d40bc9367018e01141cc808305da2092022c6c719224be48cf804480df0174102806e813f06640d2406f80ba167c0de82f71e8501769c9805d02ea01ba02ec04d045a069404f812b0d7606840a3812d0cd2017447188c71b41017613b805d0d8e1bc409c86d5059601160228718813f09dc363809f0b4a25a470389b30f360efc0db40fd827e050416c80fc846f05f40e781f0846b036caa6423380ee2d12112c0cb0d7204b20b3c1670365088e0e5809480f33d6ca1186c1085e01e4a4442218256041404780ca843f081c09a420b8342082c09a421b823e16ac092413b8afe160c09d421583ca00241e581eb012a00bca9f4213810a04d201cc4510071084622a8038841f115c01c420d88b600e2105c6730071081e33f8038840710dc01c42018a5e00e20ffc535007107ee342803883f319dc01c41f58ab6169a0f9c55b0b8506262ad8188815b15d405641f18aee02b20f5c5790159079e2bd80ac83cb11c40564181830202b20f1c4730159076e2b780ac82fb05f405641d9899a02b20e9c4cf0159073e2cc80ac8397165405641c98b2602b20e2c4c7015902a64cd80a88157168c05540118c0600420e1c3752315021e302834a8107020c04340c586ea37f2020c0c5008101be4b3806e81e703cc50441b5810a06d20dfc085036106de7b183ba83671ddc50c41ad802605720a5c10f15e501ae0d6814b020a161403541ad820a163c08c414b823e162c08240e7804e01ca048cfdf0ed23fba02ec30502950136026802713360bdc048805d01ce3644048c27705ee013401386cd012206b46e493b2835b089c11582f706e2266c568409193fe2ac2026c2770d9a013414e82f71b8a024401381ad133610f4a7686ac809b0a5402641ad936619844ff41a7823e04bc671810480d7137c0564003800601aa02fc00300bd06960018d3a809b000c0264031800600c200dc0030035068e00181e280e7000c03941a1800635020cec0030cb5066600186fa832f000c3164195800621d20c6c003184d062e0018378830f000c513418380061df20bfc003152105ee001866e82af000c0ab417780060dda0b9c003240105c6001851e82df000c8b14169800646920aec003263d05460018cf0828f000c530414580062f520a1c00318f105060018c50827f000c674413b8006337209ac003167104be0018c7c825b000c6a1412b800633b2094c003186904960018d18823f000c697411d80062f9a08cc0031a15045e0018ae8820b000c56940fd80062c2a07bc003163103be0018af681cb000c57040e180062c4a06ec0031a0d032e0018b9a818f0d9c72c40c3898202b2028c5ff00a202fc13c85ce81771a9c01c40b5a7d6326a04cca8f0159025e22592711eb502562b980ac811b056c53e81c92871022e0b2817906ce1eb49ac407d87fa00e203bc52b007101ae1bd805f050d0196087822716f1017e0ab8513234900b60168d5c80bb235c484824080b70394056400d822a429473b800c809b08b4369829d05964d941c080271a7631f40188ad306fa0ebc42b88c7003500c60708dff013e169463e86d314c2041c6c893dd037e2f9c0fd8165108630d41af80c30181006e63e8b3914c22b4c1be801b210605bc2388c3519de00c4039879b00fa3d6c68c8d410e860fec5f3931f05e61442018c16f186a31f41be86d314c225b48b184eb07f62f9a00dcc7d15a60df459c873714c202b45a18585003616743848d430d6a06846ee88e307021bcc9b386d512224c7a00dcad3015a31f46978073003630d40b3884300262f9a00dcad3015a16145a18b3906fa04146a186d305ee09dc9b38c572722119c1d9838102ca35043cc88af11860ec48fd85f30c22215c68c83f50ff63c040d18d0b09ae175200ad06920ca15747db40038026000a005c353089100262cb80ac8007005400580090006001c20c84b08007002c00a8009000608b4013875700721a5c00d803116c204643ad88fb0f6223d4414822d0c3a33cc57c8b9f011900c601c800b004e005400480030eae1a5c00d861d0062032c02e8741222604745ef40318072002c01380150012000c3ab869700363ac4117822907de01341168add045a0bbc75882d90062207447f95751681006e758822f04520fbc026822d05de43a459b875b11f6206c00d80318c3a08a4117826300d63cbc18584190061000e00580150012000c2fc83e51ece3ac4117822917f600c65bc84ae802b002c01c865f0d0e1a040018b36801300c400a800900161d5c02d806500be1a5a032c22f0d8600e47b391bb253227cc07b405f801603cc02d8009045208bc3618eb100721874026807713e60e5a02dc031002a12ba026c6c306a618ec22140318062002c06980070eae06c40264015806200240058229045e3ac41168757072a02543ad88f5111e00540d880d3000e017c08b4015801608b4758822f04520e5404a875b11ea223c004802705de016c00a903d147a2b5a00ac7570016)))) (q (q (ReplayFast.packedGroup 6 0x4740b38104805b0074116832f07be04bc0338055007601340ae817306ea474c48291cb03de041c0dd81651342047200fc119003e1ce400e804f00ce01340b986cd00aa004c0ae8033120a472c09790ef059616b40958009023a07944d08227045600d200fc01d01060074026817300aa101c097837511da01d4465884b003e0684a1182650102431408e401f95ca04d200ec02d0a26019c097802d00a201540658119026a1ce4168801d1eb6508c0f282650eea438200ec1350196019c097802d00a2068400e81a503d239ec0b9801f00e5007608c87390196019c36580550362022c0828f6f10ae04f401b83f50039022e0d8813501ce47c2028c183003e05da016c051030604d402a812b025e032c08c8105011e022c03180a7024a0284003811f00e614a48f88857005a5022050c12b011e04bc168811900aa06940cc8ead1fe220c438d8074811704ac08c8739025e0b440b9828c80a304d409580cb023216340d881a5025e007c0b9805101d1015604580550d7e032a02ac0550255026e35d812a8117015409580878d76020e11681a480ab020c013808b06b2004c0ae808700aa06943c0812f0062006c046c073119d022e02a81a50d7a032c013804d0251021e289808c810701540d2805f8d7a032a02ac08d000e01540438027002608b4031805f025e0414039811d035604a202fc5f901050176022805e80ab08b402a904d0449015602e808b00a9023602e812c8117001c096401d83ca36542fc86af0582002424f9419003a0282043c05d025a001c2ac8c8d010e004c013819f01a6084c0d08449031a407411d811c810f001c2ac8c8d045a22cc04b8013004e034c0ae80f304260e7c0d0900f211a08ec101814480bb1ad40d2822d00b9020e0e2821480bb1bb4112403582ca01740f581d3006901f60538d5080af029c02b4071a0e63ee42ae906e80db2aa468a404f83920ef2026c04d008b011402782fd272201c406d805300d901c613b804f1e2a52f417e86c7126a01c4192945907e20fea038d177009d01b617e939104ee3c5474a86c7126a2fdc08d839100da02d2027c07126ce011413b86c7126a01f4558804f05c6286c49582c72a061ab203ec27713fd01c69b38df71049018e017806280df07947ad4063804e017e02f812d00be018c0b882ef00e21ce403e822500dd01f60d081350cda35f43488195033e270c08e4071804a0462037c171034204d403581830cda4ed2031c2f700c617dc51a8dfb038a018417b86c3045e09ec038406380be055c012832f05ee1d3c2ff8dfb0e6607143ba806104ca56fc1a88171019601ac0c190e080c30bdc030405f85ee017c3a78f5b0bfe508c39980130a960874a7481d080bf009c06580630bf2017c4cd8973034204d4105812f00e6047416881af23e1018e012805f00de06940d080cb00fa2404004877500c501f60d281a1026a04bc0398e7a80df06840d2806b014e0b244e78de500fa01bc08280cb0256066431c407d804e060a037c169034a17cc1978e8e80bf0684035800700be1c240d281c90be61dd4013818305921052012ca410049018e03581350196018c08240619b8a55341b84057811e0bbc0b88d510519012601d80570d7601240d240578b4a04aa028cd9102b900ee2d2812b0076167c0e785a302323dbc03e8eea80931afc11680ca80771e2c00e812900670dd4097402f80061b0c00ecfc3016e00cc09780b7003e04b416a806f003a04642c087390eea28fa00fc1b1000500762d18083000608bc6798013022a105c11480271aa9006616a885f106204fa001c01900de1dd4001804900c23f0c05b81a50d7a1cdc097837b050e04d200cc02f003e006400e8003009201847e18045034a02dc3c586c100a20444027870d01f2203c02b935f0436059401d815509e500ee35e873702a2021c01d4051808a1e2c07c804500061b043c5802f003e006400e804900c23f0c05b81a50d7a1cdc027870d22a605c40f78051010f05c41bd81870282050c07784070cf2040a028c7750f0a217c1da812e805f0124022899b00a201bc017823080a30114001878b01f21dd47e186c102e2012403080b7034a1af439b891726ca0e044c5812e80670dec097402f805e00cc303811280930114024808703420144118404980063f0c4b4879b008a2ae404d801f003a3f0c00189690d8a1e6c04185a516921c34024805726be4a940aa80ba810f000c7e189690f36011455c405180061b14028811900de1dd47e189690f36020c05b81a50d7a1cdc00e802f0066086413d890d04a20594231808b027222a41bd88c9142a03ba028cfc3000625a4362879b0106014425f87011cbe13843a28153091d01460018fc312d21e6c0288607043209ec0ba816a80a3000c02880871f8625a4362879b01061d145b3872d0e62026c051816d015501467e1800312d21b143cd808300a2508c7ad827b08de2d9c5b583e680c3019c022813b02b20302001cfc300c21b1409581010b061dd409a80b7034a1cdc0228003025d0186855812d016e3c0c09782d506f601bc3ba81a50e6e02340308118811b0114046413fa13e236209cc5811c31044e01a827b15161aba080c59f008a03e60be82f705ae0dc2060c17d0186044c2d1817d00ba08640808cf4816f0114065408985aa0dc41b6826507023d32037c17d00dd) (q (ReplayFast.packedGroup 6 0xfc402c402f80061e243b783f303c607dc0fa401f80060d5401793ae801b000c1aa800d003e00be2f3895c803f000c1aa92a50351003600182f706aa457c0859169015e009c009899b003e0e9410b891720923384006876f03aa0fc43c4878f267212ba006c00305ee457c4cd83550026009c8b4801f074a085c670810b00fe02bc3b0878d001a1244090402d805a1d2c02580a9024e1a4c7c981d7255d00b69af813302624f9c06b401fa20e257200dc0270026011c091400d80061d243a5800c802f005c6f9401989ce075200bc003007201ec048400d88923cf41f9400781aa2a02001c003045a000c00b8019004a003400d8007019604bc0928135020a047c16882010f49006e00c80030832006c0bf801705de05c4006818300d604ac065812d026a04140fd808f01b24ed200dc01705de05c4006822100f9003600c8003002e168c0df8cf302be187c9324003834a087c00b800d009a0064012801f005a086c4ce80030036004c01a839f095e423c84a86cd24e229649a18694801b0064012801f005a086c001813b0eea005c00d81a50e6e05a4009800d0346060c3d48125113a12f401f8500805b00bc00c8017009a000c840802c805f00bc0b9801f006a000c0d28737002e026c0d3402f8032007c0018013022a00d409481970032072c0178003034a1cdc095811d0d7600c200fc01f0032166c384402d821e026200fc019002e007c02680032102052a00fc01f000600640168032803f00d40b9800302f6005c01781a50e6e00340bb817100d643ba001c019004a00dc00f821b133a168400d80170026000c0268035073e423c885844924e23d6c3cd4003803200940098003006e005c0d2818301961af4092803b007f080408f403b803200940d18037003e086c3ba800300d6006c0d287371182049444d8d30803f006400f8037807612b401b86d3002e013400c85a1004a00fc4938715013a019201dc017006e013401d403f803600d44978699212100de00c810f1992004c01280eb222e12b400d801702e21a640674003806e000c0168018806f00fc00c8037003d00fe05e8018806f0064012821b133a00dc00180350036005c4598097211e00ee009839e806f1b1400b835e805b168c084815b040a154c9128cb303c242ca00dc02d0196006c00c8037007602f4257803f0b464a9201fc0130a9500ee00d801913c2089c6ec8e2c806f0064012819c805b0064012819d0032006c13f88bb13c2168c2168013001a19140168b5d254a1a62016c27f0032397c90a8a25122e1f047469306801b006445d811513c2000c2d1800d02aa44b40e0401b803604ac016803b003232a400b8019034a1cdc016804d02e6021c01b81a6807700b400d8033805e005c0268017031605ec0358019006600de755815c8067005c0b981a50e6e05bc877402f802e04ba016c01b005a032c00b81a50e6e041402b812a805b00b400d8169002e060c03581a5003204bc09581050196023c01b802f034217cc75b8b810c263fc42318775119a0eac0e580c3006500de09580e3034900b600d8169002e060c0d2802d0256041406580e3002e04bc0d2802f0342064c09a40338ffe30040f5402f811e3d6ca11846304ca222c0b1402d8036005c0c1812f0256041409680cb05aa08241d7401b803600b401780cb002e0694097812d03f23cfa017c01b002e060c00c806b034a009401780cb006606841018a1501ed00ce0d286bd0e6e00640128f5b095a118c0f2821b0abe12f4092402f919200cc00b818300d6069439b8a11019500b6017802d00670064012877500de0672016c02f005a006c0d2803500be00ca01ac017035900ce00b8183034a1cdc03587a911920e0421686cb003216840d2801326ca1e3448b93d91e1606843858b5c805f04b400d802d0196055c00b818300d6069409790c70336238a016c21f0349006e017802d0d32005c097804d0316069400d8513011900be00b804d035900b6216802d0342005c00c85a10026442c08782270ed6524403c879a805b0064012818c803f168401280c303ca00fc0f280c30445005e00b8018803b02fc2e24019804e00740968119005a04140978739005a01ac00e805506fa006400f804500ba0bbc0b8802f026a377407f830b1ac100be1c0837d003a01144db817105de00b40358013033e4f9c08e9457024a015429682331af2053c6b0401f86fa01540b9837310ae004c0ae885502690066016806b00aa006439c837d02e60dcc42b85bd02ba21541d8811701ca06440d9401981da0df439c802d00d60074022805d05ee266c9af82ef02e20d1c0cf80330eea1c7400f8d69005e04d4065811d0112006411d93e70302225c0d08d6309f20c4c69b8d7727c62eac18d8a83013d00ce51f80ca805f1dd46b48d7b026a032c08e808904764f9c0ed81a11ac617fc1898d771b32343a016cd91005a00bc094402d825e0474016803300ce0dd41ac815d003a041c91281651342211442b83af01fa163406e80c501c100ce1ac839f02ba007402480550066041c02a8031045a0cba018c3750eee06cc66a91d2805b0d641cf815d003a01540168031006705c41778ad4805b019c6ff801d02e2046409a8581038655940d082650bfe016a00fc17300c6049200ec01d009a04a4009801f003a08b4197804d00aa0574016806b0316) (ReplayFast.packedGroup 5 0x34007800b0a9e416c2e58006804302fc4db935f021a08d200cc0270031006e00b8002800b001425b400b801608ec0364011800600448a2874b004a02fc00781f3001a1dc42a7801920ba416c00d81070916146c8b9801fa376415c1068e308037000c2a7800d20b6003c8a291071fb6172c5ef40198032000a008c003017e003c0f9800d002241740138019873e4d7c17b8f9322d208d2006c027001900467a28bde801b004c0018381001249b400891bb001a1d2432581b5045a1a2c2fb8787045208bc0f68a6d0c420b1460683e10ca500360018011010a561c001800f00121a8c0578d9f24da46ec0ff800d1412000c000934d04ae153c720844920690036008822d00060044042800924da0bbc722800d1c45004600180090022394c00bc005002b003c25b40118006188c00886930f1e24ec00180091c9e49b400780af1b1a1a8c10085f3040e019c6cf80df0972136490c88928023000c004926d1c9e081c05787711b3e390406f9075216e41aa007c0030022003c01380091b2636340578557129e367c3a480771c82112483840118006009c0078d930aae253c3a4800923760e7c718905b0422083482c90b720ad003e86b8002801b0b4c921400b963616ac592400980060d54007800b0012004400a876d221a0fcc001835526be014c007800d1336024c6064015802a000a008c003001e004400ac78f0f2212da008c493292d003e001800906aa4edc258400da2d2000a005c00306aa000c004877100060bdc96d87490891002600182f700161d8c2a792db00060034005876926be05240a685570026009c17b81370ec600640cf80010eca266c0048f9304324fbc2588ce1002244340ec86e5007201c2004c00300160bdc3b4935f0ec600640a6800d029245a40098027026e067c00085270cbe363c008801700124d940078f8b002a371c0588e351c6213fc06684a700550026001800b0aae1da49af80fb22d2009c06384b70962018400492a48023009c0098f851c663f748349063038e13fc06484a7004200ac819804720ad0036001800b0ed24d7c0a4814d01f6153c009802705ee04dc3b18019033e00043b2899b0e6644646b380110c2e3a1c8a083f100361a4c13f86ed1e3a1bf454480b314060034063825b003e3e147198fdd1afe40ca00fc0030ed20004293865f002e00546e380b1007a0c4c6e74015800200e47c390352a7623a2006c0030ed2149c0f386e5002a00e400b906f20e63b6c0208fb88017000c17b80270026002c1aa91690059002e00182f7133602bc1aa915f22d2042c07d800d010a08b411489eb0c3a186c30b84c9003e002c017878d0ec2))) (q (ReplayFast.packedGroup 3 0x416c2a7801d096e000c00691bb1c6202142e9844920b200e482b84210d620bac241818503e1002e00191bb004e003c0029107017e149c00a816100962642002c003001a003c002905d003a24ec3c78014800b000c9e9872f0e561cc400381cf001a003c2d48095015a097482b8005001a041c79b80430b52063c00593e72a6e3e0c06880f1232e41643f283f68017000c9e9872b0e62153c9dc851a800f000c05f80b9001a003c0f980110036006482e802500161d2c2a7905b000e041c9e9848b0a3601a400f4007804a02fc00c8021001a003c0f9905d0036009c008910703123f6c0038fb4804b006c01440078006) (q (ReplayFast.packedGroup 2 0x38c40138009041e417c90580a516650026002800d0c46094c00080070016112400494d88017001c002862304a60004006800b20c2536431393b920be003c6ca8692801f28b4001400b8006188c51686ea8013003431181cd004500160028007804e00241cf40058012000c00280af000e02fc006800f0016) (ReplayFast.packedGroup 1 0x306aa004c00180170006001c00691bb1c62000482c8449000a415c10680f4800b0034003800121f24162000c00504a60004003800d2376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39391 : (runProg 6 (evenMask 217) (s39391,get4 s39391 0) p39391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h72 h76 h82 h84 h90 h94 h100 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7589 u28 28),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z4562,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1726,(R Z5530 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6791,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3668,(R Z7767 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z4959,Z1079,Z1079⟩,⟨(R Z1950 u40 40),(R Z5655 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2683,Z6893,Z2683,Z2683⟩⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,⟨(R u121 Z1277 121),(R (R Z5135 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨(R u104 Z2912 104),(R Z7043 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z641,Z4227,Z641,Z641⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u62 Z2354 62),(R Z6539 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3192 62),Z7241,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3519,Z7616,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4624,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1759 u100 100),Z5560,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2607 u122 122),Z6826,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z294 u72 72),Z3727,Z7812,(R Z294 u72 72)⟩,⟨(R u7 Z1132 7),Z4988,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5681 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2757 117),Z6925,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨Z2239,(R (R Z5831 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨(R Z1602 u127 127),Z5420,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2391 126),Z6729,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3319,Z7288,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z7703,(R u1 Z42 1)⟩,⟨Z940,Z4676,Z940,Z940⟩,⟨Z1791,(R Z5593 u100 100),Z1791,Z1791⟩,⟨Z2648,Z6848,Z2648,Z2648⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z3763,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6965,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4116,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,(R (R Z5221 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2267 u12 12),(R (R Z5868 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3022 57),Z7138,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4419 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1642,(R Z5452 u100 100),Z1642,Z1642⟩,⟨(R Z2449 u103 103),Z6749,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3357,Z7368,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R Z7740 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z4732 u63 63) u127 127),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1839 u40 40),(R (R Z5616 u63 63) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2667,Z6870,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3825,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5100 u84 84),Z1212,Z1212⟩,⟨Z2164,Z5740,Z2164,Z2164⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z6999 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4178 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1470,(R (R Z5246 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2318,Z6127,Z2318,Z2318⟩,⟨Z3102,Z7168,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z742 71),(R Z4488 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2489 104),Z6770,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),Z4582,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1732,Z5534,Z1732,Z1732⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,Z7773,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1100,Z4969,Z1100,Z1100⟩,⟨(R u104 Z1954 104),(R Z5661 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2693,Z6898,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z479 76),Z3875,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5141 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2221,(R (R Z5787 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u104 Z2920 104),Z7050,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z649,Z4320,Z649,Z649⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R u62 Z2362 62),Z6713,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3202 126),(R Z7253 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z7630,(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4647 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1763,(R (R Z5571 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2623,Z6832,Z2623,Z2623⟩⟩,⟨⟨Z298,Z3737,Z7817,Z298⟩,⟨(R u7 Z1141 7),(R Z4992 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5687 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6931,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4076 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,(R Z5180 u84 84),Z1376,Z1376⟩,⟨Z2243,(R (R Z5842 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u121 Z2956 121),Z7105,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z679,(R (R Z4367 u63 63) u127 127),Z679,Z679⟩,⟨Z1606,(R (R Z5430 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3595,Z7709,(R u82 (R u65 Z64 65) 82)⟩,⟨Z958,(R (R Z4692 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z1816 u100 100) u103 103),Z5599,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2655,Z6853,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z3778,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,Z5037,Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5711,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2809 126),Z6978,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4136 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1424 90),Z5229,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2272 76),Z6043,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3046 121),Z7148,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4424 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,Z5457,Z1652,Z1652⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3375,Z7415,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R Z7745 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4914 u84 84),Z1044,Z1044⟩,⟨(R Z1895 u53 53),(R (R Z5631 u63 63) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2671,Z6878,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z3830,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5113 u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨(R u117 Z2864 117),Z7009,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z615,(R (R (R Z4186 u63 63) u84 84) u127 127),Z615,Z615⟩,⟨Z1490,(R Z5253 u100 100),Z1490,Z1490⟩,⟨Z2330,Z6407,Z2330,Z2330⟩,⟨Z3117,Z7180,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z749 71),(R Z4504 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5509 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2497 104),Z6776,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3427,Z7461,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7603,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4590,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1738,Z5539,Z1738,Z1738⟩,⟨(R Z2584 u18 18),Z6812,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨Z268,Z3710,Z7780,Z268⟩,⟨(R u82 Z1108 82),Z4977,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z1961 104),(R Z5665 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2714 u84 84),Z6910,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u90 Z483 90),Z3879,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1355,(R Z5154 u84 84),Z1355,Z1355⟩,⟨Z2225,(R (R Z5801 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u104 Z2924 104),Z7064,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z653,Z4334,Z653,Z653⟩,⟨Z1580,Z5301,Z1580,Z1580⟩,⟨(R u62 Z2368 62),Z6718,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3302 126),Z7263,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7688 u28 28),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z4654,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1768,(R (R Z5580 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2637,(R Z6839 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z3752,Z7828,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z4996 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z5693 u100 100),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6937,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),Z4090,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R Z5185 u84 84),Z1381,Z1381⟩,⟨Z2248,Z5854,Z2248,Z2248⟩,⟨(R u121 Z2963 121),Z7120,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z687,Z4380,Z687,Z687⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5442 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2423,Z6740,Z2423,Z2423⟩,⟨Z3335,Z7330,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,Z7716,(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R (R Z4706 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨Z2659,Z6859,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5055 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2131,(R (R Z5716 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u126 Z2816 126),Z6985,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4151 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5235 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2280,Z6059,Z2280,Z2280⟩,⟨(R u121 Z3059 121),Z7152,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4444,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u94 94),(R (R Z5472 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6760,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3382,Z7432,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z164,Z3649,(R Z7750 u28 28),Z164⟩,⟨(R u117 Z1053 117),Z4927,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R (R Z5637 u63 63) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2675,Z6884,Z2675,Z2675⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3854,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1235,(R Z5120 u84 84),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z5759,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z2899 u40 40) u64 64),Z7019,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z625,Z4200,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5258,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2339,(R Z6493 u28 28),Z2339,Z2339⟩,⟨(R Z3121 u122 122),Z7195,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z761,(R (R (R Z4512 u63 63) u100 100) u127 127),Z761,Z761⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3443,Z7472,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,Z7610,(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4614,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1755,(R (R Z5550 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u82 Z2596 82),Z6817,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z290,Z3716,Z7799,Z290⟩,⟨Z1118,Z4981,Z1118,Z1118⟩,⟨(R u104 Z1966 104),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6920,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R Z514 u12 12),Z3947,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5163 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R (R Z5816 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u57 Z2940 57),Z7075,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z658,Z4347,Z658,Z658⟩,⟨Z1590,(R (R Z5311 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),Z7270,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R Z7693 u28 28),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4670 u63 63) u127 127),Z922,Z922⟩,⟨Z1787,(R Z5588 u100 100),Z1787,Z1787⟩,⟨Z2644,(R Z6844 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z325 71),Z3758,Z7849,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5002,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5699 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2787 62),Z6944,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4099,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1387,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1387,Z1387⟩,⟨Z2256,(R (R Z5861 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4396,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,(R Z5446 u100 100),Z1638,Z1638⟩,⟨Z2431,Z6745,Z2431,Z2431⟩,⟨Z3351,(R Z7355 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7734 u28 28),Z88⟩,⟨Z977,Z4724,Z977,Z977⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨Z2663,Z6863,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3818,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,(R Z5066 u84 84),Z1200,Z1200⟩,⟨Z2157,Z5732,Z2157,Z2157⟩,⟨(R (R Z2847 u53 53) u63 63),(R Z6992 u28 28),(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4167 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨(R Z2289 u100 100),Z6075,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3092 u64 64),Z7157,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4471 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6766,Z2484,Z2484⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z194,Z3661,(R Z7757 u28 28),Z194⟩,⟨(R u117 Z1064 117),(R (R Z4936 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z5650,Z1931,Z1931⟩,⟨Z2679,Z6889,Z2679,Z2679⟩⟩,⟨⟨(R u76 Z467 76),Z3861,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,(R (R Z5767 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u104 Z2907 104),Z7031,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z631,Z4211,Z631,Z631⟩,⟨(R u62 Z1510 62),Z5266,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2346 u125 125),Z6519,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u62 Z3181 62),Z7220,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z783 u12 12),Z4528,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1714,(R Z5524 u100 100),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6786,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3451,Z7579,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7590 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),Z4564,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1727,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1727,Z1727⟩,⟨(R u121 Z2548 121),Z6792,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3670,(R Z7768 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1080,Z4961,Z1080,Z1080⟩,⟨(R u104 Z1951 104),(R Z5656 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2684,Z6894,Z2684,Z2684⟩⟩,⟨⟨(R u90 Z476 90),Z3868,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 Z1279 121),(R (R Z5136 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R (R Z5778 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u104 Z2914 104),Z7045,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z644,Z4243,Z644,Z644⟩,⟨Z1554,(R (R Z5276 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u62 Z2356 62),Z6603,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3193 62),(R Z7248 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,Z7621,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4626,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),Z5564,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,(R Z6829 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z295 u72 72),Z3729,Z7813,(R Z295 u72 72)⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5684 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2758 117),Z6926,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z523 76),Z4064,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1372,(R Z5176 u84 84),Z1372,Z1372⟩,⟨Z2240,(R (R Z5836 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z7099,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4362,Z675,Z675⟩,⟨(R Z1603 u127 127),Z5422,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2393 126),Z6730,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3320,Z7292,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7705,(R u1 Z44 1)⟩,⟨Z942,Z4684,Z942,Z942⟩,⟨Z1805,(R Z5596 u100 100),Z1805,Z1805⟩,⟨Z2649,Z6849,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z335 7),Z3764,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5020 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6968,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4119 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,Z5224,Z1392,Z1392⟩,⟨(R Z2268 u12 12),(R (R Z5872 u63 63) u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u57 Z3032 57),Z7143,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,(R (R Z4420 u63 63) u127 127),Z705,Z705⟩,⟨Z1649,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1649,Z1649⟩,⟨(R (R Z2451 u103 103) u127 127),Z6751,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3359,Z7370,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3632,(R Z7741 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4904 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1871,Z5617,Z1871,Z1871⟩,⟨Z2668,Z6871,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3827,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1217,Z1217⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u117 Z2852 117),Z7003,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4180 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1472,(R Z5248 u100 100),Z1472,Z1472⟩,⟨Z2320,Z6191,Z2320,Z2320⟩,⟨Z3105,Z7170,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z745 71),(R Z4490 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z6772,Z2490,Z2490⟩,⟨Z3422,(R Z7451 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7595 u28 28),(R u1 Z13 1)⟩,⟨(R Z808 u72 72),Z4584,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1734,Z5535,Z1734,Z1734⟩,⟨Z2566,Z6809,Z2566,Z2566⟩⟩,⟨⟨Z247,Z3679,Z7774,Z247⟩,⟨(R Z1101 u18 18),Z4970,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1955,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1955,Z1955⟩,⟨Z2694,Z6899,Z2694,Z2694⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3876,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5146 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2222,(R (R Z5788 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u104 Z2921 104),Z7051,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z650,(R Z4321 u100 100),Z650,Z650⟩,⟨(R Z1577 u63 63),Z5295,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2364 62),Z6714,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3207 126),(R Z7254 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z4648 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1764 u100 100),Z5575,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,Z6833,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3738,Z7819,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z4993 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z5688 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6933,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z535,Z4082,Z535,Z535⟩,⟨Z1377,(R Z5181 u84 84),Z1377,Z1377⟩,⟨Z2244,(R (R Z5846 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u121 Z2957 121),Z7106,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z680,(R (R Z4368 u63 63) u127 127),Z680,Z680⟩,⟨Z1614,(R Z5431 u100 100),Z1614,Z1614⟩,⟨Z2402,Z6735,Z2402,Z2402⟩,⟨Z3324,Z7303,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7710,(R u65 Z65 65)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨(R Z1817 u103 103),Z5601,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2656,Z6854,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z3780,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5041 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5712,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2812 126),Z6979,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4142 u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),Z5232,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2274,Z6051,Z2274,Z2274⟩,⟨(R u121 Z3047 121),Z7149,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4432,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u94 94),Z5459,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2461,Z6756,Z2461,Z2461⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7746 u28 28),Z141⟩,⟨(R Z1046 u53 53),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1897 u53 53),Z5633,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2672,Z6879,Z2672,Z2672⟩⟩,⟨⟨Z436,Z3832,Z436,Z436⟩,⟨(R Z1232 u72 72),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2183 u122 122),(R (R Z5751 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7014,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z620,(R (R (R Z4187 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5255 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2332,(R Z6409 u28 28),Z2332,Z2332⟩,⟨(R Z3118 u122 122),Z7181,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4506 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5510,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2498 104),Z6777,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3428,Z7465,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7605,(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4594,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨(R Z2585 u18 18),Z6814,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨Z269,Z3712,Z7792,Z269⟩,⟨(R u82 Z1109 82),(R (R Z4978 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 Z1962 104),(R Z5666 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6914,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1358,(R Z5155 u84 84),Z1358,Z1358⟩,⟨Z2226,(R (R Z5806 u63 63) u127 127),Z2226,Z2226⟩,⟨Z2926,Z7065,Z2926,Z2926⟩⟩,⟨⟨Z654,Z4340,Z654,Z654⟩,⟨Z1581,(R (R Z5302 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6720,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3303 126),Z7265,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R Z7689 u28 28),(R u65 Z33 65)⟩,⟨Z917,Z4663,Z917,Z917⟩,⟨Z1770,(R (R Z5585 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2640,(R Z6840 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z316 7),Z3754,Z7830,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z4999 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R Z5695 u100 100),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨Z2772,Z6939,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z574 76),Z4092,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7121,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨(R Z1630 u64 64),(R Z5443 u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2426 u63 63),Z6741,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3337,(R Z7343 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3613,Z7727,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z968 u84 84),(R (R Z4707 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,(R (R Z5607 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2660,Z6860,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R (R Z5056 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R u126 Z2818 126),Z6986,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4154 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u90 Z1433 90),Z5236,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2281 76),(R Z6063 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3060 121),Z7154,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4467 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1658 u94 94),Z5474,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6761,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3384,(R Z7434 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3651,(R Z7751 u28 28),(R Z165 u12 12)⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨(R u117 Z1914 117),Z5638,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2676,Z6885,Z2676,Z2676⟩⟩,⟨⟨(R Z462 u12 12),Z3858,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5121 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u122 122),(R (R Z5760 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2900 u64 64),Z7020,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z626,(R Z4206 u100 100),Z626,Z626⟩,⟨(R Z1499 u125 125),Z5261,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6495 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3123 u122 122),Z7200,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z774,Z4514,Z774,Z774⟩,⟨Z1706,(R (R Z5520 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z7484,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,Z7611,(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z4618 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1756,Z5553,Z1756,Z1756⟩,⟨(R u82 Z2599 82),Z6818,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨Z291,Z3718,Z7800,Z291⟩,⟨(R u82 Z1121 82),Z4983,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1968,(R Z5673 u100 100),Z1968,Z1968⟩,⟨(R u117 Z2746 117),(R Z6922 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z515 u12 12),Z3967,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,Z5821,Z2236,Z2236⟩,⟨(R u57 Z2942 57),Z7078,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z660,Z4348,Z660,Z660⟩,⟨Z1591,(R (R Z5312 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3315 u127 127),Z7274,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7694 u28 28),(R u1 Z37 1)⟩,⟨Z926,(R (R Z4671 u63 63) u127 127),Z926,Z926⟩,⟨Z1788,(R Z5589 u100 100),Z1788,Z1788⟩,⟨Z2645,(R Z6845 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3759,Z7851,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5005,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5700 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2789 62),(R Z6961 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z578 76),Z4102,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨Z2259,(R (R Z5862 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3018,(R Z7130 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z701 u94 94),Z4400,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1639,(R Z5447 u100 100),Z1639,Z1639⟩,⟨Z2434,Z6746,Z2434,Z2434⟩,⟨Z3352,(R Z7358 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3617,(R Z7737 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R Z4727 u63 63) u127 127),Z980,Z980⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨Z2664,Z6865,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),Z3820,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R Z5071 u84 84),Z1205,Z1205⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨(R Z2848 u53 53),(R Z6994 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4168 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1450,Z5242,Z1450,Z1450⟩,⟨Z2295,Z6079,Z2295,Z2295⟩,⟨(R (R Z3093 u28 28) u64 64),Z7160,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4475 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),Z6767,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,(R Z7763 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z4952,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,(R (R Z5651 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2680,Z6890,Z2680,Z2680⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3862,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5127 u84 84) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z5768,Z2198,Z2198⟩,⟨Z2909,Z7032,Z2909,Z2909⟩⟩,⟨⟨Z632,Z4215,Z632,Z632⟩,⟨(R u62 Z1515 62),(R (R Z5267 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2347 u125 125),Z6523,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 Z3182 62),Z7225,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z785 76),Z4530,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1720,(R Z5526 u100 100),Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6787,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3452,Z7580,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R Z7591 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z4566,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1728,Z5532,Z1728,Z1728⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6806,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3672,Z7769,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u18 18),(R (R Z4965 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u104 Z1952 104),(R Z5657 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2685,Z6895,Z2685,Z2685⟩⟩,⟨⟨(R u76 Z477 76),Z3873,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R (R Z5782 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u104 Z2916 104),Z7046,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z646,(R (R Z4251 u63 63) u127 127),Z646,Z646⟩,⟨Z1555,(R (R Z5284 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u62 Z2358 62),Z6615,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7249 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3522,Z7627,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u100 100),(R (R Z5565 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2619,Z6830,Z2619,Z2619⟩⟩,⟨⟨(R Z296 u72 72),Z3733,Z7814,(R Z296 u72 72)⟩,⟨(R u7 Z1137 7),(R (R Z4990 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z5685 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),Z6928,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u76 Z525 76),Z4068,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1374,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨Z2241,(R (R Z5837 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7100,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,Z4364,Z676,Z676⟩,⟨(R Z1604 u127 127),Z5425,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3321,(R Z7297 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7706,(R u65 Z62 65)⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5597 u63 63) u100 100) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2651,Z6850,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z3775,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5028 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5709,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6969,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4120 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 Z1421 90),Z5226,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2269,Z6035,Z2269,Z2269⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4422 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5454,Z1650,Z1650⟩,⟨(R (R Z2452 u103 103) u127 127),Z6752,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3372,Z7379,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R Z7742 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z4908 u84 84),Z1023,Z1023⟩,⟨Z1893,(R (R Z5624 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2669,Z6872,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),Z3828,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R (R Z5103 u84 84) u100 100),Z1223,Z1223⟩,⟨Z2173,(R (R Z5742 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u117 Z2855 117),Z7006,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z599,(R Z4182 u84 84),Z599,Z599⟩,⟨Z1484,(R Z5251 u100 100),Z1484,Z1484⟩,⟨Z2323,Z6263,Z2323,Z2323⟩,⟨Z3114,Z7172,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z746 71),(R Z4494 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2491 104),Z6773,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3424,Z7454,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4587 u63 63) u127 127),Z811,Z811⟩,⟨Z1735,Z5536,Z1735,Z1735⟩,⟨Z2581,Z6810,Z2581,Z2581⟩⟩,⟨⟨Z261,Z3707,Z7778,Z261⟩,⟨(R Z1102 u18 18),Z4971,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1957,(R Z5663 u100 100),Z1957,Z1957⟩,⟨Z2697,Z6900,Z2697,Z2697⟩⟩,⟨⟨(R u76 Z481 76),Z3877,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2223,(R (R Z5795 u63 63) u127 127),Z2223,Z2223⟩,⟨Z2922,(R Z7058 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z651,Z4328,Z651,Z651⟩,⟨(R Z1578 u63 63),(R (R Z5297 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2365 62),Z6715,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7255 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7648 u28 28),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4650,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1765,(R (R Z5576 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2634,Z6835,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z3739,Z7821,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4994 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2070 104),(R Z5691 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6935,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,⟨Z1378,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1378,Z1378⟩,⟨Z2245,(R (R Z5851 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z7114,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,(R Z4374 u100 100),Z683,Z683⟩,⟨Z1620,Z5433,Z1620,Z1620⟩,⟨Z2403,Z6737,Z2403,Z2403⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,Z7714,(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z4702,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨Z2657,Z6856,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z3782,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1183,(R (R Z5046 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2813 126),(R Z6982 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4144 u84 84) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1427,Z5233,Z1427,Z1427⟩,⟨(R u76 Z2275 76),Z6055,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3048 121),Z7150,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4434,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6757,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3645,(R Z7747 u28 28),(R Z162 u12 12)⟩,⟨(R Z1049 u53 53),(R Z4925 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1902,Z5635,Z1902,Z1902⟩,⟨Z2673,Z6881,Z2673,Z2673⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5116 u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5752 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2878,Z7016,Z2878,Z2878⟩⟩,⟨⟨Z621,(R (R (R Z4188 u63 63) u84 84) u127 127),Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5256 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2334,(R Z6411 u28 28),Z2334,Z2334⟩,⟨(R Z3119 u122 122),Z7185,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z754,(R (R (R Z4510 u63 63) u100 100) u127 127),Z754,Z754⟩,⟨(R u65 Z1701 65),Z5511,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2500 104),Z6780,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3430,Z7466,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7608,(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4602,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1744,(R (R Z5541 u63 63) u127 127),Z1744,Z1744⟩,⟨(R Z2586 u18 18),Z6815,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨Z270,Z3713,Z7794,Z270⟩,⟨(R u82 Z1114 82),(R Z4979 u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u104 Z1963 104),(R Z5667 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6915,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u90 Z485 90),Z3899,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1361,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1361,Z1361⟩,⟨Z2230,(R (R Z5810 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u57 Z2938 57),(R Z7072 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z656,Z4343,Z656,Z656⟩,⟨Z1582,(R (R Z5306 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3304 126),Z7266,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z7690 u28 28),(R u65 Z34 65)⟩,⟨Z918,Z4666,Z918,Z918⟩,⟨Z1771,(R (R Z5586 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2642,(R Z6841 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7832,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5000 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5696 u100 100),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u62 Z2783 62),Z6942,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4096,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1385,(R Z5190 u84 84),Z1385,Z1385⟩,⟨Z2253,(R (R Z5856 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7126,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z693,Z4388,Z693,Z693⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5444 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2427 u63 63),Z6742,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7728,(R u65 Z70 65)⟩,⟨Z969,(R (R Z4708 u63 63) u127 127),Z969,Z969⟩,⟨Z1827,Z5608,Z1827,Z1827⟩,⟨Z2661,Z6861,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5060 u84 84),Z1197,Z1197⟩,⟨Z2145,Z5725,Z2145,Z2145⟩,⟨Z2825,Z6989,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z591 76),(R Z4162 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5237,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2284 76),Z6067,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3069 u127 127),Z7155,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4468 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5479,Z1659,Z1659⟩,⟨(R (R Z2480 u40 40) u64 64),Z6762,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3385,Z7436,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3656,(R Z7752 u28 28),(R Z166 u12 12)⟩,⟨(R u117 Z1056 117),Z4934,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1919 u103 103),(R (R Z5642 u63 63) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2677,Z6886,Z2677,Z2677⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3859,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5122 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z5761,Z2189,Z2189⟩,⟨(R (R Z2903 u40 40) u64 64),Z7021,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨Z628,(R Z4207 u100 100),Z628,Z628⟩,⟨(R u62 Z1504 62),Z5262,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2344 u125 125),Z6497,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z779 u12 12),Z4523,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,(R Z5521 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6784,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,Z7614,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z4619 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5557,Z1757,Z1757⟩,⟨(R u82 Z2602 82),Z6822,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨Z292,Z3719,Z7801,Z292⟩,⟨(R Z1126 u94 94),Z4984,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,(R Z5678 u100 100),Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z6923,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4050 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1367,(R Z5165 u84 84),Z1367,Z1367⟩,⟨Z2237,(R (R Z5822 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u57 Z2943 57),Z7079,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z663,Z4352,Z663,Z663⟩,⟨Z1600,Z5418,Z1600,Z1600⟩,⟨(R u126 Z2388 126),Z6727,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7695 u28 28),(R u1 Z39 1)⟩,⟨Z928,(R (R Z4672 u63 63) u127 127),Z928,Z928⟩,⟨Z1789,(R Z5591 u100 100),Z1789,Z1789⟩,⟨Z2646,(R Z6846 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3760,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2790 62),Z6963,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4111,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1389,(R Z5210 u100 100),Z1389,Z1389⟩,⟨(R Z2264 u12 12),Z5866,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z3020 57),(R Z7133 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4412,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1640,(R Z5448 u100 100),Z1640,Z1640⟩,⟨Z2440,Z6747,Z2440,Z2440⟩,⟨Z3353,(R Z7360 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3618,(R Z7738 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R (R Z4728 u63 63) u127 127),Z989,Z989⟩,⟨Z1834,Z5614,Z1834,Z1834⟩,⟨Z2665,Z6866,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1207,Z1207⟩,⟨Z2161,Z5736,Z2161,Z2161⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z6997 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4170 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1461,Z5244,Z1461,Z1461⟩,⟨Z2310,Z6087,Z2310,Z2310⟩,⟨(R (R Z3094 u28 28) u64 64),Z7161,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4478 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),Z5492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z6768,Z2487,Z2487⟩,⟨Z3412,(R Z7445 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,(R Z7764 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z4953,Z1070,Z1070⟩,⟨(R Z1945 u40 40),(R (R Z5652 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2681,(R Z6891 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z470 76),Z3863,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R (R Z5132 u84 84) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z5772,Z2204,Z2204⟩,⟨(R u104 Z2910 104),Z7034,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z635,Z4218,Z635,Z635⟩,⟨(R u62 Z1516 62),Z5270,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,Z6527,Z2348,Z2348⟩,⟨(R u62 Z3183 62),(R Z7238 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z788,(R (R Z4551 u63 63) u127 127),Z788,Z788⟩,⟨Z1723,(R Z5527 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6789,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3454,Z7586,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7593 u28 28),(R u1 Z7 1)⟩,⟨Z800,Z4570,Z800,Z800⟩,⟨Z1729,Z5533,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6807,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,Z7772,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u18 18),(R Z4967 u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 Z1953 104),(R Z5660 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2686,Z6897,Z2686,Z2686⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3874,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5138 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2220,Z5786,Z2220,Z2220⟩,⟨Z2917,Z7049,Z2917,Z2917⟩⟩,⟨⟨Z647,Z4316,Z647,Z647⟩,⟨Z1558,(R (R Z5291 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u62 Z2360 62),Z6619,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3201 126),(R Z7250 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,Z7628,(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4646 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1762 u100 100),Z5570,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2620,Z6831,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u72 72),Z3735,Z7815,(R Z297 u72 72)⟩,⟨(R u7 Z1139 7),(R Z4991 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),Z6929,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z526 76),Z4072,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1375,(R Z5178 u84 84),Z1375,Z1375⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨(R u121 Z2955 121),Z7104,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z677,(R (R Z4365 u63 63) u127 127),Z677,Z677⟩,⟨(R Z1605 u127 127),Z5429,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2396,Z6732,Z2396,Z2396⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7708,(R u65 Z63 65)⟩,⟨Z956,(R (R Z4691 u63 63) u127 127),Z956,Z956⟩,⟨(R (R Z1814 u100 100) u103 103),Z5598,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2652,Z6852,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z3776,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5710,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6976,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4132 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5227,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2271,Z6039,Z2271,Z2271⟩,⟨(R u57 Z3034 57),Z7146,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4423 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,Z5455,Z1651,Z1651⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6754 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R Z7744 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z4913 u84 84),Z1025,Z1025⟩,⟨(R Z1894 u53 53),Z5625,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2670,Z6873,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z430 65),Z3829,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5109 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2177,(R (R Z5746 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2858,Z7007,Z2858,Z2858⟩⟩,⟨⟨Z609,(R Z4184 u84 84),Z609,Z609⟩,⟨Z1487,(R Z5252 u100 100),Z1487,Z1487⟩,⟨Z2325,Z6319,Z2325,Z2325⟩,⟨Z3116,Z7179,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z748 71),(R Z4496 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2495 104),Z6775,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3425,Z7459,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7601,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4588 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨(R Z2582 u18 18),Z6811,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨Z267,Z3708,Z7779,Z267⟩,⟨(R u82 Z1103 82),Z4973,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1959,(R Z5664 u100 100),Z1959,Z1959⟩,⟨Z2703,Z6909,Z2703,Z2703⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3878,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1341,(R Z5150 u84 84),Z1341,Z1341⟩,⟨Z2224,Z5800,Z2224,Z2224⟩,⟨(R u104 Z2923 104),Z7059,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z652,Z4332,Z652,Z652⟩,⟨(R Z1579 u63 63),Z5300,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2367 62),Z6716,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3301 126),Z7262,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R Z7650 u28 28),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4651,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1767,Z5579,Z1767,Z1767⟩,⟨Z2635,Z6837,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z3741,Z7827,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z4995 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6936 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,⟨Z1379,(R Z5184 u84 84),Z1379,Z1379⟩,⟨Z2247,(R (R Z5852 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u121 Z2962 121),(R Z7118 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z685,(R Z4376 u100 100),Z685,Z685⟩,⟨(R (R Z1628 u28 28) u64 64),Z5438,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2405,(R Z6738 u28 28),Z2405,Z2405⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3609,Z7715,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,Z5605,Z1821,Z1821⟩,⟨Z2658,Z6857,Z2658,Z2658⟩⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,⟨Z1187,(R (R Z5050 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z5715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2815 126),Z6984,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4150 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),(R (R Z5234 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6057,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3058 121),Z7151,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4440,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u94 94),Z5466,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2477 u64 64),Z6758,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3380,Z7427,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3647,(R Z7748 u28 28),(R Z163 u12 12)⟩,⟨Z1051,Z4926,Z1051,Z1051⟩,⟨(R u117 Z1903 117),Z5636,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,Z6883,Z2674,Z2674⟩⟩,⟨⟨Z447,Z3835,Z447,Z447⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5117 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2186 u122 122),Z5754,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2885,Z7018,Z2885,Z2885⟩⟩,⟨⟨Z623,Z4196,Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2336,Z6419,Z2336,Z2336⟩,⟨(R Z3120 u122 122),Z7194,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z758,(R (R (R Z4511 u63 63) u100 100) u127 127),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2503,Z6781,Z2503,Z2503⟩,⟨Z3441,Z7470,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,Z7609,(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4610,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1746,Z5544,Z1746,Z1746⟩,⟨(R u82 Z2590 82),Z6816,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z272,Z3715,Z7797,Z272⟩,⟨(R u82 Z1115 82),Z4980,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u104 Z1965 104),(R Z5670 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6919,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z493,Z3939,Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5158 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,(R (R Z5815 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2939 57),Z7073,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z657,Z4344,Z657,Z657⟩,⟨Z1584,Z5310,Z1584,Z1584⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3305 126),Z7268,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7691 u28 28),Z35⟩,⟨Z919,Z4668,Z919,Z919⟩,⟨Z1773,(R Z5587 u100 100),Z1773,Z1773⟩,⟨Z2643,(R Z6842 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z324 71),Z3757,Z7838,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u62 Z2786 62),Z6943,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4098,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1386,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1386,Z1386⟩,⟨Z2254,Z5860,Z2254,Z2254⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z696,Z4392,Z696,Z696⟩,⟨Z1637,(R Z5445 u100 100),Z1637,Z1637⟩,⟨Z2428,Z6744,Z2428,Z2428⟩,⟨Z3341,(R Z7354 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3615,(R Z7733 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨Z976,Z4722,Z976,Z976⟩,⟨Z1828,Z5609,Z1828,Z1828⟩,⟨Z2662,Z6862,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z402 1),Z3792,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1199,(R Z5063 u84 84),Z1199,Z1199⟩,⟨Z2151,(R (R Z5731 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2832,Z6990,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z592 76),(R Z4166 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z5239,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),Z6071,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3071,Z7156,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R Z4470 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5480 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2482 104),Z6764,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3658,(R Z7753 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u117 Z1058 117),Z4935,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R Z5646 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2678,Z6888,Z2678,Z2678⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3860,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5125 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z5766,Z2194,Z2194⟩,⟨(R (R Z2904 u40 40) u64 64),Z7024,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z629,(R Z4208 u100 100),Z629,Z629⟩,⟨(R u62 Z1509 62),Z5265,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2345 u125 125),Z6499,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7219,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z780 u12 12),Z4524,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1713,(R Z5523 u100 100),Z1713,Z1713⟩,⟨(R u121 Z2535 121),Z6785,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7615,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z4620 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R (R Z5558 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u82 Z2605 82),Z6823,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z293,Z3725,Z7802,Z293⟩,⟨Z1129,Z4986,Z1129,Z1129⟩,⟨Z1975,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1975,Z1975⟩,⟨(R u117 Z2755 117),Z6924,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z518 u12 12),Z4055,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨Z2238,(R (R Z5827 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u57 Z2945 57),Z7080,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z667,Z4359,Z667,Z667⟩,⟨(R Z1601 u127 127),(R Z5419 u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2390 126),Z6728,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,Z7276,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7696 u28 28),(R u1 Z40 1)⟩,⟨Z938,Z4674,Z938,Z938⟩,⟨Z1790,(R Z5592 u100 100),Z1790,Z1790⟩,⟨Z2647,(R Z6847 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z5705 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2792 62),Z6964,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4114,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R Z2266 u12 12),(R (R Z5867 u63 63) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u57 Z3021 57),(R Z7135 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4416,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1641,(R Z5451 u100 100),Z1641,Z1641⟩,⟨(R (R Z2448 u103 103) u127 127),Z6748,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3355,Z7367,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,(R Z7739 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z4731 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨Z2666,Z6867,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z3824,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5089 u84 84),Z1210,Z1210⟩,⟨Z2162,(R (R Z5737 u63 63) u127 127),Z2162,Z2162⟩,⟨(R Z2850 u63 63),(R Z6998 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4172 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1469,Z5245,Z1469,Z1469⟩,⟨Z2316,Z6099,Z2316,Z2316⟩,⟨(R (R Z3097 u28 28) u64 64),Z7167,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4486 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2488 104),(R Z6769 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3666,(R Z7766 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4954 u100 100),Z1076,Z1076⟩,⟨Z1949,(R Z5653 u100 100),Z1949,Z1949⟩,⟨Z2682,Z6892,Z2682,Z2682⟩⟩,⟨⟨(R u90 Z472 90),Z3864,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1276 121),(R (R Z5133 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R (R Z5773 u63 63) u127 127),Z2207,Z2207⟩,⟨Z2911,Z7035,Z2911,Z2911⟩⟩,⟨⟨Z638,Z4223,Z638,Z638⟩,⟨(R u62 Z1520 62),Z5274,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),(R Z6537 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3191 62),Z7240,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z790 76),Z4554,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,(R Z5529 u100 100),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6790,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39391 ok39391)
