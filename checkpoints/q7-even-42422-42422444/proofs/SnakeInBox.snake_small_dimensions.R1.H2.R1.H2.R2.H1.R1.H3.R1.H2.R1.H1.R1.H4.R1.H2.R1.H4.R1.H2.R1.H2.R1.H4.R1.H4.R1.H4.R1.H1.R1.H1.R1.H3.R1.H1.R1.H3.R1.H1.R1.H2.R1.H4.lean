import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16507 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7674701293364533772296) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 7453376426261984362564) (lf 12148056197) (lf 12148056197)) (lf 1712209) (lf 3227927)) (node (node (lf 918820095555379332) (lf 7305793435686459179020) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686353) (lf 16711884953) (lf 3219847)) (node (node (lf 117110136283269) (lf 8191237156723686408214) (lf 117110136283269) (lf 117110136283269)) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 136353133158476)) (node (node (lf 88521223348365) (lf 1071944679627227168) (lf 88521223348365) (lf 88521223348365)) (lf 57730333745223) (lf 141303419363537) (lf 108862389141536))) (node (node (node (lf 1597575) (lf 909801898499457032) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 909835983359918150) (lf 11879620745) (lf 11879620745)) (lf 8855446076609906966728) (lf 3309863)) (node (node (lf 1695903) (lf 7305586274501646270484) (lf 1695903) (lf 1695903)) (lf 828761849185206420) (lf 999920078253867162) (lf 116558434197528)) (node (node (lf 1302679) (lf 6494019610548032061466) (lf 1302679) (lf 1302679)) (lf 1153027620231053472) (lf 61029942616135) (lf 1144037459110920203)) (node (node (lf 10805829787) (lf 972868785957175334) (lf 10805829787) (lf 10805829787)) (lf 972891882211819716) (lf 17181909176) (lf 7231790284410349322248))) (node (node (node (lf 11074084997) (lf 828747003226963980) (lf 11074084997) (lf 11074084997)) (node (lf 1351104630041640972) (lf 1071975465952804952) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 119311307530389) (lf 3309887)) (node (node (lf 14026940557) (lf 999900282278887444) (lf 14026940557) (lf 14026940557)) (lf 12953526425) (lf 12913153249393756454942) (lf 981879282806915083)) (node (node (lf 101715631349909) (lf 909811794104107034) (lf 101715631349909) (lf 101715631349909)) (lf 117111478853827) (lf 15235375275) (lf 1008911881727639616)) (node (node (lf 88521357631641) (lf 7969885249331675054128) (lf 88521357631641) (lf 88521357631641)) (lf 114912724082885) (lf 17249067249) (lf 6272586614173472079880))) (node (node (node (lf 1122313) (lf 7305703363693911605260) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 122060287918278) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 7453178242589612261398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816351084699) (lf 123710025212113) (lf 1144016568389681163)) (node (node (lf 120409073885339) (lf 7674701306558673305632) (lf 120409073885339) (lf 120409073885339)) (lf 8412670170696942895236) (lf 69826572574823) (lf 136354475704416)) (node (node (lf 2886000675) (lf 999907981276201030) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3260681) (lf 7674593206973476683784)))) (node (node (node (node (lf 155659) (lf 7969876220142187741192) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 891820485338775620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62127843418185) (lf 3424537)) (node (node (lf 253963) (lf 7674737324360576057356) (lf 253963) (lf 253963)) (lf 12550840499) (lf 9150593986187708924056) (lf 3408255)) (node (node (lf 7822230218758660702340) (lf 8191246163922941165590) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 175926223028256) (lf 15369789635) (lf 131955623518320)) (node (node (lf 990879889489084564) (lf 7674737337554715590692) (lf 990879889489084564) (lf 990879889489084564)) (lf 57729796874309) (lf 1153054011731837136) (lf 12349390886))) (node (node (node (lf 873787397950718084) (lf 8191327221019652587528) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882275464) (lf 8191327255104513048646) (lf 101166882275464) (lf 101166882275464)) (lf 8855446076609906933904) (lf 3309867)) (node (node (lf 2214731789) (lf 828750302298767380) (lf 2214731789) (lf 2214731789)) (lf 12819259543) (lf 14832853205) (lf 1035911484024225803)) (node (node (lf 48929945346069) (lf 7453277323980437848090) (lf 48929945346069) (lf 48929945346069)) (lf 5033746499) (lf 131407143297191) (lf 1080990361923141643)) (node (node (lf 10671579287) (lf 909828291207708714) (lf 10671579287) (lf 10671579287)) (lf 972891882211803272) (lf 2105565) (lf 7969660047360073564168))) (node (node (node (lf 11074183301) (lf 6493974566855176880140) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 121510330671253) (lf 3547567)) (node (node (lf 14027071633) (lf 7453376399873705295892) (lf 14027071633) (lf 14027071633)) (lf 12953526453) (lf 17114603743) (lf 105565196386315)) (node (node (lf 6789122479188201341064) (lf 7674638256163890004000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 125908377182403) (lf 129757540335786) (lf 1008918478797406284)) (node (node (lf 106113677893777) (lf 972874283515314224) (lf 106113677893777) (lf 106113677893777)) (lf 112713566560397) (lf 17249018081) (lf 6125039683181291503624))) (node (node (node (lf 13490135177) (lf 792710507210866700) (lf 13490135177) (lf 13490135177)) (lf 16040452267) (lf 122059885166742) (lf 3318163)) (node (node (lf 86321931657363) (lf 7674566193072293806102) (lf 86321931657363) (lf 86321931657363)) (lf 1564735) (lf 141302345490641) (lf 981890277923356683)) (node (node (lf 981886983952621714) (lf 7305793446681575456800) (lf 981886983952621714) (lf 981886983952621714)) (lf 12027736546106338197510) (lf 16175194319) (lf 125358554284104)) (node (node (lf 15235063971) (lf 999913478834339920) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 3244301) (lf 7231916385199915925512)))) (node (node (node (node (lf 548899) (lf 7453376393276635529224) (lf 548899) (lf 548899)) (node (lf 1433767) (lf 936856481612562500) (lf 1433767) (lf 1433767)) (lf 123709085573321) (lf 3293467)) (node (node (lf 1187975) (lf 8191291194421656813580) (lf 1187975) (lf 1187975)) (lf 1466531) (lf 190221619118106) (lf 123154362793995)) (node (node (lf 10256524826167014998022) (lf 972859989864153110) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115691389089) (lf 1859779) (lf 1035947767908483083)) (node (node (lf 1302559) (lf 7305793449980110340134) (lf 1302559) (lf 1302559)) (lf 57729259970569) (lf 1153054011731607728) (lf 5682227753418909384712))) (node (node (node (lf 2483101701) (lf 1071931485487693832) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 1071965570348154950) (lf 12550791339) (lf 12550791339)) (lf 14295916739) (lf 3506477)) (node (node (lf 3288473609) (lf 7305658332095684329492) (lf 3288473609) (lf 3288473609)) (lf 101167016493206) (lf 15101305037) (lf 1143997876691730443)) (node (node (lf 18143619751945) (lf 7453340374375221149722) (lf 18143619751945) (lf 18143619751945)) (lf 15235326147) (lf 1071983720075411622) (lf 136355549077616)) (node (node (lf 14966841503) (lf 891806191687614506) (lf 14966841503) (lf 14966841503)) (lf 14698520779) (lf 69826438225983) (lf 6124994647185017716744))) (node (node (node (lf 73735) (lf 8781370831999322030092) (lf 73735) (lf 73735)) (lf 3288719399) (lf 990910679573102740) (lf 3260743)) (node (node (lf 10134659219) (lf 891794097059708948) (lf 10134659219) (lf 10134659219)) (lf 16711688377) (lf 9371954918371161129118) (lf 126455917625355)) (node (node (lf 7969822190145161560200) (lf 882806692772347936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 117111478853765) (lf 1941677) (lf 126458065748070)) (node (node (lf 123708011454609) (lf 936853188446388286) (lf 123708011454609) (lf 123708011454609)) (lf 121510062301325) (lf 17248821441) (lf 7674566185375712411656))) (node (node (node (lf 352267) (lf 936849886958714892) (lf 352267) (lf 352267)) (lf 11215908654132681342992) (lf 14564368585) (lf 3285391)) (node (node (lf 117110136283283) (lf 747680008495218710) (lf 117110136283283) (lf 117110136283283)) (lf 12953575599) (lf 123709890961569) (lf 1080969471201902603)) (node (node (lf 18143888187405) (lf 7674737335355692335136) (lf 18143888187405) (lf 18143888187405)) (lf 1646665) (lf 9372026984762097385646) (lf 16644866260)) (node (node (lf 8338730055520019054755) (lf 130854232637544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14966989007) (lf 3244303) (lf 891813890416492552)))) (node (node (node (node (lf 1335429) (lf 891787499989942280) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 1071964470836527172) (lf 11208532105) (lf 11208532105)) (lf 132506252353737) (lf 3522845)) (node (node (lf 1302663) (lf 8781650055176219508748) (lf 1302663) (lf 1302663)) (lf 99517816152213) (lf 122610245066907) (lf 774702701744422923)) (node (node (lf 10268893331) (lf 7305631313796454940698) (lf 10268893331) (lf 10268893331)) (lf 141300197695649) (lf 129757741858980) (lf 1035951066443415563)) (node (node (lf 2080595991) (lf 7969885243834116915238) (lf 2080595991) (lf 2080595991)) (lf 57730333745161) (lf 1728691) (lf 7969624018563054534664))) (node (node (node (lf 2483200005) (lf 675616916899020812) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 8781623070961850581072) (lf 26941055131661) (lf 26941055131661)) (lf 1728659) (lf 3391803)) (node (node (lf 5436219409) (lf 891813891221798932) (lf 5436219409) (lf 5436219409)) (lf 1515701) (lf 14832738461) (lf 1035913683047514123)) (node (node (lf 10330573015638421438472) (lf 7969885237237047148570) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 14161633475) (lf 15906660523) (lf 864790094971142172)) (node (node (lf 53330676293661) (lf 7305766433879904206896) (lf 53330676293661) (lf 53330676293661)) (lf 1679437) (lf 140754603065566) (lf 7674521149379438624776))) (node (node (node (lf 1122439) (lf 828755799320117260) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14564253847) (lf 3375437)) (node (node (lf 10403111059) (lf 972858890352525332) (lf 10403111059) (lf 10403111059)) (lf 34638576050203) (lf 53332689952801) (lf 139650057355275)) (node (node (lf 102815008792731) (lf 972878685319921696) (lf 102815008792731) (lf 102815008792731)) (lf 125908377182341) (lf 15906676941) (lf 125358956773466)) (node (node (lf 8265006124671624773776) (lf 107764488405060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8707854109071898132676) (lf 3482023) (lf 7969732104954111623176))) (node (node (node (lf 112710479126669) (lf 7453340366678639755276) (lf 112710479126669) (lf 112710479126669)) (lf 16174686381) (lf 16711950553) (lf 3482023)) (node (node (lf 117110136316053) (lf 972878684648833046) (lf 117110136316053) (lf 117110136316053)) (lf 12819325087) (lf 141302345441441) (lf 1035937872303685643)) (node (node (lf 88521223397517) (lf 7969930276531855818784) (lf 88521223397517) (lf 88521223397517)) (lf 40136939708425) (lf 62129856716849) (lf 93468823470106)) (node (node (lf 15369281699) (lf 891817186803892286) (lf 15369281699) (lf 15369281699)) (lf 16040714443) (lf 3195157) (lf 999900281473581064))))) (node (node (node (node (node (lf 155653) (lf 855758702970912776) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 7674737355146901635140) (lf 15369412773) (lf 15369412773)) (lf 53331750412361) (lf 3277079)) (node (node (lf 918828891648401540) (lf 7674728317161321299980) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607889) (lf 123709622493385) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 882787997316579350) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1581121) (lf 9445746396616225063072) (lf 15302557831)) (node (node (lf 121506840682645) (lf 936849888569327652) (lf 121506840682645) (lf 121506840682645)) (lf 48933166964745) (lf 132507191877809) (lf 114359947362336))) (node (node (node (lf 1335443) (lf 7969930263337716285448) (lf 1335443) (lf 1335443)) (node (lf 101166882275492) (lf 7969930297422576746566) (lf 101166882275492) (lf 101166882275492)) (lf 8265082710607389065360) (lf 3326247)) (node (node (lf 1695919) (lf 675621314945531924) (lf 1695919) (lf 1695919)) (lf 101167217803412) (lf 999920078253801626) (lf 1008889888475185176)) (node (node (lf 1253401) (lf 828755800259641370) (lf 1253401) (lf 1253401)) (lf 1153027619828400288) (lf 61029942616103) (lf 126459138850827)) (node (node (lf 10805829783) (lf 999890383721447462) (lf 10805829783) (lf 10805829783)) (lf 7969930299079227113608) (lf 140754200232120) (lf 7305577260705321746440))) (node (node (node (lf 10000375941) (lf 7305604284502109274124) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1071978764487688286) (lf 97318390292645) (lf 97318390292645)) (lf 121510599237829) (lf 3350935)) (node (node (lf 10805715081) (lf 101165002719252) (lf 10805715081) (lf 10805715081)) (lf 1515673) (lf 15101321435) (lf 1008900880973791243)) (node (node (lf 119307817394325) (lf 8781397864592202580000) (lf 119307817394325) (lf 119307817394325)) (lf 125907571876035) (lf 130857723248842) (lf 116561655791688)) (node (node (lf 106113677910173) (lf 891809490222497840) (lf 106113677910173) (lf 106113677910173)) (lf 114912724082829) (lf 17249067233) (lf 828747002958528520))) (node (node (node (lf 9739988966106397196292) (lf 7674638245168773726220) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 122060287918230) (lf 3473755)) (node (node (lf 1220629) (lf 6125039690877872898070) (lf 1220629) (lf 1220629)) (lf 104466155454634) (lf 123710025179345) (lf 918839882200645643)) (node (node (lf 120409073868947) (lf 7969849211738563002400) (lf 120409073868947) (lf 120409073868947)) (lf 8412670172895966150788) (lf 13503521126143398363182) (lf 1144037462735044704)) (node (node (lf 11208532131) (lf 108864000032838) (lf 11208532131) (lf 11208532131)) (lf 6376005711) (lf 3293449) (lf 7969741112153366380552)))) (node (node (node (node (lf 286731) (lf 8191237149027105013768) (lf 286731) (lf 286731)) (node (lf 1324083581831888902) (lf 8781541999571487998020) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 62128917192781) (lf 3195163)) (node (node (lf 385035) (lf 7969885229540465754124) (lf 385035) (lf 385035)) (lf 12148170915) (lf 1794139) (lf 3473791)) (node (node (lf 7822230220957683957892) (lf 891795196571336726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1441187619047604256) (lf 15369789603) (lf 16644735111)) (node (node (lf 990879889489084556) (lf 8191246171619522560036) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535120437257) (lf 1153054011731837104) (lf 13154189380))) (node (node (node (lf 1089541) (lf 972852293282758664) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 972886378143219782) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8855446076609772716176) (lf 3375405)) (node (node (lf 3288473613) (lf 7305631310497920057364) (lf 3288473613) (lf 3288473613)) (lf 12819161239) (lf 14832853197) (lf 1080947482513244184)) (node (node (lf 18143619768329) (lf 891813891624452122) (lf 18143619768329) (lf 18143619768329)) (lf 13356277955) (lf 130857387704486) (lf 136354877988966)) (node (node (lf 12819095707) (lf 936849888971980842) (lf 12819095707) (lf 12819095707)) (lf 99739700883462732043010058) (lf 1941725) (lf 8191020976244990836744))) (node (node (node (lf 13221666949) (lf 828750301761896460) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907596) (lf 990910679573217476) (lf 3162439)) (node (node (lf 14027202705) (lf 7674737328758622568468) (lf 14027202705) (lf 14027202705)) (lf 12416622745) (lf 15101321375) (lf 109963243479112)) (node (node (lf 7969714099905612644488) (lf 7969786161343779700768) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 117111747322053) (lf 1974509) (lf 119860995981402)) (node (node (lf 123705863938193) (lf 8781623053369664536624) (lf 123705863938193) (lf 123705863938193)) (lf 121510062301381) (lf 17249018049) (lf 828750301493461000))) (node (node (node (lf 7379382255801213173892) (lf 882806691430170636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 1777753) (lf 3342687)) (node (node (lf 99516071190675) (lf 8191075027137100775446) (lf 99516071190675) (lf 99516071190675)) (lf 69823350956091) (lf 123710025113761) (lf 1008911876090232843)) (node (node (lf 1286173) (lf 7674728328156437577760) (lf 1286173) (lf 1286173)) (lf 13490512067) (lf 16175194287) (lf 136353670561864)) (node (node (lf 11476983971) (lf 114361558171728) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 3260685) (lf 7305703361494888349704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674737322161552801800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1892519) (lf 8191327254005001420868) (lf 1892519) (lf 1892519)) (lf 132505178595529) (lf 3375389)) (node (node (lf 1302673) (lf 8781587004781436207116) (lf 1302673) (lf 1302673)) (lf 1466515) (lf 122610379350219) (lf 126452897726475)) (node (node (lf 1252013892092182534) (lf 999881587628425238) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 106115691323553) (lf 1859747) (lf 1080983764853276683)) (node (node (lf 2214846491) (lf 7674728331454972461094) (lf 2214846491) (lf 2214846491)) (lf 57730333810761) (lf 1153054011597390000) (lf 5903588682303826657288))) (node (node (node (lf 4630585349) (lf 7305577262904345001996) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 8191291228506517274698) (lf 12550758563) (lf 12550758563)) (lf 14295916691) (lf 3211569)) (node (node (lf 5435957257) (lf 747678908983590932) (lf 5435957257) (lf 5435957257)) (lf 104465954029718) (lf 15101304989) (lf 98966515712011)) (node (node (lf 48930482233365) (lf 7305793443383040573466) (lf 48930482233365) (lf 48930482233365)) (lf 13624729795) (lf 62129454243913) (lf 1144046255204073483)) (node (node (lf 1318945) (lf 909828291610361904) (lf 1318945) (lf 1318945)) (lf 14698537163) (lf 210015244632126) (lf 828744803935240200))) (node (node (node (lf 188423) (lf 828752500785184780) (lf 188423) (lf 188423)) (lf 4228259887) (lf 14564352199) (lf 3293511)) (node (node (lf 10403094675) (lf 8781541973183208931348) (lf 10403094675) (lf 10403094675)) (lf 136902151184537) (lf 1843297) (lf 131953475846155)) (node (node (lf 85231410240267290920763402) (lf 891813892027105312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 125907571875973) (lf 16175177957) (lf 131955623886960)) (node (node (lf 7084274890716363292816) (lf 972881985465417790) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 130306155323533) (lf 3195139) (lf 7969714090555602108424))) (node (node (node (lf 614411) (lf 972878683977744396) (lf 614411) (lf 614411)) (lf 11216124826914795126800) (lf 16711885013) (lf 3342703)) (node (node (lf 99516339658901) (lf 882806692101259286) (lf 99516339658901) (lf 99516339658901)) (lf 12953575583) (lf 123709890896033) (lf 136352327852096)) (node (node (lf 1279039888305635340) (lf 7969885240535582031904) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 44535120453701) (lf 1974385) (lf 9127657480)) (node (node (lf 1351717) (lf 7305793463174249873470) (lf 1351717) (lf 1351717)) (lf 16040730831) (lf 3260687) (lf 909828288926007304)))) (node (node (node (node (lf 1597573) (lf 8781541966586139164680) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 7674755370644922777670) (lf 12416589991) (lf 12416589991)) (lf 123709085524113) (lf 3244321)) (node (node (lf 1433735) (lf 1071933684510949388) (lf 1433735) (lf 1433735)) (lf 101716973625493) (lf 122610245001371) (lf 837753097467133963)) (node (node (lf 1253527) (lf 7453205266386399789082) (lf 1253527) (lf 1253527)) (lf 141300197630113) (lf 1062975421309026468) (lf 1080987064931844192)) (node (node (lf 4228112411) (lf 8191246172719034187814) (lf 4228112411) (lf 4228112411)) (lf 114912455614661) (lf 15168323762) (lf 5682263782215928414216))) (node (node (node (lf 4630683653) (lf 6125012663782550487052) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 999913473465630800) (lf 24741897609229) (lf 24741897609229)) (lf 14698569923) (lf 3473723)) (node (node (lf 9731940489) (lf 909828289731313684) (lf 9731940489) (lf 9731940489)) (lf 12416622745) (lf 8265136760400524181660) (lf 98967589584907)) (node (node (lf 119307280507029) (lf 891797395594592282) (lf 119307280507029) (lf 119307280507029)) (lf 15235375299) (lf 15906463915) (lf 125358553923612)) (node (node (lf 53328528744465) (lf 7674728336952530599984) (lf 53328528744465) (lf 53328528744465)) (lf 12248998395249496195084) (lf 140754603065534) (lf 7969669054559328321544))) (node (node (node (lf 1237127) (lf 7305676342096147333132) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 14967005383) (lf 3457357)) (node (node (lf 14161207443) (lf 999880488116797460) (lf 14161207443) (lf 14161207443)) (lf 1414164371814563866) (lf 53332287299617) (lf 864793387331960843)) (node (node (lf 120407194837147) (lf 999900283084193824) (lf 120407194837147) (lf 120407194837147)) (lf 8412670172896167502018) (lf 15906676909) (lf 125359359426656)) (node (node (lf 8265006124671624741008) (lf 909835988728627270) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8707854107422429315212) (lf 3178761) (lf 828753600028393480))) (node (node (node (lf 112710479093893) (lf 7674701295563557027852) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833297) (lf 15101272217) (lf 3252619)) (node (node (lf 99516339626117) (lf 101165136936982) (lf 99516339626117) (lf 99516339626117)) (lf 17114325179) (lf 141302345375905) (lf 136352864723016)) (node (node (lf 121506840682651) (lf 8191291205416773091360) (lf 121506840682651) (lf 121506840682651)) (lf 48933703852103) (lf 62129454063665) (lf 111061009776666)) (node (node (lf 12148121765) (lf 7969930293024530235454) (lf 12148121765) (lf 12148121765)) (lf 14966972615) (lf 3227925) (lf 101164197412872))))) (node (node (node (node (node (lf 286725) (lf 7305793433487435923464) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 7969885260326791331908) (lf 15369281669) (lf 15369281669)) (lf 62127843434569) (lf 3293463)) (node (node (lf 139275) (lf 882782499758440460) (lf 139275) (lf 139275)) (lf 8855301943827497320592) (lf 136904298930389) (lf 3359103)) (node (node (lf 7822122132367603810436) (lf 7674737329858134196246) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738356162593) (lf 15504023779) (lf 126458065379430)) (node (node (lf 121506840682637) (lf 7305793448880598712356) (lf 121506840682637) (lf 121506840682637)) (lf 57729259986953) (lf 132507057660081) (lf 10738270240))) (node (node (node (lf 1597587) (lf 8191291192222633558024) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 8191291226307494019142) (lf 96768164659336) (lf 96768164659336)) (lf 8855378520966094717072) (lf 3195179)) (node (node (lf 927837191354318982) (lf 828747003763834900) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819308711) (lf 990912328639266970) (lf 1008889885857349643)) (node (node (lf 18143619768341) (lf 7453250302382673575962) (lf 18143619768341) (lf 18143619768341)) (lf 4765294659) (lf 57731273252903) (lf 16644866183)) (node (node (lf 12819112095) (lf 8781650069469870669862) (lf 12819112095) (lf 12819112095)) (lf 936859236700815496) (lf 16711876792) (lf 7453151213295266594824))) (node (node (node (lf 11074117765) (lf 693631315408535564) (lf 11074117765) (lf 11074117765)) (lf 97318390292621) (lf 121510599237781) (lf 3408193)) (node (node (lf 14026940553) (lf 7305793440084505690132) (lf 14026940553) (lf 14026940553)) (lf 2039993) (lf 140202833862875) (lf 1035922479140667403)) (node (node (lf 119309428007061) (lf 828755800662294560) (lf 119309428007061) (lf 119309428007061)) (lf 117111747289283) (lf 130857723248810) (lf 1008916279774150728)) (node (node (lf 123705863954589) (lf 7969930285327948841008) (lf 123705863954589) (lf 123705863954589)) (lf 121509793849541) (lf 17249067201) (lf 7305604282303086018568))) (node (node (node (lf 79791760533807327459983364) (lf 7969786150348663422988) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 118761350283414) (lf 3490139)) (node (node (lf 10182728842672787832836) (lf 828750302432985110) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 104466155454618) (lf 141302345490649) (lf 116561118552128)) (node (node (lf 837756402579759250) (lf 8191210140623480274976) (lf 837756402579759250) (lf 837756402579759250)) (lf 8412670172896167501956) (lf 16175194343) (lf 16644866228)) (node (node (lf 11476967587) (lf 111063023288394) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3178765) (lf 747672311913824264)))) (node (node (node (node (lf 548875) (lf 882780300735184904) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 7969930296323065118788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62128917192777) (lf 3244315)) (node (node (lf 647179) (lf 891789699013197836) (lf 647179) (lf 647179)) (lf 12148170899) (lf 52232909840411) (lf 83571943604235)) (node (node (lf 7822230220957885309060) (lf 8191291199919214952470) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 175926222913568) (lf 1892579) (lf 139652204838923)) (node (node (lf 990878240020267148) (lf 891802893152731172) (lf 990878240020267148) (lf 990878240020267148)) (lf 57730333745221) (lf 1085498367919390896) (lf 13959495760))) (node (node (node (lf 872488965) (lf 8781623031379431981064) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 999907975907491910) (lf 11745468587) (lf 11745468587)) (lf 1745107) (lf 3391789)) (node (node (lf 5435957261) (lf 7674566191972782178324) (lf 5435957261) (lf 5435957261)) (lf 104465954128038) (lf 14832853149) (lf 1080947480969019403)) (node (node (lf 48930482233367) (lf 909828290133966874) (lf 48930482233367) (lf 48930482233367)) (lf 13624713411) (lf 127008761233574) (lf 136354877718539)) (node (node (lf 14966579355) (lf 999900283755282474) (lf 14966579355) (lf 14966579355)) (lf 12175202411205714526218) (lf 17181802716) (lf 666607518621007880))) (node (node (node (lf 13221798021) (lf 7010483400919983849484) (lf 13221798021) (lf 13221798021)) (lf 1062946280693858444) (lf 990910679573217428) (lf 3211591)) (node (node (lf 1543675923) (lf 7969885233938512265236) (lf 1543675923) (lf 1543675923)) (lf 16711622837) (lf 140202833862863) (lf 14228553863)) (node (node (lf 7969822190145161576596) (lf 792721502327144480) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 125907840344261) (lf 1941733) (lf 123159530864736)) (node (node (lf 123708011454621) (lf 999895881279586352) (lf 123708011454621) (lf 123708011454621)) (lf 130306155323589) (lf 17248952545) (lf 7231844327605877866504))) (node (node (node (lf 106507) (lf 891813890684928012) (lf 106507) (lf 106507)) (lf 1450033) (lf 53332287234073) (lf 3440993)) (node (node (lf 99516339626131) (lf 720658410730946582) (lf 99516339626131) (lf 99516339626131)) (lf 11732696719620923834398) (lf 141302345490593) (lf 1035933476472012864)) (node (node (lf 18143888236565) (lf 8191237162221244547104) (lf 18143888236565) (lf 18143888236565)) (lf 13893181639) (lf 140203907735783) (lf 125359359688800)) (node (node (lf 12013887651) (lf 1071971072872398928) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 3293453) (lf 7969786148149640167432)))) (node (node (node (node (lf 1106053) (lf 7969885227341442498568) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 972885278631592004) (lf 11879637157) (lf 11879637157)) (lf 132505178579145) (lf 3473693)) (node (node (lf 1433745) (lf 8781623033578455236620) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 122610379350171) (lf 131950455947275)) (node (node (lf 1252017190694215686) (lf 1071939182069088278) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 106115288670369) (lf 125909316706469) (lf 125359358738443)) (node (node (lf 2214846487) (lf 882796793409601574) (lf 2214846487) (lf 2214846487)) (lf 48933703852041) (lf 1859795) (lf 828739306377019400))) (node (node (node (lf 1409392645) (lf 666609717644263436) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654370) (lf 972888577166475338) (lf 837765199746654370) (lf 837765199746654370)) (lf 1794259) (lf 3309873)) (node (node (lf 3288604689) (lf 7305703368091958116372) (lf 3288604689) (lf 3288604689)) (lf 104465551376534) (lf 14832804045) (lf 1008892087498440732)) (node (node (lf 48929945329673) (lf 7453376403172240179226) (lf 48929945329673) (lf 48929945329673)) (lf 14161600707) (lf 16040960203) (lf 116560313384984)) (node (node (lf 35736342732825) (lf 936849889374634032) (lf 35736342732825) (lf 35736342732825)) (lf 14698504387) (lf 210015244501054) (lf 7231799291609604079624))) (node (node (node (lf 319495) (lf 7305658327697637818380) (lf 319495) (lf 319495)) (lf 7449485359) (lf 14564352151) (lf 3162443)) (node (node (lf 12013707411) (lf 909808495569223700) (lf 12013707411) (lf 12013707411)) (lf 16711622809) (lf 53332690018385) (lf 16644472967)) (node (node (lf 85232590831888008332066826) (lf 909828290536620064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 125908377247941) (lf 16175177933) (lf 16644735156)) (node (node (lf 8264866511433774596240) (lf 891820490707484740) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 121509793800333) (lf 3252619) (lf 720650714149552136))) (node (node (node (lf 80999653353768227677749252) (lf 999900281742016524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132504104607919) (lf 14564368537) (lf 3375473)) (node (node (lf 117108525703317) (lf 891813891356016662) (lf 117108525703317) (lf 117108525703317)) (lf 17114341567) (lf 141302345441489) (lf 1144019866924613643)) (node (node (lf 1279038238836817932) (lf 8191246169420499304480) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 48933166964805) (lf 62129856913489) (lf 81373255860236)) (node (node (lf 11611185315) (lf 7674737351848366751806) (lf 11611185315) (lf 11611185315)) (lf 13893198023) (lf 3293455) (lf 936849886690279432)))) (node (node (node (node (lf 1204359) (lf 7674755336560062316552) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 7969903275824812474438) (lf 11879637129) (lf 11879637129)) (lf 132505178546321) (lf 3277089)) (node (node (lf 1695879) (lf 6124994653782087483412) (lf 1695879) (lf 1695879)) (lf 101167217918116) (lf 120410684874907) (lf 864774695634010123)) (node (node (lf 10671546515) (lf 6272640667264605274138) (lf 10671546515) (lf 10671546515)) (lf 1153027620231119024) (lf 129757741613220) (lf 1080987063388209163)) (node (node (lf 4228112407) (lf 891803992664358950) (lf 4228112407) (lf 4228112407)) (lf 119310502125705) (lf 141303956054201) (lf 6124985639985762959368))) (node (node (node (lf 9463472261) (lf 6272586616372495335436) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8781650092559614853200) (lf 26941055082509) (lf 26941055082509)) (lf 14698569875) (lf 3506491)) (node (node (lf 10805715085) (lf 936849887495585812) (lf 10805715085) (lf 10805715085)) (lf 16711622837) (lf 1826911) (lf 918828887084204043)) (node (node (lf 88520954929289) (lf 7969903251635556663322) (lf 88520954929289) (lf 88520954929289)) (lf 8338874188302428700867) (lf 16040878251) (lf 1008905284121002028)) (node (node (lf 53330676293657) (lf 882802290967740464) (lf 53330676293657) (lf 53330676293657)) (lf 1495239061920104460) (lf 140754602934462) (lf 675614717875765256))) (node (node (node (lf 1368199) (lf 8191120057635816423436) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 14967005335) (lf 3490125)) (node (node (lf 12013756563) (lf 1071938082557460500) (lf 12013756563) (lf 12013756563)) (lf 172627285327898) (lf 12986944728738332016672) (lf 1035930175722176523)) (node (node (lf 102814874558611) (lf 101165808025632) (lf 102814874558611) (lf 102814874558611)) (lf 7822338331541218279556) (lf 15906480301) (lf 1035951071677956192)) (node (node (lf 8265006124671490523280) (lf 936857586492899398) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8707854109071898083468) (lf 3211529) (lf 7231871349203642138632))) (node (node (node (lf 112711552966797) (lf 7969849200743446724620) (lf 112711552966797) (lf 112711552966797)) (lf 12953460881) (lf 16711885001) (lf 3449251)) (node (node (lf 117108525670533) (lf 7305793441184017317910) (lf 117108525670533) (lf 117108525670533)) (lf 140200551866543) (lf 9445746397716005191888) (lf 1035940071326973963)) (node (node (lf 86322065875085) (lf 936836690403262496) (lf 86322065875085) (lf 86322065875085)) (lf 57729796874311) (lf 1657386792662138960) (lf 114359544709146)) (node (node (lf 11611185285) (lf 8191291221909447508030) (lf 11611185285) (lf 11611185285)) (lf 16040714439) (lf 3162391) (lf 1071957875511640072))))) (node (node (node (node (node (lf 548869) (lf 7674728314962298044424) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 8191246189211708604484) (lf 125906229502117) (lf 125906229502117)) (lf 53331750395977) (lf 3326231)) (node (node (lf 253969) (lf 7453376395475658784780) (lf 253969) (lf 253969)) (lf 1482931) (lf 136903762026697) (lf 3383707)) (node (node (lf 7822230220957885309074) (lf 7969885235038023893014) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 175926223028272) (lf 1876195) (lf 126458065109003)) (node (node (lf 720662262378037388) (lf 7674728330355460833316) (lf 720662262378037388) (lf 720662262378037388)) (lf 48933703852101) (lf 141303419117745) (lf 130852622024736))) (node (node (node (lf 1597603) (lf 936823496263729160) (lf 1597603) (lf 1597603)) (node (lf 101166211170440) (lf 936857581124190278) (lf 101166211170440) (lf 101166211170440)) (lf 8855446076609906966672) (lf 3244331)) (node (node (lf 1140957193) (lf 6125039689778361270292) (lf 1140957193) (lf 1140957193)) (lf 12819308695) (lf 15101305051) (lf 1035911486239457304)) (node (node (lf 13745439023113) (lf 828759098794573850) (lf 13745439023113) (lf 13745439023113)) (lf 5033730115) (lf 61029808136231) (lf 139653278580747)) (node (node (lf 14966595743) (lf 7305703380186586021930) (lf 14966595743) (lf 14966595743)) (lf 972888033719779464) (lf 2105581) (lf 7674512142180183867400))) (node (node (node (lf 13221601413) (lf 8781343810401557757964) (lf 13221601413) (lf 13221601413)) (lf 97318390243469) (lf 119311307415701) (lf 3473729)) (node (node (lf 11879587985) (lf 882786897804951572) (lf 11879587985) (lf 11879587985)) (lf 16711622809) (lf 15101321423) (lf 1144008871808172043)) (node (node (lf 119309428072601) (lf 8191120068630932701216) (lf 119309428072601) (lf 119309428072601)) (lf 125907840311491) (lf 130857723052202) (lf 136352865091656)) (node (node (lf 88521223381137) (lf 8191291214212866113584) (lf 88521223381137) (lf 88521223381137)) (lf 130305886871749) (lf 17249018097) (lf 693629116385280008))) (node (node (node (lf 9740205138888510980100) (lf 8191147079233580695564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226795) (lf 122060287819926) (lf 3539291)) (node (node (lf 1243008891927830532) (lf 7305631311597431685142) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 102816283967642) (lf 123710025179297) (lf 116561117970443)) (node (node (lf 981871590655615122) (lf 8781505950983259668512) (lf 981871590655615122) (lf 981871590655615122)) (lf 12027628456416746422278) (lf 17114734831) (lf 125358554218560)) (node (node (lf 12013838499) (lf 972891881070067792) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 3195149) (lf 7305676339897124077576)))) (node (node (node (node (lf 286739) (lf 8781532959386884407304) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 8191291225207982391364) (lf 1368227) (lf 1368227)) (lf 53331750363153) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 8781541968785162420236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1532083) (lf 1558297154224209946) (lf 112159246352395)) (node (node (lf 10256524826167014998022) (lf 936831192845123606) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106115691389105) (lf 15504007363) (lf 1008926172358901850)) (node (node (lf 990879889489035404) (lf 101166210678822) (lf 990879889489035404) (lf 990879889489035404)) (lf 48933166948361) (lf 9445818464107209818288) (lf 5534653800828964536328))) (node (node (node (lf 1409359877) (lf 999873891047030792) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 8781650087062056714310) (lf 12550774955) (lf 12550774955)) (lf 14698586323) (lf 3457325)) (node (node (lf 2214731785) (lf 720657311219318804) (lf 2214731785) (lf 2214731785)) (lf 104465954128022) (lf 15101305045) (lf 136349643497496)) (node (node (lf 48929945346057) (lf 936849887898239002) (lf 48929945346057) (lf 48929945346057)) (lf 14161584323) (lf 130857387475110) (lf 1144040757645852683)) (node (node (lf 12819095703) (lf 7674737340853250474026) (lf 12819095703) (lf 12819095703)) (lf 13758980291) (lf 2089087) (lf 5903633718300100444168))) (node (node (node (lf 1105927) (lf 7305631306099873546252) (lf 1105927) (lf 1105927)) (lf 3288719403) (lf 990909030104334484) (lf 3227975)) (node (node (lf 1812127763) (lf 8191246162823429537812) (lf 1812127763) (lf 1812127763)) (lf 12953526425) (lf 140202833862815) (lf 15302295563)) (node (node (lf 7969822190145161576584) (lf 8781442900588476366880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 125908377215173) (lf 1941709) (lf 15302557876)) (node (node (lf 123708011454617) (lf 909831590682116158) (lf 123708011454617) (lf 123708011454617)) (lf 114912724033677) (lf 17248952513) (lf 7305631303900850290696))) (node (node (node (lf 221195) (lf 909828289194442764) (lf 221195) (lf 221195)) (lf 62126769446957) (lf 15101272277) (lf 3514795)) (node (node (lf 117108525670547) (lf 7305658333195195957270) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117051) (lf 123709890961617) (lf 1035933474257109003)) (node (node (lf 15944730714125) (lf 882793494874718240) (lf 15944730714125) (lf 15944730714125)) (lf 8486430125394151096454) (lf 17114718439) (lf 131956697890928)) (node (node (lf 15235113123) (lf 118759604682840) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 3162383) (lf 882806691161735176)))) (node (node (node (node (lf 1204357) (lf 8191246156226359771144) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 999906876395864132) (lf 12416508069) (lf 12416508069)) (lf 132506252353741) (lf 3490077)) (node (node (lf 1695889) (lf 999876090070286348) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 122610245066955) (lf 702645113813434392)) (node (node (lf 1252017190627065862) (lf 6272613645666841002010) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 141300197695665) (lf 129757741859012) (lf 1035951068658057312)) (node (node (lf 6375612447) (lf 7674737338654227218470) (lf 6375612447) (lf 6375612447)) (lf 57729796874249) (lf 1859763) (lf 7305541231908302716936))) (node (node (node (lf 2483134469) (lf 7305586270103599759372) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 972891875701358672) (lf 1417261) (lf 1417261)) (lf 1728707) (lf 3359035)) (node (node (lf 5436088337) (lf 792714905257377812) (lf 5436088337) (lf 5436088337)) (lf 12953526453) (lf 14832803997) (lf 1035913685262712860)) (node (node (lf 48930482233353) (lf 7674737332057157451802) (lf 48930482233353) (lf 48930482233353)) (lf 15235342531) (lf 16040960171) (lf 136351522684952)) (node (node (lf 53328528777241) (lf 972878686393663536) (lf 53328528777241) (lf 53328528777241)) (lf 981897982156300482) (lf 140203773386943) (lf 7305586267904576503816))) (node (node (node (lf 581639) (lf 8781397853597086302220) (lf 581639) (lf 581639)) (lf 3154468903) (lf 14967054487) (lf 3195211)) (node (node (lf 14161191059) (lf 936830093333495828) (lf 14161191059) (lf 14161191059)) (lf 1531963) (lf 53332690018337) (lf 16644472843)) (node (node (lf 87421711769747) (lf 936849888300892192) (lf 87421711769747) (lf 87421711769747)) (lf 125907840311429) (lf 16175177901) (lf 139652205281406)) (node (node (lf 8265006124671624773784) (lf 936856486981271620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 130305886822541) (lf 3318163) (lf 7305649318299359805448))) (node (node (node (lf 81000833945388945089052676) (lf 101164465848332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953460909) (lf 15101272265) (lf 3457393)) (node (node (lf 99516071190661) (lf 936849887629803542) (lf 99516071190661) (lf 99516071190661)) (lf 12819325103) (lf 123709622460577) (lf 116561655423048)) (node (node (lf 88521223397525) (lf 891800694129475616) (lf 88521223397525) (lf 88521223397525)) (lf 57729259987013) (lf 62129856913457) (lf 84671790792716)) (node (node (lf 12148056227) (lf 7969885257028256448574) (lf 12148056227) (lf 12148056227)) (lf 14966972619) (lf 3178773) (lf 972878683709308936)))) (node (node (node (node (lf 1335431) (lf 7969903241739952013320) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 8191264204709729747014) (lf 12416589989) (lf 12416589989)) (lf 132506252353681) (lf 3260711)) (node (node (lf 1433759) (lf 828744804740546580) (lf 1433759) (lf 1433759)) (lf 101167217918100) (lf 999920078253867210) (lf 918817895927611416)) (node (node (lf 1237139) (lf 7453232287984164061210) (lf 1237139) (lf 1237139)) (lf 1153027620231119008) (lf 1892455) (lf 136354475335776)) (node (node (lf 6375596055) (lf 8781587019075087368230) (lf 6375596055) (lf 6375596055)) (lf 119311039013061) (lf 17181909208) (lf 828743704423596040))) (node (node (node (lf 10000343173) (lf 6493947545257412608012) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 999917871512141912) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 119311307530437) (lf 3522875)) (node (node (lf 11879456909) (lf 972878684514615316) (lf 11879456909) (lf 11879456909)) (lf 1581241) (lf 69825498701915) (lf 116559776374828)) (node (node (lf 88520954912905) (lf 8191264180520473935898) (lf 88520954912905) (lf 88520954912905)) (lf 1613893) (lf 16040681643) (lf 1008908583192756282)) (node (node (lf 87046200935750735069642768) (lf 7674737344151785357360) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1495237412451287052) (lf 17249067257) (lf 5903651732698609958920))) (node (node (node (lf 1630343) (lf 828759097855049740) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 14161600663) (lf 3539277)) (node (node (lf 14161240211) (lf 6272586621870053474326) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 123710025212121) (lf 1080966172666970123)) (node (node (lf 120407060603027) (lf 7453340377673756033056) (lf 120407060603027) (lf 120407060603027)) (lf 8412634141899923931268) (lf 1957999) (lf 1080987067951743072)) (node (node (lf 2617548835) (lf 972886383511928902) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3227913) (lf 7305658325498614562824))) (node (node (node (lf 774704907479523460) (lf 8191210129628363997196) (lf 774704907479523460) (lf 774704907479523460)) (lf 16174817457) (lf 14564270233) (lf 3187075)) (node (node (lf 117110136348821) (lf 7674728322658879438870) (lf 117110136348821) (lf 117110136348821)) (lf 17114325151) (lf 9445746397716005191840) (lf 1080976069815566412)) (node (node (lf 121506572230797) (lf 8781587015776552484896) (lf 121506572230797) (lf 121506572230797)) (lf 44535120453641) (lf 1657386792662138928) (lf 122056126218266)) (node (node (lf 15369347237) (lf 8191327250706466537534) (lf 15369347237) (lf 15369347237)) (lf 16040845519) (lf 3211543) (lf 7305766411889671651336))))))
set_option maxRecDepth 524288 in
private def p16507 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18fe2e7827f0b1513f62e884fc8c7b17342d64615885a11322c7c11b055d133e2838542899b17440e6831e899307b40f7859a892b142c014448f897e123a248c06f00e610bc24a441f84ce0c0217ec0f30d510bbe2e785ac85bb142c33941cb839616fc396427b886a12820e5c2dd03961ca424886630cb601cc03687230b5a15642ad86fd0d8a0ef4200827a85bb0b74177871884f7124433386190cc618bc16e871900de01b4038823f04de1bbc13d81b3039a05cc35c427b85ba1c6426485008397159c0e585bb05d20b7438c84cd099e124433186530cce18fc317869300de01b403882db0dba0bf420f80a50b1e09ec136823f0d89072e2b385b8838b072c0e280a48c2709bc11f44c58c5e18ea248c2dd0e320bbc24884c50e2114d6101829c84d709ac2de44c58e0e0b7438c84c5085e127c2dc85350b591246037807309210bbe257870685bb0b7456385ac845f08bc17142dd85ba18f435c42dd85ba1bbc037807315861854309865b05060bbc24ac4910e210bbe563807300da12ac37e8ac5077a1ca420085670b110b76037807305ba1b7417785bd0b7612f42b387290cca1c4424a84930ef519960378073091e198c32d8ac50dfa12d4383463d896e1c1a16ec06f00e20b7403780730c7a1994383849109521c42562c07300da2b12563c54d0e452b1620583bc958701bc03681b902e5107e1f8841f0149194e2a9872280ab01543298a7b14d629f4005820c958301cc1f48654957f02f40524aad81922ab232bc65700c92af625384b102ce005c0404a9d833a043a261c435094e130c24f4a3389ea16b250fc5131539286e50f83e307d6286a50fca3307c2287a19ac337066a166a1f7c3ef06dd2aee216844a95730a1c14e4ab78bb60f8c32a4ab589d6076a559c54f0a912ac62838516955f0ee403b45858b0e16142d64aad89d60762555c4b50b592a4613081b115212aa62b8850d0a91190e2b480a48c47190c3114aa786620d82154c2a90b35158e12885230aee158a552ca83037d2a8e2ed868695130cac1ae4a8589ae06fc544810e8c1b043c30681548cf719ec2fb4a7987fa0cac1b74a778ab229220c9c0cf032629b653685e88bbf177c0314a7380c6176c2fe811094db18d4087468394da018a340c4b103b10cc6198832f0b350926022824907ae020a33fc5c3099216e233ec5db0cf717f408746798b8e168a138c251015600dc11e82708ce71424014461f8c3e19c6301811684e301b413845f580aa17d2337c19514e508ae038822a8cd70964542462187ce29e2088c1950221019e0ca862080a30144033406380a2018a032c05100c9054e037815284170154105415580de055203ac06d00e90eb603983ac86cf015c1b3436980ae0da208bc053022d044e0298112821f014c08743ab80e60eaa03bc06d00ed182633e86088c5b1a0c31645fb8cf617ea32ac67f14ed192633f86548c7f192431f46198c921862332c66f0cc91976337865c8c2f19bc30b465b8cf2196a321c6430ce51876321866a8ba719c430e40138d02174c009436f80be0dba035c05900d52a862ac85ac953f04dc0df4a9d8a2200a2317c6790c5d1a1e0588686953711f42cf4a9989f216b254bc1a709ce0752334c435094919063348640952b16a418e4a9380da02ac11e803700e917ce012836282330464070420d80aa0832047c5f3011d2a4606583f10149195e32585da8c9f030403f45f18c9a17be3408656800f023c2f785f10cfe19ec2ed864f00ca001c1b34a85833601bc54246278bbe189a088c0510256044253bc5ef011d17d62fa820c94df014401880628c4304ac05782510bc701442f186690c42082c007800514dd178e02885e30c0a29da08ac05102560452306c6350c1918a63348628951f098c2c44a8d8bbe17a2115c2d904552a2e038822a8d131a2431cc6830c712a2631a861a8bdb18a433485ec950302fc1238a80950f08541564217842e0ad2542c0cf0ba92a0e30d85df8cf6177a343c0551505175602985d48c6f1a1c31b4601819213dc0ed45d5811e17c42ea8601022d04fe01f813e950700bc03145e78d02179a540c04500fd1896340862494ff023c03b85ef0cfe179253ec5f1011d29ee33d864e94f30ca41b44a7780c6000c087427180ea09c4319c5e70d0218ca53ac3ed014918d633d86008baf175c31a45fd8cfe17f2539c053006202bc0958a6780c6023c53385da8c1f19c4307460b8d02182a325c67f0c9529c604785f10baa18040884a6f821e018c536c5fd0cfe176a2fcc6810bf129ae2eb86208beb188404785d70be929a606c816894cf19fc2f74677858a16822ecc5d90ced299625a844a84fb09f41914a6382360ac2530c287053d297e2e385a094bb171c2cf4a5b858e1692330c6650cde18f2141c6870cc109d61418275014910ae13382348843108404b842a94b316fc2d04a51866629421c9c39310460df440a43938726209c1c0881294af025c05081d487270e4c1bd8818827f0164061813f00d5180e338860294ab0a2414e41e9813a00a20f3c1e703d2166a0eec091013207620ebc1dd0126075a529c0c7050929461fa83b689f713ec27985ac949f13a427085ac949b0cb41e08a4b87da0eda524c4b90b5907ae0f58234948f12c42d6441b84260ac2208c41108360292342c6870d09291621884330051) (q (ReplayFast.packedGroup 6 0x1f142aa849b0f8f13442e087928d57017c34f805900ba1f7c02d87b70806103c04c80910d561f3c0ea81db06221ffc0ce82590cd61f140bc81770f2e1e8c03680cd0ba91aae1b886f900be1a7c02c881500b61edc40c8389100a20843d181250d5d1a7e206869f0df21cc234fc37306fe0df41bd8403080e103c20083710df2027404c805d00b2008400a89a30ff620ac51787e5101a1efc355835d0912048c34f84d10b8216243c985b70f8e19ac40146ab86fa0dfc02c86f906e20dec4158373101a20843d689a3145e027404c809108ea2b1c2e785c103b6134435581250d3d2b1e02c837d06f60dfc4158373101a110c1b885ad0f7f008400a85550aa60d7a34fc37d06fe016437c837106f620ac1b9880d10421eb451789a3013202443df86ab028e075424481db0d3e12dc18c85ac9043051422384888f7f065424580cd0c1a043c3e385ff093617bc3df8820958b051c0ed4aaf8a4e1c122f8c5f107551efe19483aa8f27026400e8a4902cd1e463c8879302de1efa3c8c17102da1e42556c0990122048c0ed872e94e3017c02c87f106fa1fea521c05f00b21eb41be87a28e0f29643834a2f80be016c02c87bd06fa1eda355c05f00b21f541be87ce8d47154c28b469f8d461aac20385550d3d269602f89a506fe0e2c46249a580be01643d183730f411cbe02d80590e5d192e1bf838b13a90d9e2ed864b06cd268e02f8059134628b41cb881693470dfc1be882e9337017c02d837f120e04ac4b946ab8d46103435548e580be01644168527102922a62df859e8ef7027404c805f00b61dea44ec05f00b610b4232477b89a210d4232472f8e5a1cbc3cf805b00b21dde09287b28e5f016c39680590f951cb6396812b0262227a396c8a9024e2392394c12711ed1c8e04e8091085215542114719859a0422388c7111346266c29089a48e231c445168523145d1c46292852714851be637c82c50e0f026c04c805d00b60acc15885cb051e0c0237ec5ad002a007c2ac855d04111be61628a588ddf017c02e805b025604c444e88a10a4a228a2b6c05f00ba15b429746dd870a243a368c3cb0b5918a62d684b709720d72308c28f0569183e02f805b00b223d43f8812b12a517d602e805b050e0ac22f5c05f00ba1266282852c877f09442fa42d983be096c106424f807a02ec03541e983d20dba115c3fd06dd054e1e4832d076d003e24c8168800b0b6411c800502a6000c007824e800b184430786290bd608ac0028074849f093c1df4591886e0cec2cd458d8b1a169c2c8460d8332033c0b681250c191b16216859a8d730aec530465385ea194a354c2d10b951a1628285168ccf0d0c1a980288be7005c2f9457d881215f2332c59508d1172e2e585a08cc711e42d141cf839e0c8a32fc6850b6519762a985ac8cb711fc23146598906112a32bc4af08de1852329c5c50b7918de1f483290a4e0da2319c07307ce1952315c1ab05be0592185c0c70615189e06381a70149090e12e824303ca08d230cc04100d517b61b580288947016c25144a58cae0d9a251c05f08cd0efe11c83be87eb012408443bf80ea17b4545426d88f209b21ddc0a7005a2ab4275842302d62aba1b2c03b01c90d2e13380a481bb03740b4430b834a029217ec05314e10b4e3138a8a85070134014426d8b92167a120c63304e508fe1fa8618845b0b7c215420788de11dc1ae41e7817e020a0e5c3231522140a0bac1fb05390436257844a820f043400b810682e71cb40f381cb0b9205cc103871882e7185c03681750d7201bc0b9872d047e1c640db822c840f185c103423f8e5a1214383420782ea1ae4037806d05a605ca0f3cac70c6201b403887230da2141c28c81f3040e0904362417582ea1c6439685c9039708fc33341758e0e01cc03781cb0e5e079c388848f0cc6196c11f84b706ca05d2125c44b0b2a145a0bac17500e601b4228833f06960efc37e423f8e5a11cc383422d89021aa20f3c72d095a2b1c2d685cb0dde172438c81cb0e5e079c0378071045a1b7417582db0c72191418486d1037a0bf2116c72d095a2b1c2d685c90e32079c329806f00da05843bb41e7895a1cb40f384a50e51079e256872d03961cbc349806f00e601b40388ac70b5a172c11f82830dde1b140c6818f02b605840af81b30dba0bac16d86390c8a0c2c1368435049a092c0fe81e7045a00a418083b510f10a0e256872d03961cbc03780710b92172c38c86ef047e1b1403e86fd158a196431b84a302c2199211fc72d0b961bbc2e4871900da01c4137823f0c5618c4141865d0e460eec3834653895a05f425144a58b8e194c2d644a38e5a128c2e3854b0b59128e0e5806f00e601c432f83b10a9e129425189250b2a150c13483ff0ae1197e39484d300de01cc37e840b0efa1dec1f680c18182109a169c72d158606dc37786a90b960b4c2d1417582ea1c1a30cc33306dd05d633385a9157605d438383550e450ef62e385ac82eb0cfc03680730dfa0ef438383bf0cbe1864071806f00da05d435c836581fe1b421adc35b00360d92339c0c101050ef637c83bd0e0d199e2cf872c877b072c397806f00e601b421787110c2a12d425786fd0e32101c24786630cb60ef2217c4a9085e1132332c6dd09230bac16d43bb83961cbc037807300da124424787110952113c19f834f06aa1be437e84070775) (ReplayFast.packedGroup 6 0x8400a84750f5a0ddc29282250f4111161b8809d0122108c1dc842900b2122425a842d089e0f043d2805900ba1e7402f87a30f5a17c409cc5250e55042e13884d30df203e41878371013a024402f805d00b2042c09c88130fe220542148723028a122422282ef09ba200c29786a70abf06f437644dd80b2017c04e84d301220dc440984290e4620540a28489088a017402f80590fbe20644018523103509c637c898e82171be44c7810b01f20c3c1b886f9013a024409c860909ba09c430784290e4614842b6866c8a43157c02f805d0a4214bc35381bd0c7e1bb2307c30f01f2042c30484dd04e2017402c87e10adb149c307427186e21be404e809100b209c4214856d104509c61b886f900b21f6c4108489088a203c40f827090530ddc403481f8e46200a407c83106ee203a3edc371013a024402c801d10461f6441684230e460a6c1fa8581155519b602e80590fc9183e2af86f900be0174297872a89bb03e402c84dc8c1303e402c860909bb13743fd460981f20c3c1b886f9013a024402e8059028a208c41487e30c1210a421183770a4a0ee440483c1103e17c4395460981f2016441544dd86e2016407c87f700ba1f6c37c8021002a0ddc29287ef088e08961b085eb0e5504e602c84dd0cda182409c86af044a1fdc0a187ca844b05140a087d2821703e408541f38a0a1462085c3710c1e1c8c04e8091084610a40f9805d00b208942c3810b044d213e22285ac821716b400e8015096a12e4085877a8f171654232422580ba07cc02c82248ef7007400a8a490209183e187805f00b2183c1c988268c1f016418787f506e21be42b6c82104e3201c1bb88268303051404c809100ba25ac4c9869503aa0c540c089bb060605ac138888287d32b042ed40f987d2183c18786f901f215b44a846d186e2027404883790706285451b8a3f0852108c1dc83c10be228d22b6c56d00ba017c29783710df20274048805b08d620840a28489088a1b441bc884f132a284421487230b06234c4de806712dd1b4602e805f0a5e0274048805b144e267448584290e46160c46989c300ce25da2b6c05d00be14bc1b886f900b60e641c883850da2230c04e809100be28a451184290ada1dea368c09d0122017c4cd8a05144610a421187230b021b4207cc3e90c1e0c3c1b8809d0132024402f878b12320e641c880f91336281451189730852108c39181411347076c1e582ee93371be404e809100be20840a28a0312d212242148723088a234a07cc39106e21be402f805b01f2230e4108145118623f207cc0af07220e641b886f9013a024402f805b120e2814511812b08460ee41e7888b005a018c2ee85e700ee05ac357801d002a03e4085c2cb021503e607c86d492330dc437c8919131f11ac4a8c89d0e15246602f8a270e460274048842900b6242c37c8a2b028a122422288d312ee230e09586ae8f170de41c288c30f15234e177869491870e0c37c83710c1e0fa44108385013a02441878a3708460f2c391842900ba2684395852710062902427c9111042240a1f4c30f06e21be404e809100ba0fa41bc838511ae22cc46d88c70852108c39183c107960ee446a85f110062374293872a8ddf013c377819514cd17c619483e5013a026428f856d09a2122c2f8836887d3183c1878371013a024402f88cb11a210a4211872307320e441dc88cd118a0f041e783cb119220cc01680a707d2234c401c5810b590fa6039805f11a2016c450805d1162013c2af825b0a460fa4297863f0d2a1bb445581b9032a29fa3e3c4b50c291a5604c80911589183e02f860f11720e14461460f8c1e1f1c0a186948f8f017c398c7c707320e0c4f1469586e21be402f87308c1f0dc437c805b0d2a048c236860f06f2200c244844711e604ac4a8480391f204ac4ac46958df2016c02c8695029e1aba3e3c9df070a27ba34ac3710df2017c34a87318912111c380c70107220de44f1470193aa0e144ec469f93ba0de44eb4695861e0dc423a8695070a27ac1b8809d012210a41c2837900ba0164010801513b20d842f5898f0452160c55789f08d2b0274048805f00b6277447a89e112a6108c05786951256033c08886030bc2018c016803310da0f3c4ea46958e4602740488423085202643e3809d0122108c214805d00b212ac306c58504510c3e02f80590d3e0c3c3f8840f872e278a203c407123205bc427440782e205b4421430f861e0e2c1ca869f0806101c207840d06e21be402f805b0c1a048c38086951336208447e86ff825625a234ac6f90132024402f805d00b6008400a81d503b605dc0c1831906221bfc2d6869506be23f44c889f30cd624ca37fc5ad0ab2154c37f47018c1a0c3c1cb869f00be016c380812712151c0634f830f072e1aae02f88d08d2b1554398460d861e1a7c207860d0d1e0e5c1ca805f00b6242c51588d1028e00bc0668a7312ed1a3e37c86ae87630ec42a1460d861e0e5c1ca869f0df21abc02f814514550c3e34f84070df2017c02c830f08d611b426d87010e161abc3e784b502821852187c40d080e1a7c02c805f102e1a3c201840f102a1aac0918145028e1e8c3e7805900be016c3db8195019a01743ef809d0136026417e825b04ae0964128881b0fce1ffc3f585b7061e1344180848b05be18343e2468f80b2017c04e809900e601bc34786951022))) (q (ReplayFast.packedGroup 6 0x1eb41e085250f4a188419484e8875711d407c818302860dc422483ab070a17ba18bc3170b5917be1d583b907d60274048805d00b6235c45988a30d3e0f2c1e083cf0852235441a8073065200b405384e906d218dc46e8583116e094437788d3115d13a632685ef07590eae02c83b907d6027404c809100ba013c00e87a70f3a1a7c1e583c1079e10a43d283290f5a1494310864d0bde0eac245848d0f36059c469818e88eb060c02c837f06fa1eb20c1c05f00b2060c27488cb08ea1e8a274c143089203e425e83710042007400a84470c9605141b081090536137e28c84dd80be016c332418388920dc40c184ef087f1a7c519418386e2017c0a1844901f20274048805b08460f040c188a11192067c1f384dd087e017c02d84bd08d1137602f809d0122108c0c183cf106601b41e5869f0b5a017c02d88a100ba22c402c87a3013a0244214804f0b3a161c24488b50246000a0c1c1451042167426f414386e2112404e809100ba01640a181830d3e28cc207c60d08510f1624688a4830701640c183c50dfe1fd21e2c18306fe29c20c1c05900be1fc420789dc82870dc422480f900be008400a85ab0b52110c1ae84b1079612ac1e2879309ba060c45c89dd13b624ac307848d02861c3c26c895289bb01642d58021002a110c1ae85a909561e4c1e283cb09621fd43cf87f30f86183c24681430e1e13643e5418386e2008400a844908860d741e5837f0dfd050604c8091030605040ea444981f20dee25e84a2800702c4128865505fa176c0018062867f017c02c86e506f5042e0858a0507322822085c38f09b903e61b8810b0c1203e419f863f06fe0de41c184e90892284c2708a0c89d30cfc31f860901f213a43728383070a0de41b885ad0d3e2852372c383070a0dfc51b463f81f20cfc02f82710c1203e419f863f09d20dc402f84e10e1228ac1c886e514091c2619f8399071e182407c863f09c213a41b8805f14121b962d6869f813a02441e687bf084919b6372826f0e1118fe02f869e89d3017c31f866d09d21a7e5148399145919b602f82708c7f0dfc1c28383147e13a451b4393833a178a19fc0f900be016419f83931032017c02c837b872620ac02f805907260dec413460f80420054401444980420054224838d89620d721bac5270d4d0cfe30480f909460dc404e809100be016419f84250c1e0dd41c0838d0c7e20121bac60f06ea0dc4048809d084a18fe3df8a4e86eb017c02c881906ea2032307c09106e2027421284e109d2016402f881506e216b441587bf06ee20222abc0150ce6155c2d6433f81f2017c02c833f0c1e15b440a460f867e017c02c860f100a0e3440c460f80b20dd41c0880c867f182407c84a3079a293a07cc60902160dc402f80590042005407c833f09c613d43fc8817028a20bc1bb881f1015137e223869e867f03e4304810b00b20cfc307882f0216182407c833f0c1e0dc426f84e50c7e0dcc336469f8c961dea336c0590b5a2034325c4470e3d18fe19f80f900b2042c30488270c1f0dc402c8021002a0df41bb8807104a1fd4223835d0e3e13940a2877a867f03e4304810b06e2017c02c8021002a204c3f88817028a139419f8389103e201219fc0f900b2017c40c40f98c12042c07c860f08de0de41c8838b067e017c31f84e3145918fe02f805b003a005434f8a25120a05142738109020a25c414d816b015e04ac0ca866d1311183e304810b01f2017c31f84e30c1e051432589dd0dff0e144f5464b80be0dfc207460f8c1203e4085863f09ca138c1b8805f00420054307881f0c96275a307c10b0c1203e431f84e309ce139437f84df0c1e11bc057837100be016c00e80150212041414d816b0b5a1c7c3d5837f11fa1ea44c247ab815e016c47f89870f530654336471f804200541b0855906b91bfe1b8805f0042005437f87a9088e0d841ae81450e3d1ea64ab837f12a51bfe4b4837f12d518fe1b8805f0042005437f87a906fe18fc3d587db103f111c401c3610e3e0d723edc1450286256a3d5ca0f09ee25b231fc4f909ea18fa3d4c05f0042005450389e112ea111c1b0835d028a13e438fc5590ef51bfe307805f00b6007400a80af0dfe281c4f08909088e05140ca8109020a0a6c0b5866d13151bfe1b8837f070a28ec27784f508de285c376c021002a0d84550835c8cdb2a94537460f86e2017c02d8021003a0054091860f088e0d841ae81050ab2292427c84f509ca18fc095890906fe243231fc97b06fe25d2307c05f00b6183c1bf8a0711fa139c37f460f8c1e283c47f84e7025625aa307c4e309ee2404095896c8c1303e411245f18ff60ddc3f7456d90120ddc41544dd872228aa1cac05f144d09c61388395072e28aa138ca230732289a085c05f00b2042c3d18271119611d61cb88d084e3042c07c8270888b12d4216844e84e3016402f87a3119e23441cc88cd09c6089637c871e821703e41b8809d01220174085837f06f20e141c188d911ae231c45988db09c610a4211872307720f041e588d50be21c5c293880311b9042e37c80590f5603e4112871f00b60164085847b0295089602c822507021eb2112c0590f5209c4271822484e301643d48445044b290c3d3410b89ce13ac3d4837b0f4d03e602c84d3061e03e437c827102161e9c3d587a9088a01643d4805d0f3a017c3d186f906e2) (q (ReplayFast.packedGroup 6 0x74038825703c20bf4545840305ae06fc0b2816d0f89004e02c805f0f9e02740488423085215cc08b8013006a00ec3cb83cf1009004e1dc85e700b2017c02d87b7019a01743ef804f01f21e5c1e78805078602d440887e7064e004a05ac091002a01fc11b805d00be01643ef82450fd6094405a827281f305c407c4117877217e42f3805900be016c3db87cf024a03340b581170f2e0f3c1b28804802701c40f08012822f00d407cc0a900ed039602f80590072205402d87b7019a0dc404e809101ca03e434a8319022e204c21187231491045e34a830300b2017c02d87b706221ffc0ce805d0fbe0c543f58251022e181432082ed0b5e039405c81450baa19ac03687c502f21e5a0a2c05900be027404c83e308060f7c202881710221c6c26884930a9613a207cc05f00b200e440a84f709f20394259837108de1bb42ab40e5828e017402f80590fbe016c3db80990122007454b81d303aa205c18a831109ee1fac3ff881301720f8c33587c50c220592043c4ed094500e602c805f00b61edc094846b01c6026400e8145010e1e5c01c87c502ce05fc0bc814b0c2a1a8201cc05900be016c3db812901c60514043879708d60dc404880150072020403f80e501f2157402f805b08ce16b418c84ed03b903e602f805907a20f5440983871009039602c805f00b61edc094846b01c61f3c0a5816d0d2d00e602c805f00b61edc09480cd0332043c2ff85f90c16021c3cb846b01c602740b580e502aa00ec01c88050fae054c408848d102e03e40a586a1096e185207cc0910492016402f809d0132008400a81850b5a0c64276821f09a21fac30a85c10cda0d7403e86be810f016402f805b0f6e033404387c5033219ec07c4087806a016402f805b0f6e033404c801d02ce05a40b580e50bee17ec2fe85e9153a043c3ff808705be01d411c87e6828b11ac21781438df21c2a07cc03502de039202ac021002a12bc1c640118a2e1654227400386e20274048805f00b203e4224814300060a6c306842308521c8c30780110f46016402f843f0f9e20640a2805d0fbe015410385811036148c0dd4207828a081a0ddc05f00ba14bc2c587170d4e173c2af4055828a161c103401186e21c8c04e80910852017c02e805b00b20fac0dd87a10fba1ed44068145087e067c29287cd00221fa42c1852f101e148438b40118a4a094405a805506d2003400883be83770dc41f5809d0122108c391842900ba016c02c832506ee1eb43de8145087e067c3ea87e50376160410341bb80be017402c852f101e013c12d85270e2e1a9c349836914f606ec53e460f8006050c220c05f00b21102306c1430006155a304c05f00b21f343e883730f9d155e02f80590aae1824402455789ba20341b988268537000c0a1844900be016414d8557100a1f3c27b860990260e2440c455780b2155c3e684f709ba20322abc05906ee155c27b87d48aaf0ddc1b98059104d0a6e001814300be016414d84418be21fc211dc4f507a616b211cc23904761fac10f87d685371124237829a87a7169c04e809107a6155c212429b8892050c00180f9097a06cc220829b0b4e14042a78371013a024421285530e05110600e801509de12bc2598441028a04122f7c05b00b21ed41b987b889bb0df4414429b81f212f426e8143000611242d684f5088200740a2801508de042414d851b0e0511d61b9880c888301644d287a6872b016c02c83758f6a0ddc3de400388920dd41ca8003030713d427785ac80070e541b8837503060e440018143089203e402f870100be234404e8091084612f40a28475028a017c02d8489088211a21cac18307220e2c00183948bc304ac2e9caa500c513a631e88d286eb060c1c8800306ea13a4355437582860dd2274c18300660e441c58003089203e41b8805f00b6007400a81451216289c0cf872309be134c4bb80af0256018c2f085d3037e05ac237810489bf13dc39141838006050c02f8183090b280c1cb8a088307017c0a1800313aa1124462805b11fa0dc404e80910306108c2148723090a04ac21f8968890b051435784758b3a081e427877a8307017c0a1800313aa1124462814500b623f400e801509ee25a409586af090a1c620c0c5530d09050602f8a0880070e141bf8379028628441c283790286081c224837902860e140a084f7000604ac4b741418006048c0c1838506fe0de40a1844906e2016c1ba88c7028204ac48141418132024423a818112d6261c0a081db06320a6c37e4475813a0244214872312de10fe0a088d286eb017c38040038286017c380844902860de41c28003028a231a001c0f902860de41bf8385040e067c1f5843f14221a3402f805d009e265400189bd0b0614bc1ba8a18887f050c1bc837f070a0274048837108920eac2148a10875711e4357420780b6240a0c1c38506fe0de407c83eb028611241b8809d0122017c02e805b009e1c044638a11120626540a28423084a067c27b84ef12de04ac34680030b0a26f20a1c44906e202740488021002a060c0a1835d088e0eac1bf8385040e235a1d5c05906e2008400a835d088e02740488a430f4e081e103842282870dc40a1844907560514223801d002a042414d802106c2192c07c84bd09bd0eae07c818306e2112423a83ab096213a41c2843f11ad13a61dc83eb00ba016402787a70f3a) (ReplayFast.packedGroup 6 0x49c22080590072000c09383710246038c397808f00ff027404c809109be13dc21189a3085100e602c803900fe023e53887f480ff016401c80130be2016402e8371013a024403f83cb081e01fc1dc800300b200e41b8804f0f2a00d402d87b3019a023c3e5819514da03e2047c4f7028901fe00180e306e202740488021002a108c32b835c809f1a7c04e8091079e108c21285cd00aa16b201cc01306e20274048805f06fe0e1401c80a7015e1c0439889eb10ee25741e784f7084500e6001802f00c6004c1c2837f06e20274048805f0bb61924380873113d600e427b842307720f044f283e506520eb201cc0590006038c02d81490d1d004e02f8013009e1c0403f80130006016c02f804f11ea049c01c802f06e2027404889e3072e277434f84f7084610a41dc83cb079e21b405380630bba179c03b816b05de077203fc01300be1cc4027c0390026000c02f80b500fe013c4e083991385013e03f810b0072000c009804f00be0dc404e8091011e09c405b84fb0845013e0a380cd024e02c40718371013a0264048805f00ba013c138816502da03941cc899d1442094434385db0bba17f42f38a9d13f20c441dd81551459039609380b1013a0264048805f00ba013c4cc80e5143a094434383110bb617742f383bb02aa28a20b6c021002a0f04526842f06b905964468399111505560cf8632828f017c02d89070732242a03fc3710006004c01c811700fd043e0cf810e80ff051c05a805f00ba01fc09380cd0d1a0554188869509ce05941cb8997137e2894343819f0cf90596093805f00ba013c4ce8a27138628b412880b30d0e067c55b415580fe017c02e8155133a289c4e189f904a202cc1c9415580be01741cb8997137e27d412880b1072501fe02f805b00fd042e01c801300be0dc408581170221054e137830c828b13ac251414185921b3208bc09d013202440a384df09ee075421184290972234a072c0b100be017402d8907133227dc1288392816b02d418a837100be02dc26f80e5022312141c58391144d039604d8091004200543df82850aba156c1af40b786e2017c138869f021502d602f80e306e202740488021002a02dc05a82710216108c1ae835f09e611342ca821f0a3102d618a869509e202d205bc3150152017c1b880b504e2027404884fb0b0a10a205ac31515321a52054c099012212e4340408f84e20f3c08540398072017c3c0407f920a0e5c48540398072023c009839700fe000c057802f015202d2047c4d3011d02d602f805b121500e601c80130006016c02f8905019a04c4057802f14e501fe01c8013000604c405780990122017c02e805b003a00540b5817102da02d44cb8905111224dc0ca807f02ca08dc16b80b7150209144c489af14de077c12b82d2816f016c02f890500ba03944cb40b58026017c02d83971216004c1cb805f00ba2674001816b00260e5c05b817100be223404c801d02ce004c0018091002a020403f8111150209141cb838b00be05140a083c9022e26344d88073016905061cb838b0281051602f83e307be045c1e4849b140d045e02f8a208223065409880af01cb178c02f801d04a2096412b89b90c56269a05bc16d00be24ea05ac2570cdd02a60ca85e08077023c35a40398076065402d805f032e242400980030262016407183710152293c27184e10072052c1e9818f0d2d02a602d805f026202bc0178371013a024421183b912160e4447e8063079e177441b85e701f100ee0098003026200bc1b8809d0132024402f801d0076108c3918429077202d405480b7097212ac1e5816701ca0e4408885e901f22232088c131015e00bc2ef40e580be016c44088fd1266064c07c40b7877204c4057802f00be013c2d685850b0202dc1c880630bb617742f380f910c2223c440825107822b0444340b7826200bc44689c301f22a3434340a9813a02441b884290e46108c1e783c307a204c4057802f00be013c2d685850b0202a412d80b7072228041f48062816f096c09880af00be013c51089c315822a8a05ac09d01220dc4211801300be000c02e80b510aa0f3c4c88391133902d602d805f00ba23bc066809d0122108c1dc802f01f217a431a81108153282c1c88a308077004c0018131015e00bc01d85df0c3500ee2698013000604c405781bf007302640b5801d00be000c0098039080e059c253817106e200ec34f88810722223201dca4f0b5a13d4251403982da05ac04c8091003a005404084b1079e0f0c01c84c302cd00e602f8371126608ec1c789388027017c02c800306e2016c3f887b7019a00e440a80e50f9e04940ca810f0c6a186c009803b102613bc05b80a9016902de27784d300b2017c02d87b7032a04940df8171016b08ec3cb403b89a6016402f805b0f6e06540668125021e18d430d86070c3a0264048801d002a02dc0df816b02e205b43cb87c5010201fc0b38abd0aba122c2d684e5102e0f8c260401380b2017c02d87b700061fc407287cf032a0334092810f0c6a186c30285d70bfe0dc40098813016e023c0df816b02e200ec3cb408f89b20c3a01dc0b700b2017c02d87b7032a0334092810f0c0a175c301805d0fbe0244027801500fe08dc01d87e7016a091420684050fd61a44128808e807702dc02c805f00b61edc0ca80cd024a043c31a861b0bfe189402e87df0132)))) (q (q (ReplayFast.packedGroup 6 0xad61fb83f90499027602c805f0122027421383a48537099417281a503110a5e13882e4852b0a544fe84db12c90a5626b84d512c109e626c89c484e7258c4fd84d913fd09c614a8297005109960c4818d017a076a12dc4810b49095e14782fb05c5094616285a4849b16fc2dc42498ab2145a0ecc555077903d60ec80d305cd004607a8010848b0a3c362423b8a1607e428c41838aa6060a0ecc28f03b108e628e851906ae125211bca8f0b25086e14782b0841712042cf4207890229720f5c5c70ced078608d846283bf171c2c441dd8b42086c2c541b983721db20ecc2e705c606ac0b341d38b7e16f2001c0030df506fe13381bb83560c020d9c025003604220b4c02302d106b621b8028833b09e41264199838202920c1c33b0305064e064842883070cb428b4141869a05020b7c28f0b3505b621c859a82cb10e408f846882ab1734280414b813e076a0a4c04d07b9051e2b085b2828b0684052414380061b2a0a0c1ff0a3904e60ff8518822f000c37b41138d1216ca002c2530009043e0cb8a84821702bc54f40558802015207cc38509b903ce130830a807306b401c40e58a9a133a007c1ad001d038e2e48662819b03cc35c40b78b7e16ea05ac26503d502a60548842816311c455d40a98a4e14c40b9408f8a9a1b3a003c0070002003425240878b2e14b2040c5070a9a146203fc599056101de257844c80ab0dfc088400f81be003a027c1df04b2082a01dc0df093a05a201cc3f709361342009c54f0a220ebc2a1400380b6004c02a800300720e0c1c289108073016c02c87bb07021ef2001c05b00b2015401c801306e2000c01d87af022e021a01dc371070a016c03f811711d9000e040805b00aa004c00180e306e206cc01d837906fe0e1403b804f014e023c487805b013a024402f805d0e4610a42d68581107223c448a852f02e2149c35b408f80b6023c1e58902809f0dc41bc838500b601fc0278902811f016c487407786e20e141bf805b013a0244211890e807706cc04080550026000c0718371013a024402d805900420054047878f02e202a421180770f720d7401d8443031d02a6001805500b60164047878f02e206cc040801301c60dc404e8091014e00ec3dc8723085202a41e583748153016402d805d0f62017c2d685810f7a14bc29286b6814f12e40c7408f80b2015402d8013010e016402d8371009e0dd2040c0550026000c040808f070a138c27b805b014e02a40cb89128153016c47640a7870a13dc02d88ed070a0de41b8805b014e240c02d804f1071029e09880af005e134c0b885d2811f020402a801303060dc434f83948103016c02a80590102021e51787b88103004c02a807f80b60dfc36e407780b617bc1bc837f11fd0156009808106f20dfc1c2808f1422015401c8371022e021c001808f00aa038c1b8809d012201dc2118445015101de0018081024e004c1c28379005e023c02a80cd06e2134c271896f015e01fc03b4081811e021c02a80030072004c1b880590102049405380b5080213dc05840b5811e155a058c0b706ee1f32053c0e306e2027404c80910df21224216844f096e12d40ea84230c110206047808700aa000c1b880a7010202a637c84888103038c04c809100b2007400a842d089e12dc25a84a903aa1a5c0b380810f21029e04383ab00a9023e054837100aa00e4009800300ba016405a80b1024e02dc0728473011e029c09c87c8814f0dc402e8059022e04e43f0408f824e0dc407280cd01c6017c02e80590a3e14bc053810b0d3e023c3e8881d07ca0ca432b80590d2a0c441b488010ca2067433840a7813a024402c80f9014e1f442c084288217049c1b880e5088616b2072c021002a0d842f580e481f313d427c87d081cb017402c80b70e0a14943f081170f9102de02c8827022e1f5205ac003024a02c6043868e8153004c02c837f06fa1dca053c3190d29023e0108015078e15341af408780720b5416586d480ef065406680770c6a186c0df8171110901fe057804f0d0601de0878a1680ab004c19f80770006015409380e300b6016403f814b0cae1a8203fc14500ef0dec00980550006049c01c80e300b6016437c86af02960cfc37c837107060e141bf809d012201742118723085201dc2d689a10da216043958527148101de16080a880ab004c19f800300aa038c03b814506e2027404884230f8e050a03bc12901c6016c02c814b0d1d015602a80590006038c02d8077029600e416286ae80ef004c19f803906e202740488145085201dc2e782c100fd01de1b8809d0122000c0098055028a108c1dc842900ba01643f180cd007202640ec816b010e1e6401a81130bfe18142f38a6b00ee02ac3f68583105a239410f82d90fb1021e02c8371009e15b202ac0590072004c00183710132024409181250fa6015440483731046021c0a281da810f038c18c807f09e611440a0407f813a026404884230e4629240ea405580b2000c09287d3024600e4071837101320244010801500aa07540ed8319062218a41b8805d00b616ac38f844d0b320ad202ac37100aa016400180e3024a1f4c03f86150e3d01fe04385ac8073000c02c803900fe023c09381290fed023e03f801300b601643d9838311f101fe00180e300721cbc091805900260dc402d808f0f660de41bf88f300fe1ca2047c0030072) (q (ReplayFast.packedGroup 6 0x1b414a41a9835229a2120c3f707c5036e14980da83b3152c0ec410f825a043a03ac0ab048201d21ffc55307fd072e2e884b3039613321f0c4b308010e8e1a686a2871f111c1c740c7818e076a0f8c23303e10af615e8ab8826f153409b4275880a14aa132c27504c90c7e2318461023e17b204dc5c5063e0c7404d85ba871f012c0d9836086cf012c553410b94a2292c1d14065871e042c541806480a301441f083668313062c021818888bb0124022818c835b035c0d64175859a05d20b3c0d30342059a229c2bd14c1050e2b381428763153c1d84013804e08d41348012801f0b7c00742bb8ad6190a150c26b009209c207bc287057603dc1504451850e0aec2c7444f850e0aec53141fb83f60e62226c28704d60adc543831c889723dc45e81270fe90f6e1ed8a3b0aee271a1edc5750af2273214dc29b08d101f603e83db113e04d43d943db825e04a43cf43d1885a0f42076c01701da02f21ecc5a90b4e0f6432783da842f034c10b43e78b52063a196c1ab07cd0a0e023832c80a30dfc02841378a0e146a032c0af026e0192059c331050501460598050841b188c106444989b22512222c29d14c20124082444388a6166a220c8e909aa23aa180c565060110fe2a583df0ad6162a21bc37f08e910be109822888470ae45304077890601da20bc2b9050e14d2088c3850221103e2398250880f10b42378464880b165c15642398ab208e2201c313055910060e684fe87ff10742c943e9817e063a1f2c0d500510f4625a83550895047608e802881370ffc04d43c982361192041c03d01050ed6022867281b3156c06c43ad8ab214721d5c4b7089d0e6615c8ab88707132411a43738916059a1acc4c908550a56038806f1079068e06181a303b509ce14a8272869300fc084433d8186076a0e2c54d0389053e08d814e86430b34101829d0b2e16842d3851886070a2c01480eb053d0c06286852a85df080c13542c1876a127a138c2b714c109ae15b8ab884cb173c1904245809a0cb2060c3c3018108de0d080c914e906160c285ac842f05f40b34197846a07bc2a1410b89ae065c08541c58a0e15120cec5670b15027653b809c83070de45084181857217d20aac127024a1f520a1c5c10b75046625e83c881bf16fc06f4117895a0dca06fc26b0b7103660ff81f28137098c313407d917e1fdc09388f88023154c008820305720eaa008c5530306004403e81ff0339004604d80030021026e2a98ab08023154c0c184b90022105c2e68593050208dc2c4827104760d1c014809b098e0ff40b2409b838a05540524011830609c425c8553047604640a1801106aa091428e85170b2a165c22780ef0052016c04c809b0602037a008c1170022060c13884b90aa608ec06c81810a2e142410b84890f16047c0144217847e0fbc1ec40d98022060c138855304760d1c06c85050b2a00a40b6c48902af047c232839908c5036606c818304e20d1c16c40df842e0aba06cc0d90aa6146408c801107ca037c072411d872605b206fc1830aa608ec1388143068e00a424484b90872037c068811d04c9037e11f846481b3154c11d818304e200441a3802901be03640ab8489060500460c184b90aa61d541aa801083c3046c0f0829b8b320aba138c55306ae0b020a1c4b90aa60bba08cc1830aa6141c28b834706ae0cf425c81190286154c283823b04e200a40ae80d5053504660c185530a0e145c1ab83470476046402e82c307a10466138802901d2057421c81188307154c0c181ff0a0e1462041c0bb0105091628483490a2d00160558004830709143aa84b70aa6141c28b851906920d640fc818302860e0c014844707590d760d88300848b141c12285530a0e145c28c820507d20d721fdc09502950fd60c7818b01a60fd21fcc04b02110fa614782fa87cf06940c342978052057414b43d1851e298a1e6c72d0f961ddc3cf418381ca0f340c181e507a10f9628385530aca151405a852a82d305a411a43e389a200e40d882e485b30e4c16c437382be0dca1efc25d04c615121eec25d04690f56026851684f309e44a543d385120a7a196c32d00510f460518234879b141c2a985450a9215a40c1c183076d0f261f38a1a86730ce41db415182f205f40a8439987f60dba184c2eb06110396283855301ca15240f28398878f154c1cc80e481b70ac406d859a877f0254049830087770df41cb87f0875b057c05e43ab8a32165c14e43998a9215ac11a428d81da00a2145c28b051a00a21c9c29107250e5622a859a82ab132c0aa4393852600a21c6c2eb0b6a1a2416d438788720a4c2cd4383896e291401480ef08990e06259863c82270bac08982da80af274c4db830512b1001e02b800681ab035406b859a86f7025c05081da8333071c0cc4377858e0ab21bac5070273154409c41d983b20ef425683b686e710f42504371879a140a111c2290c32088a1b4c35f05390d960b082e486bf07dc1008028867f18b4322433d8b9e1554524433b8cbe19d2194c2c5061e1d12193c07b014d0c96239861483b312e40ec4319866a164421b83310a1e0cf2188c48114b50c3e23e85a4861b00640118108861716fc54d430388c611941fd84d085fb028421342fb886e166a176c47d04a10b8e137857e85b310d42cd42d7837a0c3205ec189031a02f404142d388ba166a160c2050a39) (ReplayFast.packedGroup 6 0xa640a781f7152a02c20a7c215080503f607881f7059203f419185a9016103f6011820103ee08840148471068203f2059c297016603f2058c2c9004603c40588246821b257409588fa81fb0dac1d340238592008c13582a1050e0864158811f03ee0b6402c4023850e008c164809b0029008e177826b05920a1c011814f02da0ac40f185d104e20c8c0e582a101c6084c086824b06ce009421c815709ee03f43b5410d821a03c4203833103d105b62e8831d064607440e582ab0445053e01185d1029e0c4c226414f80461744164816d033a11ec0a7419d850e09ac1688215056105b623784af021a05b41b885ac82db11bc25782a280470b242e5819d05960a1c150826b03ee04742888595004605b402e42cb850e0a8413886c501e201720cec19d04d50a8e28184ff019616141f8842484d3110c296421f843e09a207cc04b06c1006e012801b020900be017802d0ee9015607c805481fb03f4151839707121fba151c7fb0716276213ec5d104f90a7e17d829e815b02b452089c90af228da14fc7fb13d60dfc4f1426984ea0a7a07ec9eb0fea0e444eb40ef81fa03bc134429d85ba1d8a130c2cf0b25097e1aa83ac80b70a2402d419b84be0982064c0c903350926284824884970a1c222405186fe01420cec2870572084c158811f06320672123c275033a0a8a0f3c11f00b1008e165821f004502761648599086610c402c407786a20d0413a809d00ed02b605684608047092c0118058835f091c0f3405b8596016c1e940b1868202c200ac1af040207dc00a41af853a0a8c07d821e802b005410f829e822306c40d7846681f3044407c88050712204a17dc3bb0fea0e144ee4249868e092211dc28107fd081621c8156830315640c041398a0e153404083e305f604e411d81f9048a02cc197828f034507e610281f900510c0e04a80a3084d0bee283838685bb1cfc1758740830314741a3818085b3144408e42d1823e11120cbc1970a8d0b3e209841d01490b0617b82f9014909d60808274857f1164043427581e200a2130c26104c609d215dc11f033903de10080f6852f0674135427d83a209f20e7c0d302090436237810c839b12b413d41cb8ba2073a0bbc1cd039605da0dac1b502a50a3600c8234828b03fc211400380060512145c00308750476001811c83eb000c0fa41cb8006072a0d6c00303590a0e001831e84cb000c132427f80060aea13bc003050502ce00180b2848b000c122426980060b7211bc003046d092e00183028473000c14b419980060662112c00305b1087e001828a83ab000c1c9419d80060d7a0c0c0030471055600186668213000c1a540f3800603ca081c003157d029600180a481bb000c2084029800600a204ec0031489026e28882fa803f152c2b385c1003e162400185bb152216e204cc0030135024606e859a80fb0f7c05f828480bf000c1f282c1005101760018a1e80b703ac02cc00306d1008600181f706be144421d401f8a96067200ec34514c9005600180fb0519000e02f800305a21c1c001c0150132017c1258003003a02440844003800602640aa8021002a016410f801f01020d8a00fc059003e000c02f807d02aa12e405383d7062d016600f824b0e5e1aba00fc05f02aa017402d83150449000e02f82bf030200541258099003a0424001807d02aa017c13b827f00ba016400f8227041209a4397831b039a027204cc3f7000501f602f807d01230b242fa407d802a0074125810300be1abc00182bf0132024402d805900fa1cbc23b81d484d31abc125c05f059e017402c82270e4a080c36a422586260aca0aac05d00b208a415f805e824f01cc03788e080bf119423a8471087a11d42418465090e11ac357824b0132024402f805d00b209a4112848b03b6121409387cf0f9214940aa448b88ea11dc232448788fa1caa134c46508ea11f4134846508ea10f412586af044b06f4112426988ca11d4134822588ee0892134c099087a024426981db04d2017400e80150916121c453448b887a026404884d303b609a402f801d002a122c24388aa8917026421e809109a6076c134801d002a1494457848785720422242c05f00ba016c47188e70a4a23b2241c46508ea11f423885eb0ee111d64a8846b858a09a2232c6f9000510f6161826988d609a421e86a084d309a402f805d00b611fc03f846488d717d4091826900b6016400e8015087a042403e8477155910f613483f788e22272134c7070005092e37c86f28307166c170838280ab01544138183144d068e2a1854904d20e0a02ac0550346206205cc34f090e167c2d385a9049502b62ba857b139502ae05588710172217a055c0ab015a26d219cc49707ee0ce208ec2fb023910ee2cd83e5887a10ec01440a181260284214403f80b200fc1f24461947215dc4e242f5805e02bc0988062856f01c4036885a8137194c17a82b7013506762e0819c886f1cd43a6846d0e850f4623983d0880b1984247434d869a0f8a1f9c3f3085107f608f80e083eb07d40fe8028821b10b408644018b2e14aa1f0c3e1129215dc4bf43e18af615d44a741958f0a1e1c2ba878280cf248448b891d11be019c3e040658066019208ac1950229068e1be84368337069c55a4005833600120bbc5d107c105062ae8140827b04f40d140c187da03020b3c17702cd0f8e2a68ab0852b))) (q (ReplayFast.packedGroup 6 0x1d242df802481d703ac3a2857307721024210878c81d70c2c3b040dd81ba141c3ad40dd8ec20ca43b080dd01fe22a206ec0ef0e8203ac3af80f30eba14cc39e87630ac2037414e828f0d8a017a07fc76108e6017a07ec5c70602152c0ee40f381b61d6a078c1eb0ebd036e06d876081df1aa43b040db858a036a075c1eb0ec102f62d480bc81d313dc07f40e5802a1cfa06cc01501a71cdc20787348193170c33b40c7802a1d1a051c3d50a31006e2a5801b0389015609d8054802f020c00b409f849e005a02fc0150e99017611e82550aee01d202dc5db0bfa045202ac0d10091013612481f9030100960ff825f0282036407e8181009a19dc012404d841600540ff825f0ea9009624480248093111c1fc4041802a1d3a010c0f713e1007e240805a803b171c2c5401b8486162a00bc18f0316034c1a440118022005c2aa84150146045c28383a2802f005c08b8041009a004400d841902d9006e00b81170092011400d81e5002208c400e854b0b9e007c0c3822d02b2099416785690b11007e2e781c3039203c200ec017022e0124022801b046201040268011003a16a41f3845d03420b8416783a908fe031c010401d803608c400b811700920114008801d003608c4008801f038e06640e0841301d5007e00b801b00aa0a3c2a58231022e0104026801106f6007c17281a1059e031c02e401f802e045c02280490022007c19680f30b52098202ec3a900430e94010858c80ab006c1188017022e0124022801d0021008629e8442803b152c1f3818702b20b3c130828101d5006e00b81170082090c05a82290236005c08b804903ca08d404f85cd012a173c02283e70586076a00bc553070200440f283e300360e6c1cf80170462015408882ce802f006c1da801103ca0f8c0aa804d0aa6017408d80e50b52173c526805f003a005c06483f4803700441f181e50036015412180ef0b19006e008855303ca0f8c0aa822d0856006c2b480210b5208ec160402187c6055428380d50041006e2c4858d0b52173c00d8021031603a40d280c6803f07941168020802307ac0a2801f0021052600a8764828b00540f587648237079411a82430ad6152c2c5411783ca00541044105834a069c0e9409786f6025c0a58570820316441db40ff86f6064a07ec559148d03ee436879506fe21c207bc7530eae15843a840f587c225f44c08579129901761a7805d0a2d02ce14980b281e30b3c07540ef8a7a14fc1e340db8b42169c34281f30a0a084c24c80db065607e2076c34706ae0752075c54b04fe1622070c121034e0a6a06ec33b05c5035e147822e80ef0a3c03b40bd850a294c1f440b3887207f200bc01702be03a405e40a3897201ec0a4405f895a045c02f409b812e0fca012c0250409024e2b0857c80ef083c0f8405d8b2a03bc1d5405b8236053202cc2d3055d01561a983430471008e04982fc8043117405e401d895a057c076401b808a06ba00ac015050e0ae410982b10632079a00ac023059a006c00a801d0512026a00ec023059a006c01081fb0145006e01182cd00360a2452a83d303ee08040d6801d00b6120406e401d8046006c14482cd14aa07dc1e98201035a166c00e8175064200840e782e70cee1694187854101660f6200ec023059a0084239842d01e2007402c402382ae051403b402185720084011828914aa00540fb820105b1008e02e825100460ae406b8287004203341cc842301f6017420b814503ee11f407080e303d610841ad811d002a0cdc02a876881c3086407e806a81af0ae452c805d804205140ab402180360a2415c8a55040207dc08e805d07a6080c01080f102c60b9c2a086690b5219dc3b8405d8572006c1e9828914aa080410181f7004603d402e80e1023a14f4288821f00ee0c3c0718a5f03ae10843b7814f032901de00d82b9051229540fb8201023a144410f80fe80bb0ae400d8a5503ee0f4c10081ad051203d4101809b0b36087c29e85390cfe12ec2d685bf0ee1006e00d82ed0201006e080842300ba0ae4075828703f6008c070801b0732080407b810505a2084406b82af0b420d742d3807708d104060ab805d850e108c36280f1020201720abc4170ee103ae15c841714b20a1c04d82b90ee21b1428980ea829f1d9c0dc873a81fb0efc15640f7840207dc143811d0562144415d40eb84ea2982070c28700461144227811b01ee084401280eb0872038402d81ba81ef03dc143844f041e053a06ec335079102c606580b08167111c00d80f881630f7c14240a3802a144400980fc812f025404b8570813b098c142409984320a7a03bc36f045608fc051819680d3027c04982848047026403b8023059229840758399050e01a423f80b280ef09c416480b1004601dc23b817680ef008c1cc8299059202c413e85d100ee0b440ce82f305e2029406e81570962027426384fc82af0b2403b824b004602c42e8839905320b440ce82f105e6037413e80a5040617cc04e815680ef02c41cc81f700ed067618e8215056505b623b83a882af0db41d0409d816211dc0114077804612bc03b809d0cb102c60588270829f017408e40ff84061dc2058c6a904d6080c05880ff0ee102ce0fb80b3004503f61d78ab2816309ac10182c90162172c3b840b184d608040fb802308e210b407e8a57029e0bcc0588283095213420a7c2c904d6) (q (ReplayFast.packedGroup 6 0xb1443789a902f202d44aa82ad060a07b41ee89b2802701bc0398011858a24b2007c06f00e601c40088925126224b420f81a5058e003c48d401180e601c400881bf058a26a2008c07300da21e44e78179058e257c007c1bd01b1002e08280150d921aec0048105001607ac03c400b8022041400780b50012002c01c806f002619140f5801b0dbe09bc18382d705d21a6c1638377124e07b41ee401b85d6006a009c06f00da01c431686390c2612440f586de80230414007800900da01c437a86c70dc2004c00f86450c5a184c08886d900220af200fc72103d61ccc13782d70d62033436c401380de01b403882db0c7618bc30981eb0e65003e004800b007202a2005c009020a01b4038800b0026003c42e817f003e01e42e3865d0e29007e0388013001e002c036885d02f2251c004801f0dea06f401186b0803f01c4009800f001601b442e8179128e007c36d81bd0d36008e16389ac803f01c40078013001601b442e817d02fe007c19286e6803f003c038806f0719006e037807105b618e43228309060e06f41888094801f004c005800900e2006c00f817f02fa05e401185b1001e114c04783bd01820b1401340238016007c0bf817d002605e4004810500e2114c04783bd0b5a030403c8023004f11244d540238b3a09cc0d582a70076118a00fc013021d006e0878009003305fc0be83250e19004e004800b037e041429f80b50a761504009801903be01e400d817900fa007c23e827302220f6c07a80ad09b628f200fc52b02e608fc388401b801214fc29d80130032077c00581bf00da21fc44c8891022215d444b40198026150429d81050a7e002c00c801f00da226400481bf10fe041408880b110ce15dc44b40138a82041429f80b50016006c009802700ce0414004807902b6008c05080fd069a14ac0b985610e4d019e01d85410a7e019c1d8809080cf00ec2a083030305009e29d81050a7e007e2e3858b07da0f7401381d8802714ec29f81df0026006c2a081050016007c1ee806903da00ec2cd401f820a002403c81bf00da007c03384d9010600ec05285790aea21a2052c06d0222120442683fb0705020e036815b034203f42bc884880cf01b400f84d510ca21f42bc8110803f01b4431887b0b62044437a826f0d8d004e00d85410a76041429f800b001205fc0be81790032077c2d6807900fa007c009848105aa05e40be8151029a020c1d881a8802705e40be80b50026019c052401389aa22b44a48095026a04a43e88441007a020c0d48013044902964bc82790af203f4088815b083e258a00fc53b0a8214fc0ef807d016a007c26b806704f202540de80ad0de1025634c869d04de1ab2033c47d0b3a093c114401b8a8214ec082853f00160024007801b02fe05e400c81df0b5a01f403384d909ae28e42ce89ec80cf03d407e811102b6107c4b3401b80160414004800f0a8214fc036801b1126135426c889510a212040d083fb0076060a00dc00b00da0414004800f0036150429d853f07da019c428817b046e06841de83fb060600ec0c983b10352196a033c3ed0a8214fc03684d7112a11f403384290842028404a83b102d1019e03680b902e608fc075889a803714fc05a885702f200644a184d9133d002e033853f00de002c3bf40198a82030400e85c7087e0a32005c0670a76041405a806f00da006c00583dd04ba032c00c8285017205cc079801d878619ca005c00b003a0302005c00b011a022c037806d1076211c422883f0ac6148c106401b80de1df403385410a76041400480bb014a01e400d8714814b02942c481cd01f902ee2d485c700f2029413d80fc814b136420580bb014a1bd437184bf07621ba205dc6bd0d8e0ec425f86c0814b01b403880f080f301bc03680710dd61c8407286c30e3a1244262861280cf01c40378778801f01bc03886eb0e42044c072400980120ad4007807903a6093406f853f05fe02940378071052a248c08180bb017e0a9c152806680f3003c082800900f202a6038806f058a248a03cc2b500de01b405a85410a7e02dc0d8835902120ce403c883b108e116c054400f8012041408b853f049a02dc0078358822f0474087c06d00e20b1442c40098b7e005408b811b0256041400a806f00e601c449282670012023c0cb400980e601bc0388925020a04ac21581ef03da02d448f85bf022e05ac04280090b6e14dc2b7893f030a246c496813b127a043c1538126827705cc0378073088624d429289408257041408b85bf002a01bc0398071016e04ac49289310a6e14f40a1818500fa246c49483050d9104ae08b811d8b7e005408dc17f011e16b208bc06d00e60456162886e82231bc439982eb0dbd041600a83750d9d03fe00a86c881fb01bc03980710de21ccc36f8713080a1242079c83b108e148c42240f18c260cfc0a940ef8d520382075c06d0a461494447853f056d038600a86d681bb0f3406940db81da145408e40d7872a0aba031c1050679016e095805b00c5006e2e3801a8173159407e401f858e007a040c1a501c101de28980768037006c04040938ec20096354875b004a036c3ae4025804a1d840f582510ebe14cc23e8744804b1d8402f81eb0ebe00943b1875b01721d1406b868b0bb2024c1e8874881af07ac3af80250ec6051c06e82e901ae0a72012c76101e21d8406e875b01d6) (ReplayFast.packedGroup 6 0x1640288003000a000401d801d042610bc11385a70336001c159841b04360a4c2008087008e0064121801f15520ccc0fa40078002084c00380090a1a0aa2004c03d05660afc1564007807a115403f4005807a002c0008013007a001428280090b4e028c28b821904d203b40064001807a00fc00580110076003c0038619018a0004024802300bd001e01d8007007a002c01f80150092017c07b80230ffa026c000400f801e141c009c03f0081003e01f8015000a169c28c874e800f015c003803d0016003c1f7803f002a00440d9845900c2010c06e400f807a002c0008029006a276401e800b000200a4003803f14f200ec00a8020800f018401e800b000e003c01d802d006600c4015803d0022002c01f80150842004c1e7802f10a60c3406d838e8027018401e800b0089001e030803d0016001c01c8037004e0004012804b02620114009803d0016005400d83cf07820f2c08684570242047c02a804d002e22ec46083730789013601e801500aa029a025c01312b9009601e801101b1001e01e800708ae23d4025801312a602bc02d4007800e0594030803d0016013400d800e800f00f4005804b004a004c4a9803d0022002c01f8015071e0d6c1e788b9000e21b2009c03d00220204009404b80c200f4005800e804b275401289e2801b00142d38685007e015c0064049802a00fc3a9404593b2275401387ee801300240224043809603a201ec5a5008900ee52f8044803f012c04e401d8cee011200cc04b077d004e025860080231204022400b88fa0112002c5a100890006022825b002a0004069400381c60112000c001000a112c00a803f024606cc00180430fea27ac012801913ad00160228003007e038c00289e70026017a002c0010fea000c22c804880070c3c0224001808a00540008003007622f40028123007e11f408380110b41000e0258045000a005400089570246000c23c847d0126093c0db81bd0e720f9c2d04005802a00044ab812313ce04b409988f7117a000e068803f0691000602280e3008a048c000830f049d0006022812301860004015830f00d50006022804b10e204f447b805302460cf40d289d1034e27a41bd80c307f6000c497819103ae05ac00f800b0f12086410e89eb130626d4055803d15260074129800500ea17944f689ab0ae6000404b85290a7e0462005c04b008a04f447b800b13ce04a445e830f0085002e025813d11ee048c19e81a513a209641bd80c307f6000c49780cf034e27a40c8804f1306088430c80ab073a002c4ee404f8c3e013a02cc2c50089015e0f5804480a32964022404b8d520112007c00f0fe2012600789e30052277200dc04503d61082007c01b004e003c3fa401b80361fea023c5970a560ff40434045802a00fc3aa404391ee279c097812d0fea04fc4ab403f8272103c0a4403d90e226d411e8982807723dc0928956803700dc4f54017802e006a007c37d001d00e61bc800e806f0dfc00740358716003a014c397001d009e1c2800e804b0e440074023881a003a00bc435002d002e1f5800a803f0324031401d806e017200dc49f002d006607c80490a0e0352006c00f001a10845448098802f00543ac85070a9a145c00a80170eb20a3c14982910b3215342838519048a07fc0d14017802a1d6428386c50e95004e236800e802316a404f400f801e103c063400f802a1d0a005c19f0015003628284991512145a000c0010ca9002e00085d4801316842d381f2800f04c40b882f50bba17e401a80e6800303bc07f81050002005435d4001800201b40388015000e002430986310c2e2b0c04940098012005407082070da50026004801501c207ac3694009800e000403680710c2618c431786170c8e2b0c0da86a4800f09b4070400180020054359400181c203bc1368009001e000416f800d0a7e02dc01c8007058e12040f0400780360024147800d0b2200640058105001e15040b7800105be056400982330462005407f8085011a0224045806d058a0abc06b845f0b4619e405e801102f20cf411b87750f2a21cc43680fb026a001a008c5a900520c9c02b83e7002e09dc0858436801b01cc0368115001e002400082df002a023c009823101fe0414039817f02f216b41de80bd058a273c4aa83051365000603780730022004c004828f001601bc0368001031a21040c384b9058e0dec08040018036002414785910016003c1198029007a01ec5288a4b058a0034000806f0f8624ac028892e8037004c004815d0165006625b8325002700240058013058a01bc039806d125a21bc0ac8216802700240078233051e002c0b5806f00da16442a0803f01aa00a4021804b058a1e54420886b05be059c02c80d7109621d40328872801f0024082800b002a0b1414782e702ba095c039806d00e226a442c8591048205e44d6800f002601ec0238a4b026e009c38a401380e20a3c03989a90b2201dc014400f80e201cc4d4806d10b2011400e80270049002e00482c5051e01bc039806d095a0d940b082f905ee24b442082e70766040c119854103120a2a004c2c50012002c037807300da21bc496817d08a61b22004c00b0012003c162806f00e601b4038886f125a26a40df89cf05d60062007c00b00120414039806d00e2039400782e90026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16507 : (runProg 6 (evenMask 217) (s16507,get4 s16507 0) p16507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16507 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6851,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z7797,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2030,Z3425⟩,⟨⟨(R Z295 u69 69),Z7009,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1227 84),(R u107 Z2278 107),Z3868⟩,⟨⟨Z486,Z7269,Z486,Z486⟩,Z1603,Z2504,(R Z4546 u60 60)⟩,⟨⟨Z689,(R Z7488 u116 116),Z689,Z689⟩,Z1826,Z2912,(R u58 Z6321 58)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6872 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),(R Z7821 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2077,Z3505⟩,⟨⟨(R u71 Z331 71),Z7046,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1338 u122 122),(R Z2344 u125 125),(R Z4010 u42 42)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z7332,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R Z1656 u94 94),Z2619,Z4671⟩,⟨⟨(R u71 Z733 71),(R Z7628 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1865 u116 116),(R (R (R Z3119 u116 116) u122 122) u123 123),Z6740⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6922 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7851 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2166,Z3611⟩,⟨⟨(R u71 Z364 71),(R Z7134 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1426 91),(R Z2423 u43 43),Z4223⟩,⟨⟨Z584,(R Z7386 u116 116),Z584,Z584⟩,Z1740,(R u117 Z2764 117),(R Z5345 u26 26)⟩,⟨⟨Z785,Z7714,Z785,Z785⟩,Z1951,(R u126 Z3292 126),Z6767⟩⟩,⟨⟨⟨Z141,Z6985,Z141,Z141⟩,(R u71 Z1163 71),(R (R u107 Z2236 107) u123 123),Z3733⟩,⟨⟨Z436,Z7182,Z436,Z436⟩,Z1490,Z2482,Z4419⟩,⟨⟨Z635,Z7456,Z635,Z635⟩,Z1762,Z2830,(R (R Z5401 u26 26) u60 60)⟩,⟨⟨(R u1 Z823 1),(R Z7751 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3355,Z6813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R Z7801 u116 116),Z915,Z915⟩,Z2042,Z3434⟩,⟨⟨(R u7 Z308 7),Z7017,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u121 Z1268 121),Z2294,Z3882⟩,⟨⟨Z490,Z7275,Z490,Z490⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2541 121),(R Z4578 u42 42)⟩,⟨⟨(R Z701 u94 94),Z7547,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1830,(R Z2925 u116 116),(R u58 (R Z6409 u28 28) 58)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7827,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2081,Z3524⟩,⟨⟨(R u7 Z336 7),(R Z7072 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1379 91),(R u126 Z2380 126),Z4031⟩,⟨⟨Z550,Z7347,Z550,Z550⟩,(R u1 Z1672 1),Z2658,Z4699⟩,⟨⟨(R u71 Z742 71),(R Z7646 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1870 u116 116),(R u126 Z3202 126),Z6744⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6935,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,Z2180,Z3620⟩,⟨⟨(R u71 Z369 71),Z7152,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1431 84),(R u107 Z2433 107),(R Z4263 u26 26)⟩,⟨⟨Z593,Z7439,Z593,Z593⟩,Z1746,(R (R u117 Z2770 117) u125 125),(R Z5366 u26 26)⟩,⟨⟨Z798,(R Z7728 u116 116),Z798,Z798⟩,Z1957,(R u126 Z3302 126),Z6780⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6990 u116 116),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1171 71),(R (R u107 Z2241 107) u123 123),Z3756⟩,⟨⟨Z467,Z7197,Z467,Z467⟩,Z1553,Z2488,Z4439⟩,⟨⟨(R Z651 u69 69),Z7461,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1791 u43 43),(R u117 Z2854 117),(R (R Z5666 u42 42) u50 50)⟩,⟨⟨(R u65 Z847 65),(R Z7760 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3375,Z6831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z7810 u116 116),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,Z2061,Z3447⟩,⟨⟨(R u71 Z319 71),Z7028,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u91 Z1276 91) 121),(R (R (R Z2320 u41 41) u46 46) u61 61),Z3947⟩,⟨⟨(R Z515 u43 43),(R Z7288 u116 116),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1638,(R u121 (R u117 Z2550 117) 121),Z4631⟩,⟨⟨Z705,Z7605,Z705,Z705⟩,Z1834,(R Z2929 u116 116),Z6715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6883 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1064 117),(R Z7832 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2117 121),Z3533⟩,⟨⟨(R u7 Z340 7),Z7100,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u91 Z1391 91) u123 123),(R u126 Z2388 126),Z4047⟩,⟨⟨Z557,Z7364,Z557,Z557⟩,(R u65 Z1695 65),(R Z2665 u123 123),(R Z4722 u60 60)⟩,⟨⟨(R u71 Z751 71),(R Z7671 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u117 Z1905 117),Z3231,Z6751⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),(R Z2188 u122 122),Z3647⟩,⟨⟨(R u65 Z415 65),(R Z7156 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1438 84),Z2451,(R Z4295 u26 26)⟩,⟨⟨Z598,(R Z7445 u28 28),Z598,Z598⟩,Z1753,(R u126 (R u117 Z2807 117) 126),(R (R Z5377 u26 26) u42 42)⟩,⟨⟨Z804,(R Z7736 u28 28),Z804,Z804⟩,Z1965,(R u126 Z3306 126),Z6788⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6996 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1203 u20 20),(R u107 Z2270 107),Z3823⟩,⟨⟨Z476,(R Z7225 u116 116),Z476,Z476⟩,(R u91 Z1584 91),Z2493,Z4459⟩,⟨⟨Z663,Z7469,Z663,Z663⟩,Z1818,Z2876,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨⟨Z859,(R (R Z7768 u28 28) u116 116),Z859,Z859⟩,(R u71 Z2012 71),Z3385,(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6867 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R Z7817 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2073,Z3458⟩,⟨⟨(R u71 Z327 71),Z7035,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1322,Z2334,Z3983⟩,⟨⟨(R u91 Z522 91),Z7300,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1651,(R (R Z2608 u116 116) u122 122),Z4655⟩,⟨⟨(R u7 Z716 7),Z7614,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1838,(R u121 Z2963 121),Z6727⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6915 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z7845,Z1079,Z1079⟩,(R u121 (R u107 Z2125 107) 121),Z3591⟩,⟨⟨(R u7 Z344 7),(R Z7130 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 (R u84 Z1422 84) 91),(R u126 Z2394 126),Z4103⟩,⟨⟨(R Z572 u28 28),Z7379,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u65 Z1703 65),(R u117 Z2752 117),(R Z4939 u26 26)⟩,⟨⟨Z774,Z7698,Z774,Z774⟩,Z1924,(R (R Z3258 u123 123) u125 125),Z6759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6972 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1146 7),(R u107 Z2224 107),Z3671⟩,⟨⟨(R u65 Z424 65),(R Z7168 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1461,Z2463,(R Z4311 u26 26)⟩,⟨⟨Z628,(R Z7449 u28 28),Z628,Z628⟩,Z1758,(R u126 Z2815 126),(R (R Z5391 u26 26) u50 50)⟩,⟨⟨Z808,(R (R Z7746 u28 28) u116 116),Z808,Z808⟩,Z1971,Z3335,Z6802⟩⟩,⟨⟨⟨Z288,Z7003,Z288,Z288⟩,(R u84 Z1221 84),(R u107 Z2274 107),Z3830⟩,⟨⟨Z482,(R Z7253 u28 28),Z482,Z482⟩,(R u91 Z1591 91),Z2499,Z4495⟩,⟨⟨Z680,Z7479,Z680,Z680⟩,Z1822,Z2888,(R u58 Z6245 58)⟩,⟨⟨(R u84 Z894 84),(R Z7780 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2019 71),Z3413,(R Z6845 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6854 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z7798,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2035,Z3427⟩,⟨⟨(R Z296 u69 69),Z7011,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1228,Z2279,Z3875⟩,⟨⟨Z487,(R Z7270 u116 116),Z487,Z487⟩,Z1606,Z2506,(R (R Z4566 u42 42) u50 50)⟩,⟨⟨Z691,(R Z7526 u28 28),Z691,Z691⟩,Z1827,Z2914,(R u58 Z6329 58)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7823,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2078,Z3506⟩,⟨⟨(R u71 Z332 71),(R Z7051 u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1340 u94 94) u122 122),(R Z2345 u125 125),Z4022⟩,⟨⟨Z546,(R Z7333 u28 28),Z546,Z546⟩,(R Z1658 u94 94),Z2620,(R Z4675 u50 50)⟩,⟨⟨(R u71 Z736 71),(R Z7630 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1866,(R (R Z3120 u122 122) u123 123),Z6741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6925,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z7852 u116 116),Z1103,Z1103⟩,Z2173,Z3613⟩,⟨⟨(R u71 Z365 71),(R (R Z7135 u28 28) u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 (R u84 Z1428 84) 91),(R u107 Z2428 107),Z4227⟩,⟨⟨Z585,Z7422,Z585,Z585⟩,Z1741,(R (R u117 Z2766 117) u125 125),(R (R Z5353 u26 26) u42 42)⟩,⟨⟨Z787,(R Z7716 u116 116),Z787,Z787⟩,Z1954,(R u126 Z3293 126),(R Z6769 u28 28)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6987,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1165 71),(R (R u107 Z2238 107) u123 123),Z3738⟩,⟨⟨Z440,Z7189,Z440,Z440⟩,(R (R Z1495 u94 94) u125 125),Z2485,Z4427⟩,⟨⟨Z644,Z7457,Z644,Z644⟩,Z1763,(R Z2848 u53 53),(R Z5402 u26 26)⟩,⟨⟨(R u65 Z840 65),(R (R Z7752 u28 28) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1986 7),Z3357,Z6814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z7802,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z2044,Z3443⟩,⟨⟨(R u7 Z309 7),Z7018,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u121 Z1270 121),Z2295,Z3884⟩,⟨⟨Z491,(R Z7276 u116 116),Z491,Z491⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2542 121),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R Z702 u94 94),Z7549,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1831,(R Z2926 u116 116),(R (R u58 Z6621 58) u116 116)⟩⟩,⟨⟨⟨Z35,(R Z6879 u116 116),Z35,Z35⟩,⟨Z1044,(R Z7828 u116 116),Z1044,Z1044⟩,Z2082,Z3527⟩,⟨⟨(R u7 Z337 7),Z7075,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u91 Z1384 91),(R u126 Z2382 126),Z4038⟩,⟨⟨Z551,(R Z7355 u28 28),Z551,Z551⟩,(R u65 Z1689 65),(R (R Z2661 u116 116) u123 123),(R Z4702 u60 60)⟩,⟨⟨(R u71 Z745 71),(R Z7647 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1893,(R u126 Z3207 126),Z6745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6936 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1126 u94 94),(R Z2183 u122 122),Z3642⟩,⟨⟨(R u71 Z370 71),Z7153,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1434 84),(R u107 Z2434 107),(R Z4266 u26 26)⟩,⟨⟨Z594,Z7440,Z594,Z594⟩,Z1749,(R u126 (R u117 Z2800 117) 126),(R (R Z5374 u26 26) u42 42)⟩,⟨⟨Z799,Z7729,Z799,Z799⟩,Z1961,(R u126 Z3303 126),(R Z6783 u28 28)⟩⟩,⟨⟨⟨Z189,(R Z6993 u28 28),Z189,Z189⟩,(R u71 Z1175 71),Z2242,Z3757⟩,⟨⟨Z469,Z7199,Z469,Z469⟩,Z1557,Z2489,Z4443⟩,⟨⟨Z652,Z7463,Z652,Z652⟩,(R u107 Z1793 107),(R u117 Z2855 117),(R (R Z5670 u42 42) u60 60)⟩,⟨⟨(R u65 Z849 65),(R (R Z7761 u28 28) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),Z3376,Z6832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z7812,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z2062,Z3451⟩,⟨⟨(R u71 Z320 71),Z7030,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u91 Z1277 91) 121),Z2323,Z3955⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z7290 u116 116),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,Z1640,(R u121 (R u117 Z2551 117) 121),Z4639⟩,⟨⟨(R u7 Z707 7),Z7607,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1835,(R Z2930 u116 116),Z6716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6894,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),Z7834,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2119 121),Z3546⟩,⟨⟨(R u7 Z341 7),(R Z7105 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u91 Z1392 91) u123 123),(R u126 Z2390 126),(R Z4059 u26 26)⟩,⟨⟨Z559,Z7370,Z559,Z559⟩,(R u65 Z1698 65),Z2672,Z4727⟩,⟨⟨Z758,(R Z7691 u28 28),Z758,Z758⟩,(R u117 Z1911 117),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6949 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1137 7),(R u107 Z2217 107),Z3649⟩,⟨⟨(R u65 Z418 65),Z7157,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1439,Z2454,(R Z4303 u26 26)⟩,⟨⟨Z620,(R Z7446 u28 28),Z620,Z620⟩,Z1754,(R u126 Z2809 126),(R (R Z5379 u26 26) u42 42)⟩,⟨⟨Z805,(R Z7737 u28 28),Z805,Z805⟩,Z1966,Z3319,Z6789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6997 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1205 u20 20),(R u107 Z2271 107),Z3825⟩,⟨⟨Z478,(R Z7249 u28 28),Z478,Z478⟩,(R u91 Z1585 91),Z2495,(R Z4462 u60 60)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7470,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1819,Z2878,(R (R u58 Z6021 58) u116 116)⟩,⟨⟨Z864,Z7769,Z864,Z864⟩,(R u71 Z2013 71),Z3386,(R Z6842 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),Z7818,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2074,Z3471⟩,⟨⟨(R u71 Z328 71),(R Z7036 u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1328,Z2336,Z3995⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z7301,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1652,(R Z2611 u122 122),Z4662⟩,⟨⟨(R u7 Z719 7),Z7615,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1845,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6732⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6919,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z7846 u116 116),Z1082,Z1082⟩,(R u121 Z2126 121),Z3594⟩,⟨⟨(R u71 Z361 71),(R Z7131 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1423 91),Z2396,(R Z4191 u26 26)⟩,⟨⟨Z576,(R Z7381 u116 116),Z576,Z576⟩,(R u65 Z1704 65),(R u117 Z2755 117),(R (R Z5015 u42 42) u50 50)⟩,⟨⟨Z776,Z7707,Z776,Z776⟩,(R Z1946 u46 46),(R (R Z3259 u123 123) u125 125),Z6760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),(R u107 Z2226 107),Z3675⟩,⟨⟨(R u65 Z428 65),(R Z7170 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1471 u30 30) u61 61),Z2472,Z4371⟩,⟨⟨Z629,(R Z7450 u28 28),Z629,Z629⟩,Z1759,(R u126 Z2816 126),(R (R Z5397 u26 26) u50 50)⟩,⟨⟨Z809,(R Z7748 u28 28),Z809,Z809⟩,Z1975,Z3351,(R Z6808 u28 28)⟩⟩,⟨⟨⟨Z291,Z7004,Z291,Z291⟩,Z1224,(R u107 Z2275 107),Z3854⟩,⟨⟨Z483,(R (R Z7255 u28 28) u116 116),Z483,Z483⟩,(R u91 Z1592 91),Z2500,(R Z4506 u60 60)⟩,⟨⟨Z682,Z7480,Z682,Z682⟩,Z1823,Z2897,(R u58 Z6269 58)⟩,⟨⟨(R u84 Z901 84),Z7787,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2021 71),Z3415,(R (R Z6846 u28 28) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6856,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z7799,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2036,Z3428⟩,⟨⟨(R u7 Z302 7),(R Z7014 u116 116),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1232,Z2280,Z3880⟩,⟨⟨Z488,Z7273,Z488,Z488⟩,Z1614,(R u121 Z2535 121),(R Z4570 u42 42)⟩,⟨⟨Z693,Z7539,Z693,Z693⟩,Z1828,Z2920,(R (R u58 Z6341 58) u116 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7824,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2079,Z3519⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z7058 u28 28),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u91 Z1372 91),(R Z2346 u125 125),Z4023⟩,⟨⟨Z547,Z7337,Z547,Z547⟩,(R u1 Z1663 1),Z2623,(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u71 Z739 71),Z7631,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1867 u116 116),(R (R (R Z3121 u116 116) u122 122) u123 123),Z6742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6930 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1105,Z2175,Z3615⟩,⟨⟨(R u71 Z367 71),Z7145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 (R u84 Z1429 84) 91),Z2430,Z4235⟩,⟨⟨Z588,(R Z7424 u28 28),Z588,Z588⟩,Z1743,(R (R u117 Z2767 117) u125 125),(R Z5356 u26 26)⟩,⟨⟨Z788,Z7723,Z788,Z788⟩,Z1955,(R u126 Z3294 126),Z6772⟩⟩,⟨⟨⟨Z163,Z6988,Z163,Z163⟩,(R u71 Z1167 71),(R (R u107 Z2239 107) u123 123),Z3739⟩,⟨⟨(R Z462 u42 42),(R Z7192 u28 28),(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R Z1496 u94 94) u125 125),Z2486,(R Z4430 u42 42)⟩,⟨⟨(R Z646 u69 69),Z7458,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1764,(R u117 Z2852 117),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨(R u65 Z843 65),(R (R Z7757 u28 28) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3372,(R Z6816 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6861 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z7808,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2047,Z3445⟩,⟨⟨(R u7 Z310 7),(R Z7020 u116 116),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u121 Z1271 121),Z2310,Z3895⟩,⟨⟨Z492,Z7284,Z492,Z492⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 (R u117 Z2544 117) 121),(R Z4587 u42 42)⟩,⟨⟨(R Z703 u94 94),(R Z7550 u116 116),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1832,(R Z2927 u116 116),(R (R u58 Z6681 58) u116 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),(R Z7830 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 (R u107 Z2112 107) 121),Z3528⟩,⟨⟨(R u7 Z338 7),Z7077,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u91 Z1389 91) u123 123),(R u126 Z2384 126),Z4039⟩,⟨⟨Z553,(R Z7356 u28 28),Z553,Z553⟩,(R u65 Z1692 65),(R (R Z2663 u116 116) u123 123),(R Z4703 u60 60)⟩,⟨⟨(R u71 Z746 71),(R Z7649 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1894 u53 53),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6937,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u94 94),(R Z2185 u122 122),Z3644⟩,⟨⟨(R u1 Z389 1),Z7154,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1435 84),Z2435,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨Z595,(R Z7442 u116 116),Z595,Z595⟩,Z1750,(R u126 (R u117 Z2803 117) 126),(R (R Z5375 u26 26) u42 42)⟩,⟨⟨Z800,(R Z7730 u116 116),Z800,Z800⟩,Z1962,(R u126 Z3304 126),Z6785⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6994 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1182,Z2260,Z3760⟩,⟨⟨Z472,(R Z7200 u116 116),Z472,Z472⟩,(R Z1578 u27 27),Z2490,Z4450⟩,⟨⟨Z653,Z7465,Z653,Z653⟩,(R u107 Z1796 107),Z2856,(R (R Z5768 u42 42) u50 50)⟩,⟨⟨(R u65 Z854 65),(R Z7762 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),Z3378,Z6835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6865,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R Z7813 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2068,Z3455⟩,⟨⟨(R u71 Z321 71),Z7033,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1279 121),Z2325,Z3963⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z7292 u116 116),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,Z1649,Z2596,(R Z4651 u50 50)⟩,⟨⟨(R u7 Z710 7),(R Z7610 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1836,(R u121 Z2961 121),(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6899 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u69 69),(R Z7838 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 (R u107 Z2121 107) 121),Z3550⟩,⟨⟨(R u7 Z342 7),Z7121,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u91 Z1393 91) u123 123),(R u126 Z2391 126),Z4094⟩,⟨⟨Z561,Z7377,Z561,Z561⟩,(R u65 Z1700 65),(R u117 Z2748 117),(R (R Z4789 u26 26) u42 42)⟩,⟨⟨Z770,(R Z7692 u28 28),Z770,Z770⟩,(R u117 Z1914 117),(R (R (R Z3234 u59 59) u61 61) u64 64),Z6756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R u107 Z2219 107),Z3661⟩,⟨⟨(R u65 Z421 65),(R Z7161 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1440 84),Z2459,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨Z621,(R Z7447 u28 28),Z621,Z621⟩,Z1755,(R u126 Z2812 126),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨Z806,(R Z7741 u28 28),Z806,Z806⟩,Z1968,Z3322,(R Z6791 u116 116)⟩⟩,⟨⟨⟨Z268,(R Z6998 u28 28),Z268,Z268⟩,Z1217,(R u107 Z2272 107),Z3826⟩,⟨⟨Z479,(R Z7250 u28 28),Z479,Z479⟩,(R u91 Z1586 91),Z2497,Z4467⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7471,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1820,Z2884,(R u58 Z6029 58)⟩,⟨⟨(R u84 Z891 84),Z7777,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2016 71),Z3388,(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6869,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),Z7819,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2075,Z3472⟩,⟨⟨(R u71 Z329 71),Z7040,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1336 u94 94) u122 122),Z2339,Z3999⟩,⟨⟨(R u107 Z532 107),Z7320,(R u107 Z532 107),(R u107 Z532 107)⟩,(R Z1654 u94 94),(R (R Z2612 u116 116) u122 122),Z4663⟩,⟨⟨(R u7 Z722 7),(R Z7616 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1853,Z3116,Z6735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6920,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z7847,Z1088,Z1088⟩,(R u121 Z2128 121),Z3595⟩,⟨⟨(R u71 Z362 71),(R Z7132 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1424 91),Z2401,Z4211⟩,⟨⟨Z577,Z7384,Z577,Z577⟩,Z1706,(R u117 Z2758 117),(R Z5201 u26 26)⟩,⟨⟨Z777,(R Z7710 u116 116),Z777,Z777⟩,(R (R Z1948 u46 46) u54 54),(R (R Z3260 u123 123) u125 125),(R Z6762 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1158 71),(R u107 Z2228 107),Z3677⟩,⟨⟨(R u65 Z430 65),(R Z7172 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2479 u64 64),Z4403⟩,⟨⟨Z631,(R (R Z7451 u28 28) u116 116),Z631,Z631⟩,Z1760,(R u126 Z2818 126),(R Z5398 u26 26)⟩,⟨⟨Z810,(R Z7749 u28 28),Z810,Z810⟩,Z1976,Z3352,Z6810⟩⟩,⟨⟨⟨Z293,Z7005,Z293,Z293⟩,(R u84 Z1225 84),(R u107 Z2276 107),Z3861⟩,⟨⟨Z484,Z7265,Z484,Z484⟩,Z1594,Z2501,Z4535⟩,⟨⟨Z683,(R Z7481 u116 116),Z683,Z683⟩,Z1824,(R (R Z2899 u54 54) u64 64),(R u58 Z6273 58)⟩,⟨⟨(R u84 Z902 84),Z7788,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2022 71),Z3422,(R Z6847 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z7800,Z908,Z908⟩,Z2041,Z3430⟩,⟨⟨(R u7 Z304 7),Z7016,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 (R u91 Z1265 91) 121),Z2282,Z3881⟩,⟨⟨Z489,Z7274,Z489,Z489⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 (R u117 Z2538 117) 121),(R Z4571 u42 42)⟩,⟨⟨(R Z699 u94 94),Z7541,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1829,Z2924,(R u58 Z6345 58)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6876 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7825 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2080,Z3521⟩,⟨⟨(R u7 Z335 7),Z7069,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 Z1373 91),(R u126 Z2377 126),Z4030⟩,⟨⟨Z548,(R Z7343 u28 28),Z548,Z548⟩,(R u1 Z1666 1),Z2632,(R Z4691 u50 50)⟩,⟨⟨(R u71 Z740 71),Z7636,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1868 u116 116),(R u126 Z3201 126),Z6743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6931,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1114,Z2177,Z3617⟩,⟨⟨(R u71 Z368 71),(R Z7150 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1430 91),(R u107 Z2432 107),Z4251⟩,⟨⟨Z591,Z7431,Z591,Z591⟩,Z1744,(R (R u117 Z2769 117) u125 125),(R (R Z5361 u26 26) u60 60)⟩,⟨⟨Z795,Z7724,Z795,Z795⟩,Z1956,(R u126 Z3301 126),(R Z6777 u116 116)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6989,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1169 71),(R (R u107 Z2240 107) u123 123),Z3741⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z7195,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,(R (R Z1498 u94 94) u125 125),Z2487,(R Z4431 u42 42)⟩,⟨⟨(R Z647 u69 69),Z7460,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1787 u43 43),(R u117 Z2853 117),(R (R Z5611 u42 42) u50 50)⟩,⟨⟨(R u65 Z845 65),(R Z7759 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),Z3373,Z6822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z7809,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z2048,Z3446⟩,⟨⟨(R u7 Z317 7),Z7021,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2319 u46 46) u61 61),Z3931⟩,⟨⟨(R Z514 u27 27),(R Z7285 u116 116),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1637,(R u121 Z2547 121),Z4622⟩,⟨⟨(R Z704 u94 94),(R (R Z7595 u28 28) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1833,Z2928,Z6714⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6881 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),Z7831,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2115 121),Z3531⟩,⟨⟨(R u7 Z339 7),(R Z7080 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u91 Z1390 91) u123 123),(R u126 Z2386 126),(R Z4042 u60 60)⟩,⟨⟨Z555,(R Z7357 u28 28),Z555,Z555⟩,(R u65 Z1694 65),(R (R Z2664 u116 116) u123 123),Z4707⟩,⟨⟨(R u71 Z748 71),Z7668,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u117 Z1903 117),Z3211,Z6749⟩⟩,⟨⟨⟨Z88,Z6939,Z88,Z88⟩,(R u7 Z1132 7),(R Z2187 u122 122),Z3645⟩,⟨⟨(R u1 Z398 1),Z7155,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1437 84),Z2437,(R (R Z4291 u26 26) u50 50)⟩,⟨⟨Z597,Z7443,Z597,Z597⟩,Z1752,(R u126 (R u117 Z2806 117) 126),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨Z803,(R Z7735 u28 28),Z803,Z803⟩,Z1963,(R u126 Z3305 126),Z6786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6995 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1197,(R u107 Z2269 107),Z3763⟩,⟨⟨Z473,Z7220,Z473,Z473⟩,Z1583,Z2491,Z4451⟩,⟨⟨Z657,(R Z7466 u116 116),Z657,Z657⟩,Z1814,(R u117 Z2862 117),(R (R Z5776 u42 42) u50 50)⟩,⟨⟨(R u65 Z856 65),(R (R Z7764 u28 28) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),Z3382,(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R Z7815 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2070,Z3456⟩,⟨⟨(R u71 Z322 71),(R Z7034 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),Z2332,Z3974⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z7295,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1650,(R (R Z2607 u116 116) u122 122),Z4654⟩,⟨⟨(R u7 Z714 7),Z7613,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1837,(R u121 Z2962 121),Z6724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z7844 u116 116),Z1076,Z1076⟩,(R u121 (R u107 Z2123 107) 121),Z3589⟩,⟨⟨(R u7 Z343 7),(R Z7126 u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1421 91),(R u126 Z2393 126),Z4102⟩,⟨⟨Z564,Z7378,Z564,Z564⟩,(R u65 Z1701 65),(R u117 Z2749 117),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨Z771,(R Z7693 u28 28),Z771,Z771⟩,(R Z1919 u69 69),Z3257,Z6757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),(R u107 Z2222 107),Z3663⟩,⟨⟨(R u65 Z422 65),(R Z7165 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1447,Z2461,(R (R Z4307 u26 26) u60 60)⟩,⟨⟨Z626,(R Z7448 u28 28),Z626,Z626⟩,Z1757,(R u126 Z2813 126),(R (R Z5381 u26 26) u42 42)⟩,⟨⟨Z807,(R Z7743 u28 28),Z807,Z807⟩,Z1969,Z3326,Z6799⟩⟩,⟨⟨⟨Z269,(R (R Z6999 u28 28) u116 116),Z269,Z269⟩,(R u84 Z1219 84),(R u107 Z2273 107),Z3829⟩,⟨⟨Z480,(R Z7252 u28 28),Z480,Z480⟩,(R u91 Z1590 91),Z2498,(R Z4474 u42 42)⟩,⟨⟨Z679,(R Z7472 u116 116),Z679,Z679⟩,Z1821,Z2885,(R u58 Z6037 58)⟩,⟨⟨(R u84 Z892 84),Z7778,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2018 71),Z3412,(R Z6844 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6870,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z7820,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2076,Z3503⟩,⟨⟨(R u71 Z330 71),(R Z7043 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1337 u94 94) u122 122),(R Z2342 u125 125),Z4006⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z7326,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R Z1655 u94 94),Z2613,(R Z4666 u60 60)⟩,⟨⟨(R u7 Z723 7),Z7626,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1855,(R (R (R Z3118 u116 116) u122 122) u123 123),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6921,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7849 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2164,Z3596⟩,⟨⟨(R u71 Z363 71),(R Z7133 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 (R u84 Z1425 84) 91),Z2404,(R Z4214 u42 42)⟩,⟨⟨Z583,Z7385,Z583,Z583⟩,Z1712,(R u117 Z2761 117),(R Z5333 u26 26)⟩,⟨⟨Z780,Z7713,Z780,Z780⟩,(R (R Z1949 u46 46) u54 54),(R u126 Z3291 126),Z6764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6982 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),(R u107 Z2230 107),Z3679⟩,⟨⟨(R u65 Z431 65),Z7176,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,Z2481,Z4411⟩,⟨⟨Z632,Z7455,Z632,Z632⟩,Z1761,Z2825,(R Z5400 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z7750 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3353,Z6811⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7006,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u84 Z1226 84),(R u107 Z2277 107),Z3866⟩,⟨⟨Z485,Z7267,Z485,Z485⟩,(R u91 Z1598 91),Z2503,Z4542⟩,⟨⟨Z687,Z7482,Z687,Z687⟩,Z1825,(R (R Z2900 u54 54) u64 64),(R u58 Z6281 58)⟩,⟨⟨(R u84 Z903 84),Z7791,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2023 71),Z3424,Z6849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16507 ok16507)
