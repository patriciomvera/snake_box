import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847487) (lf 12349259798) (lf 57349)) (node (lf 2080595991) (lf 954862086109429812) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 963864884968865836) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232641470535) (lf 126451354222692) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 13490004101) (lf 3309861) (lf 127554355527716) (lf 13490004101)) (node (lf 10773132750418740527108) (lf 900825487650652224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 8633941017687197483062) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818512) (lf 1103473178505953306) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10805715081) (lf 3359063) (lf 127556503011396) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 1008926169741606923) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 900825485301841984) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1103496271471706186) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 118209782161559) (lf 774702708119928856) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840787) (lf 7822320290746845429784) (lf 3959840787) (lf 3959840787)) (node (lf 16040730831) (lf 1035940071327170636) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 8781343810401557757964) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1204359) (lf 3195139) (lf 7453223280784909303834) (lf 1204359)) (node (lf 8191210140627843104918) (lf 1116991672695062580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732417495893935505438) (lf 9150620983040286703660) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 134702523547656) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 9887797105876965343236) (lf 3375413) (lf 7010555475006696325162) (lf 9887797105876965343236)) (node (lf 10847144912193109417990) (lf 1116998270033264704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853765) (lf 963870383332311094) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430625952) (lf 1103486373316771876) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470564) (lf 123154362925152) (lf 96768634470564) (lf 96768634470564)) (node (lf 99740291179273090748661770) (lf 1008911876358930496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 6124994647185017716744) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 88520954929301) (lf 1035911486239457304) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 1008889886931681304) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901283135817486237712) (lf 1008922871475208276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 8560054939110678544396) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 96767761055776) (lf 4630618117)) (node (lf 10805780625) (lf 1008906381149601846) (lf 10805780625) (lf 10805780625)) (node (lf 7084410014100092207262) (lf 7822320306140008218676) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1810651) (lf 1103489670241091596) (lf 1810651) (lf 1810651))) (node (node (lf 385055) (lf 3326271) (lf 127555160834096) (lf 385055)) (node (lf 15637880999) (lf 963882479503720524) (lf 15637880999) (lf 15637880999)) (node (lf 98530627489893313900199942) (lf 8633941019886220738618) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258211) (lf 1103512761730449446) (lf 7047258211) (lf 7047258211))) (node (node (lf 10182981044251920580612) (lf 3359091) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040468655) (lf 136348770959460) (lf 16040468655) (lf 16040468655)) (node (lf 5436448843) (lf 8265105225299742343240) (lf 5436448843) (lf 5436448843)) (node (lf 130857656139946) (lf 96766150443016) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1269787) (lf 954857688062918700) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 1008923970986836054) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 114358605185036) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 73735) (lf 3277079) (lf 6494019616045590200356) (lf 73735)) (node (lf 3422871587) (lf 954865384644313146) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231053472) (lf 981883682330198068) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025195735) (lf 1103496267847827476) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695919) (lf 3293511) (lf 1044946176573243466) (lf 1695919)) (node (lf 1044936280432230536) (lf 1008922873824018516) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8486466157489704943750) (lf 963872582355566650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 2007224) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 9150359763266782461976) (lf 11879702701) (lf 11879702701)) (node (lf 990904631520952460) (lf 1117002666804641864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856897103) (lf 114358336749576) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14832328853) (lf 94567060602924) (lf 14832328853) (lf 14832328853)) (node (lf 12416639129) (lf 900814490185564204) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 1053962166686482522) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956185273) (lf 122055723565076) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 286731) (lf 140753999085758) (lf 107762206408726) (lf 286731)) (node (lf 6375596055) (lf 963869282075574283) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454634) (lf 981879283478380588) (lf 104466155454634) (lf 104466155454634)) (node (lf 12618104422856248672326) (lf 136347495825508) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 7379382255801213173892) (lf 3260711) (lf 891813892429758502) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 963875879145439243) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 1103478676466827296) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 14027071633) (lf 3359067) (lf 8560226107782356140102) (lf 14027071633)) (node (lf 1417261) (lf 1035947770123173978) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 918839883811356736) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243941) (lf 1103509466014089296) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7895918115861830975622) (lf 837753102903230488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 7822338305145354944536) (lf 12148170899) (lf 12148170899)) (node (lf 14966972615) (lf 1035940071998275660) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 828752500785184780) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7010528444612839030810) (lf 1335435)) (node (lf 53330676293663) (lf 837769595577647158) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405471) (lf 7527091336166825705524) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 1103492968507588616) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 11611021453) (lf 3522869) (lf 8781442906086034505770) (lf 11611021453)) (node (lf 12282355879) (lf 981894678989979720) (lf 12282355879) (lf 12282355879)) (node (lf 918844288368394372) (lf 8634058111277509328950) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181492323) (lf 16443015204) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 96768634421388) (lf 126450683117579) (lf 96768634421388) (lf 96768634421388)) (node (lf 120410282221763) (lf 1116998268758032448) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 6272586614173472079880) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 101715631349911) (lf 810742494416699403) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319124) (lf 1116976278525476888) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085573325) (lf 1053958868151599188) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 12349341728) (lf 9463472261)) (node (lf 15100813457) (lf 100064887078966) (lf 15100813457) (lf 15100813457)) (node (lf 175926223028256) (lf 7822338320538517733428) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832804045) (lf 1103509461450686476) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187975) (lf 3440961) (lf 12752191550) (lf 1187975)) (node (lf 15637815461) (lf 112159246549068) (lf 15637815461) (lf 15637815461)) (node (lf 113812943986883) (lf 9150485882748046737466) (lf 113812943986883) (lf 113812943986883)) (node (lf 55531981545509) (lf 16443064362) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12147925139) (lf 3539315) (lf 12147925139) (lf 12147925139)) (node (lf 12819226791) (lf 1117019160485757030) (lf 12819226791) (lf 12819226791)) (node (lf 5167996941) (lf 981894676641169480) (lf 5167996941) (lf 5167996941)) (node (lf 925803) (lf 12349145096) (lf 925803) (lf 925803))) (node (node (lf 12550660251) (lf 963864884028997643) (lf 12550660251) (lf 12550660251)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151171) (lf 1053959967663226966) (lf 5839151171) (lf 5839151171)) (node (lf 2023655) (lf 82473304375316) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1122439) (lf 3490073) (lf 7453250307880231714852) (lf 1122439)) (node (lf 12013838499) (lf 963872580610506763) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1053941275965554740) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 1103512760522489876) (lf 15101321423) (lf 15101321423))) (node (node (lf 3288473613) (lf 3195211) (lf 15570763880) (lf 3288473613)) (node (lf 58827831894059) (lf 1035944471588290644) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 1008908577824047162) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 1103489673596534846) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 30238650343447) (lf 102263641554955) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686289) (lf 7527091320773662916632) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666798638) (lf 130851011411976) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14832377997) (lf 1116987274916986924) (lf 14832377997) (lf 14832377997)) (node (lf 106115288703129) (lf 8043699245025388494892) (lf 106115288703129) (lf 106115288703129)) (node (lf 186922681647124) (lf 1035947768579670106) (lf 186922681647124) (lf 186922681647124)) (node (lf 1121531563521933496) (lf 87970996813846) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548899) (lf 2105593) (lf 114359276273686) (lf 548899)) (node (lf 12819112095) (lf 98965107015732) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8486511174787770613804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609976533143) (lf 1103458883646619656) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 352267) (lf 3195179) (lf 1044936279760633894) (lf 352267)) (node (lf 99517413499013) (lf 1008911876090232843) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 918834386253217846) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 1103496268653133856) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1543675923) (lf 3539291) (lf 114362765934666) (lf 1543675923)) (node (lf 3020251173) (lf 119856096477274) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 8634031095177303195712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 16443621486) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1253401) (lf 918817891967762443) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 918817894384107544) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 963886875201421396) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 8781388846397831544844) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 3383707) (lf 12349292570) (lf 1597603)) (node (lf 10625612834976808763408) (lf 918834388602028086) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575583) (lf 819754095744565300) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 1103509461182251016) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 13758472325) (lf 3359035) (lf 111062083518506) (lf 13758472325)) (node (lf 8486322024707295297670) (lf 109957874253835) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1053942375477182518) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 1103478676869480486) (lf 7181459491) (lf 7181459491))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 128649974808587) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 1053947873438023744) (lf 129206509461699) (lf 129206509461699)) (node (lf 7181459499) (lf 87970057289736) (lf 7181459499) (lf 7181459499))) (node (node (lf 101715094446217) (lf 819749699509993516) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499191) (lf 1053925883205468184) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 9150621005030519259220) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 12349177868) (lf 2007253) (lf 2007253)))) (node (node (node (lf 10000375941) (lf 3293455) (lf 104464342564896) (lf 10000375941)) (node (lf 123708011454617) (lf 100064887177270) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 8486421107193269551156) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 1103473178103300116) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1302667) (lf 3178821) (lf 936856486981271620) (lf 1302667)) (node (lf 12416589961) (lf 112159246647372) (lf 12416589961) (lf 12416589961)) (node (lf 127007486189767) (lf 8486421110491804434490) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 1103496269726875696) (lf 6778560549) (lf 6778560549))) (node (node (lf 12147957909) (lf 3424633) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446959) (lf 1117021359777448042) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 1035937872303915080) (lf 114912724082829) (lf 114912724082829)) (node (lf 925797) (lf 7674728314962298044424) (lf 925797) (lf 925797))) (node (node (lf 14698373275) (lf 1008900880973791243) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 8486340038001930223660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 9150621006130030886998) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 91269397528596) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122313) (lf 3277083) (lf 7010555471708161441828) (lf 1122313)) (node (lf 15235080355) (lf 102261292744715) (lf 15235080355) (lf 15235080355)) (node (lf 6644359235) (lf 9150620987438333214772) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099679) (lf 1103478675795738646) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5435957257) (lf 3244369) (lf 108864402407486) (lf 5435957257)) (node (lf 129204361732267) (lf 981902375571374166) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874309) (lf 1053944574500438074) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 1103509464806129726) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 84022336846697872777953286) (lf 117656804573195) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 837753100285984792) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 8265123241897275113548) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 82472767504396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120957017735308) (lf 837768490630152203) (lf 120957017735308) (lf 120957017735308)) (node (lf 12953526425) (lf 9150503889449974857772) (lf 12953526425) (lf 12953526425)) (node (lf 117112149942421) (lf 1053965465221365856) (lf 117112149942421) (lf 117112149942421)) (node (lf 17181868252) (lf 91269531746326) (lf 17181868252) (lf 17181868252))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 6272613645666841002010) (lf 1204357)) (node (lf 14966579355) (lf 1053941278180196404) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 1053936877919043628) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108003719927611542) (lf 1103469878763061256) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1400971) (lf 3178801) (lf 114360350015526) (lf 1400971)) (node (lf 56628540137507) (lf 1053947875249963072) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111478853827) (lf 8634031089679745056822) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714698912) (lf 1103473179177041956) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3422740499) (lf 3375457) (lf 127557308317776) (lf 3422740499)) (node (lf 3020201997) (lf 123152013983755) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249731208) (lf 9150548936441364922432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 76974940848136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 18143619751945) (lf 981868287690473483) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140480991253) (lf 963853890657894424) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 981901273710936148) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 828755799320117260) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 828752502127362080) (lf 2483101701)) (node (lf 15100813471) (lf 954863182198259723) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 864790091213045812) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 1103475376589717516) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 139275) (lf 3522875) (lf 107763951239216) (lf 139275)) (node (lf 12416589991) (lf 109960223391816) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 9150620988537844842550) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 1103490771497566246) (lf 15504007331) (lf 15504007331))) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449600047) (lf 7517011979) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 8486421118188385828936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 828753600028393480) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 828750302635278484) (lf 900814492534374444) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11437512780695877238806) (lf 810742497637990444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 941365585509941392) (lf 8486484176279750525014) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221666949) (lf 3227925) (lf 122056528871456) (lf 13221666949)) (node (lf 2617548835) (lf 864793387331960843) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695649) (lf 963869283015376948) (lf 141300197695649) (lf 141300197695649)) (node (lf 52232909938767) (lf 1103486372243030036) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1433735) (lf 3162439) (lf 13289062470) (lf 1433735)) (node (lf 828759099600830600) (lf 1117004867103031372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7896134315035445444742) (lf 8634031091878768312378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 134703329247300) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 136348770959472) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510062301325) (lf 1035937872975020104) (lf 121510062301325) (lf 121510062301325)) (node (lf 827437) (lf 108860778528776) (lf 827437) (lf 827437))) (node (node (lf 10805797013) (lf 94564711235595) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974297) (lf 864785693166534700) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134467) (lf 8486511200076538052698) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 104463537258516) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 9740205138888510980100) (lf 3326241) (lf 107763145932836) (lf 9740205138888510980100)) (node (lf 1351717) (lf 102262098051083) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 837769592960401462) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 1103490770423824406) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731940489) (lf 3424597) (lf 8560181070686570725444) (lf 9731940489)) (node (lf 129204361715875) (lf 1035945571099918422) (lf 129204361715875) (lf 129204361715875)) (node (lf 12101532530700077023300) (lf 9150620990736868098106) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805189808295) (lf 1103509465208782916) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 100615582834835) (lf 9060614155) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 864774698050256920) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 981896876469731404) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 6493947545257412608012) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846491) (lf 900818890580885556) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 9150621011627589025888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248936159) (lf 855785094336987158) (lf 17248936159) (lf 17248936159)))))) (node (node (node (node (node (lf 155653) (lf 16577716415) (lf 999900282413105174) (lf 155653)) (node (lf 4228112411) (lf 954862082686615563) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 963864885774172204) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470487) (lf 1117019159478976612) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 10268844169) (lf 3162407) (lf 6494019617145101828134) (lf 10268844169)) (node (lf 10773348923200854310916) (lf 954868683179196480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 900819987743703094) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818464) (lf 134702523695130) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 11879456905) (lf 3408215) (lf 111063962566726) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 119855827943514) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455614601) (lf 900825486107148352) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 16443326538) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782145171) (lf 810731504870522904) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 8265042148516679974936) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 1053954470105088076) (lf 13893198023) (lf 13893198023)) (node (lf 7584161873) (lf 828750301761896460) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1335431) (lf 3227907) (lf 6272640667264605274138) (lf 1335431)) (node (lf 1318945) (lf 1116991672963498036) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 1053936878321745964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 1103486371437723656) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 81000834017446539126980612) (lf 3391797) (lf 7305703380186586021930) (lf 81000834017446539126980612)) (node (lf 11745419427) (lf 918844284206678088) (lf 11745419427) (lf 11745419427)) (node (lf 117111747289221) (lf 9150548930943806783542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103489671851704356) (lf 1859683) (lf 1859683))) (node (node (lf 14161191059) (lf 3539297) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 123152819290123) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 1035933474257403968) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016103) (lf 6493929528659879837704) (lf 16712016103) (lf 16712016103))) (node (node (lf 84122774184073) (lf 83571944325144) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 1035911484024848408) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487312) (lf 8634085149367948017748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 8781415867995595816972) (lf 2023635) (lf 2023635)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 891813892027105312) (lf 2483200005)) (node (lf 12953329817) (lf 1008906378532012043) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 900818888232075316) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1103490769752735756) (lf 15101305045) (lf 15101305045))) (node (node (lf 647215) (lf 3350935) (lf 130853695766576) (lf 647215)) (node (lf 15637733513) (lf 963882479772155980) (lf 15637733513) (lf 15637733513)) (node (lf 98531217785703672605851654) (lf 7896107285733515526202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139264549) (lf 1103478677137915946) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10268876947) (lf 3391859) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 126452897808486) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 963880278131654728) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 882806691161735176) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10404224882845061103626) (lf 954857684640038923) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 819749696892747820) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 8486511197877514797142) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 122055186694156) (lf 2040055) (lf 2040055)))) (node (node (node (lf 188423) (lf 3293463) (lf 828755800930730020) (lf 188423)) (node (lf 6644097059) (lf 954865381221548043) (lf 6644097059) (lf 6644097059)) (node (lf 1153027619828400288) (lf 1008905279289163828) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321435) (lf 16442884116) (lf 15101321435) (lf 15101321435))) (node (node (lf 7600842271574581133446) (lf 3342663) (lf 13960151120) (lf 7600842271574581133446)) (node (lf 1044936280432214152) (lf 116557293060180) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 9150548933142830039098) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 134705074077790) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7822230218758660702340) (lf 83571943604235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 7527082313574408159256) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989720716) (lf 954875277900152908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856897071) (lf 8560226073697495678984) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832328845) (lf 94565516541963) (lf 14832328845) (lf 14832328845)) (node (lf 16711622839) (lf 900814490990870572) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 119854284439642) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 548875) (lf 140753998954686) (lf 108861718052886) (lf 548875)) (node (lf 6375858207) (lf 981883683873701940) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454618) (lf 981879284283686956) (lf 104466155454618) (lf 104466155454618)) (node (lf 12618104422856248672278) (lf 1053968764158951526) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1138699) (lf 3309863) (lf 936849888703545382) (lf 1138699)) (node (lf 12148121765) (lf 981890280943468608) (lf 12148121765) (lf 12148121765)) (node (lf 46734143692867) (lf 7896125297933001785398) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025212113) (lf 134702523744288) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 14027202705) (lf 3391835) (lf 122059079008326) (lf 14027202705)) (node (lf 26941055131685) (lf 1035947770391609434) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 8486421113790339317824) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755045) (lf 1103512764549021776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7896026202252887867526) (lf 864774700399067160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550856883) (lf 7896125281440327368728) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7674611231267590848538) (lf 1597579)) (node (lf 35736342700049) (lf 864791193073483830) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575611) (lf 7896026217641687826484) (lf 12953575611) (lf 12953575611)) (node (lf 12765570287405265141786) (lf 1103496267042521096) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 13758505101) (lf 3359031) (lf 909828291207708714) (lf 13758505101)) (node (lf 15503581351) (lf 1008916276754251848) (lf 15503581351) (lf 15503581351)) (node (lf 954873085387358340) (lf 1008906378800791606) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913024067) (lf 1103503965503078436) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013756563) (lf 3359079) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 126453166162020) (lf 3288719403) (lf 3288719403)) (node (lf 129206375243971) (lf 8634112159970596012096) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 84671522357256) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462601) (lf 810742500255236140) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002839869819446395028) (lf 8634112137980363456536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085573321) (lf 116555749556308) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 999900283084193824) (lf 10000343173)) (node (lf 15101075617) (lf 1035927978913873974) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047604256) (lf 7896125296833490157620) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810645) (lf 1103464382010146836) (lf 1810645) (lf 1810645))) (node (node (lf 1302673) (lf 3506497) (lf 1044939579503476798) (lf 1302673)) (node (lf 12416491657) (lf 112159514984524) (lf 12416491657) (lf 12416491657)) (node (lf 118210990497987) (lf 7822338323837052616762) (lf 118210990497987) (lf 118210990497987)) (node (lf 7047258181) (lf 1103509463463952426) (lf 7047258181) (lf 7047258181))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 128651921064042) (lf 16040452263) (lf 16040452263)) (node (lf 5436448837) (lf 981894677446475848) (lf 5436448837) (lf 5436448837)) (node (lf 876645) (lf 999900281473581064) (lf 876645) (lf 876645))) (node (node (lf 14698143899) (lf 981879285827190828) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 7527109346167288709164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151123) (lf 117655261184086) (lf 5839151123) (lf 5839151123)) (node (lf 2023639) (lf 7453178241490100633620) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1237127) (lf 3522841) (lf 8560054952304818077732) (lf 1237127)) (node (lf 15235063971) (lf 981886982408585274) (lf 15235063971) (lf 15235063971)) (node (lf 6644342851) (lf 98963563511860) (lf 6644342851) (lf 6644342851)) (node (lf 15101321375) (lf 1103469879702585366) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435957261) (lf 3244363) (lf 15973417070) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 116557293158484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874311) (lf 8634085135074296856634) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 1103492972131467326) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47832447000599) (lf 109960223064075) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766673) (lf 819738701776470040) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376005711) (lf 8265105227498765598796) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 8781650052977196253192) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14832279693) (lf 819754097288069172) (lf 14832279693) (lf 14832279693)) (node (lf 12416622745) (lf 8265060173910305767468) (lf 12416622745) (lf 12416622745)) (node (lf 1531270608053633044) (lf 1053962167089184858) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 6272631657866327261206) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105569) (lf 122055857782806) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 98962757812235) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 1008900882047959084) (lf 1564735) (lf 1564735)) (node (lf 1108007568553951430) (lf 1103463281693196296) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 614411) (lf 3244331) (lf 107763280150566) (lf 614411)) (node (lf 810742502000967812) (lf 105562176782400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 8486421108292781178934) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 16442982432) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812111379) (lf 3277151) (lf 122059347443786) (lf 1812111379)) (node (lf 26941055082509) (lf 1117012563415990362) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 954868681635692608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 1103509466953613406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 18143619768341) (lf 954846692946640920) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 954846690597830680) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 8634040113371674230868) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 6272640659568023879692) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 1044936278955327514) (lf 7158066364012550996100)) (node (lf 10625756950164884619280) (lf 918834384642424843) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911309487) (lf 7527109350565335220276) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253867210) (lf 1103464381473275916) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112711552835717) (lf 3391803) (lf 127554758180906) (lf 112711552835717)) (node (lf 11879637157) (lf 109960491728968) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 100063075139638) (lf 47833655337027) (lf 47833655337027)) (node (lf 106993846205060452603936802) (lf 134702523793446) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 29138736029715) (lf 3309929) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 128652189450340) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 1116998268758130752) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 101715631349897) (lf 837764092583575563) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 1116976278525575192) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 1053958868554301524) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007221) (lf 1044936278015803404) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 107762877497376) (lf 11074117765)) (node (lf 123708011454609) (lf 1116992772206690358) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 918833287546896436) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034767) (lf 1103475377126588436) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1433739) (lf 3195205) (lf 13154844740) (lf 1433739)) (node (lf 15637881009) (lf 112157702848523) (lf 15637881009) (lf 15637881009)) (node (lf 127008023060679) (lf 8633995063081749282874) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134550210374361710628) (lf 16443113520) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 62126769446957) (lf 136347495825415) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1053952271081832520) (lf 112713566560397) (lf 112713566560397)) (node (lf 925773) (lf 107761266884616) (lf 925773) (lf 925773))) (node (node (lf 120409073901723) (lf 1008900883859898412) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 837764096207568940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 1053959968065929302) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 40133852209157) (lf 3326235) (lf 8560081973902582349860) (lf 40133852209157)) (node (lf 12013887651) (lf 1035930177937129530) (lf 12013887651) (lf 12013887651)) (node (lf 6644392003) (lf 1053941276368257076) (lf 6644392003) (lf 6644392003)) (node (lf 14967070927) (lf 134702523662358) (lf 14967070927) (lf 14967070927))) (node (node (lf 3288604689) (lf 3342673) (lf 114361960628286) (lf 3288604689)) (node (lf 102815948431523) (lf 1008923973335646294) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 102262098395194) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 1103490773510832196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517438318590189256710) (lf 119855827861515) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 8633913979596758794264) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 981896875664425036) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 6051225687487578062860) (lf 16040943823) (lf 16040943823))) (node (node (lf 120956615032972) (lf 837768496066019380) (lf 120956615032972) (lf 120956615032972)) (node (lf 16711688377) (lf 7896161321232462676012) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 123152819322976) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001711) (lf 8560036930209727168534) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 6272631660065350516762) (lf 1335429)) (node (lf 12819095703) (lf 98965107114036) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 94565517000748) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108007568553853078) (lf 1103472077786349576) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1663115) (lf 3211569) (lf 122056931524646) (lf 1663115)) (node (lf 56628540203047) (lf 105562176880704) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 954863184077553718) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 1103475378200330276) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5570224147) (lf 3408225) (lf 130855843250256) (lf 5570224147)) (node (lf 97318390292645) (lf 123154631262304) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 981890278594658368) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 828743704423596040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1261025489527685140) (lf 1008889888475185176) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347856932) (lf 981868288362102808) (lf 169328347856932) (lf 169328347856932)) (node (lf 62128917192777) (lf 8634058127770183745620) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 7010528436916257636364) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 90170691190816) (lf 4630585349)) (node (lf 106113677910169) (lf 963870384875814966) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 864790092018352180) (lf 12819325087) (lf 12819325087)) (node (lf 15101305051) (lf 1103478675124649996) (lf 15101305051) (lf 15101305051))) (node (node (lf 253969) (lf 3244351) (lf 108863462883376) (lf 253969)) (node (lf 11879637129) (lf 109960491827272) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 1053942375879884854) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442819) (lf 16443031590) (lf 15772442819) (lf 15772442819))) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 9329049700) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456714) (lf 918844282663174216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 91268592222216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 828746454143238280) (lf 918828887084204039) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091763) (lf 8486313016404165951532) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322190992) (lf 8634058128869695373398) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 127554087092256) (lf 13221798021)) (node (lf 2885984291) (lf 900822189115768890) (lf 2885984291) (lf 2885984291)) (node (lf 141300197630113) (lf 963869283820683316) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393756454942) (lf 1103489670777962516) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695879) (lf 3211591) (lf 999907981276201030) (lf 1695879)) (node (lf 1044936280432230564) (lf 963886877550231636) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8486430125394151096454) (lf 954865383100809274) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925125) (lf 3187075) (lf 12147925125) (lf 12147925125)) (node (lf 91882494649641645491191824) (lf 7527046284777389129752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990906280989769924) (lf 9150620998433449492552) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 630829) (lf 8191246156226359771144) (lf 630829) (lf 630829))) (node (node (lf 10805797005) (lf 94567328940076) (lf 10805797005) (lf 10805797005)) (node (lf 12953526455) (lf 864785693971841068) (lf 12953526455) (lf 12953526455)) (node (lf 14430134419) (lf 8634085152666482901082) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 107762072190996) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 9740205143286557491204) (lf 3178789) (lf 108862657576996) (lf 9740205143286557491204)) (node (lf 55528894275619) (lf 102263910432826) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 837769593765707830) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 1103492969447112726) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10805715085) (lf 3473749) (lf 114362363281476) (lf 10805715085)) (node (lf 129205167055019) (lf 117656804786262) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 1053944574903140410) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394310) (lf 1103496271203270726) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118207768879251) (lf 136348502523915) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 8633941001194523066392) (lf 3691405347) (lf 3691405347)) (node (lf 14027448523) (lf 1008918473428697164) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 828747003226963980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214846487) (lf 918833289090400308) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 954857686519414828) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 1053965465624068192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936127) (lf 882806692101259286) (lf 17248936127) (lf 17248936127)))))) (node (node (node (node (node (lf 286725) (lf 16040845503) (lf 1044936278686892054) (lf 286725)) (node (lf 6375596059) (lf 954862086377865268) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 9150548925446248644652) (lf 105015911211163) (lf 105015911211163)) (node (lf 47834326425623) (lf 128650377511012) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 13490069641) (lf 3211559) (lf 8191147093527231856678) (lf 13490069641)) (node (lf 11611185315) (lf 954868679756480523) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 900819988549009462) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 1103472079396962336) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14026940553) (lf 3424599) (lf 8560199086184591867974) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 119853479051275) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 9150485886046581620800) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870067985174806694) (lf 1103509465611436106) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118209782210711) (lf 819738704125280280) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 900803495069286424) (lf 12550840499) (lf 12550840499)) (node (lf 14966972619) (lf 112157703045196) (lf 14966972619) (lf 14966972619)) (node (lf 7584161841) (lf 87970325725196) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597575) (lf 3252619) (lf 6494019610548032061466) (lf 1597575)) (node (lf 35736342749209) (lf 837769595309211702) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405495) (lf 9150638997438796218412) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275482) (lf 1103489669972656136) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 9887797121270128132100) (lf 3424565) (lf 7453277332776530870314) (lf 9887797121270128132100)) (node (lf 12282290339) (lf 954873081225707592) (lf 12282290339) (lf 12282290339)) (node (lf 954875284611965122) (lf 981884781036519478) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6913040483) (lf 1103490771363348516) (lf 6913040483) (lf 6913040483))) (node (node (lf 10403111059) (lf 3309923) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 1117015861950873696) (lf 96768634470540) (lf 96768634470540)) (node (lf 120410416455883) (lf 1053947873035321408) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257865) (lf 828744803935240200) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462613) (lf 1116976279532273688) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 1053925882802765848) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298454544) (lf 1008922872280514644) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 909828290536620064) (lf 4630683653)) (node (lf 15100813465) (lf 100064618643510) (lf 15100813465) (lf 15100813465)) (node (lf 35738356162593) (lf 900818889037381684) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1103496267310956556) (lf 15101305037) (lf 15101305037))) (node (node (lf 81605370723245044590002182) (lf 3375425) (lf 891817192172601406) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 981896874993221643) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821735768226848774) (lf 900822186766958650) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778806341) (lf 134702523826218) (lf 6778806341) (lf 6778806341))) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 126451354222603) (lf 12819226795) (lf 12819226795)) (node (lf 5167996997) (lf 963880278936961096) (lf 5167996997) (lf 5167996997)) (node (lf 129207784521898) (lf 891813890416492552) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10404368998033136959498) (lf 954857688331354156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841239) (lf 8633895976193365557292) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 1008923971792142422) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 127552744914956) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3326231) (lf 7010528450110397169700) (lf 319495)) (node (lf 11208532131) (lf 954865384912748602) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1008905280094470196) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 1103503964429336596) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140957193) (lf 3457353) (lf 1044949475108126800) (lf 1140957193)) (node (lf 1400875) (lf 116554944118795) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 981886980059775034) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 134705745166440) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1237015) (lf 98965106622475) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 810731502521712664) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 8486457149184428113996) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 122054918258696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805747853) (lf 94567329038380) (lf 10805747853) (lf 10805747853)) (node (lf 136901614297241) (lf 7822338316140471222316) (lf 136901614297241) (lf 136901614297241)) (node (lf 46734814781461) (lf 1117012562409193562) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 6272586621870053474326) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 286739) (lf 140753462083774) (lf 8191246163922941165590) (lf 286739)) (node (lf 10805829787) (lf 981883680853491723) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 9150566939844758159404) (lf 104466155389082) (lf 104466155389082)) (node (lf 12618104419007622332438) (lf 1117019159479058534) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 106507) (lf 3326247) (lf 12349390886) (lf 106507)) (node (lf 11611185285) (lf 981890277923356683) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 8043699250522946633782) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 1103486373048336416) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7674638256168252833928) (lf 3440987) (lf 127556637229126) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 1053962168632688730) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 918839884616663104) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273498697) (lf 16443490398) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7896026205551489900678) (lf 900803497418096664) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388643) (lf 8265060162915189489688) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 1053954470507790412) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7453223273088327909388) (lf 974931) (lf 974931)))) (node (node (node (lf 1335443) (lf 3514795) (lf 93468823470106) (lf 1335443)) (node (lf 53330676293657) (lf 864791188308672523) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575607) (lf 819754094939258932) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066955) (lf 16442785800) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112711552868493) (lf 3408183) (lf 12349423658) (lf 112711552868493)) (node (lf 15503646887) (lf 109957874253831) (lf 15503646887) (lf 15503646887)) (node (lf 954875284410613892) (lf 8486511180285328752694) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024035) (lf 1103509463061299236) (lf 6913024035) (lf 6913024035))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 128649974808583) (lf 3288719399) (lf 3288719399)) (node (lf 129207314784459) (lf 1035933474928508992) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 6125039683181291503624) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520954912905) (lf 819749699241558060) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098977826827436180) (lf 1035911484695953432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085556937) (lf 1117009263874310228) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019663920054450) (lf 909828289194442764) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 1044936279357980704) (lf 11074084997)) (node (lf 106113677861009) (lf 1053942377423388726) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222913568) (lf 8043699249423435006004) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810637) (lf 1103469879568367636) (lf 1810637) (lf 1810637))) (node (node (lf 1433745) (lf 3522881) (lf 1071961177267748926) (lf 1433745)) (node (lf 15637880997) (lf 1035940073541779532) (lf 15637880997) (lf 15637880997)) (node (lf 127007083520195) (lf 7896125300132025040954) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047258149) (lf 134702523875376) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 128650377510923) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 1008916274405441608) (lf 44535388872717) (lf 44535388872717)) (node (lf 876621) (lf 104462731952136) (lf 876621) (lf 876621))) (node (node (lf 12550627475) (lf 981879282806915083) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 7896044227642150830124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586579) (lf 1117010363385938006) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 828750302298767380) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1368199) (lf 3162395) (lf 8781415881189735350308) (lf 1368199)) (node (lf 11476983971) (lf 981886979388424203) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1116991671688265780) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 1103472078725873686) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2214731785) (lf 3342667) (lf 1044957171689521246) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 1117009264881107028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 1008908578629353530) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 1103496270666399806) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 47832446984211) (lf 112159246352395) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460881) (lf 8633895965198249279512) (lf 12953460881) (lf 12953460881)) (node (lf 7449747535) (lf 963882477154910284) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 81373255860236) (lf 16040943847) (lf 16040943847))) (node (node (lf 87971266199692) (lf 819754091852234763) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622837) (lf 918828888695078956) (lf 16711622837) (lf 16711622837)) (node (lf 1531270608053633044) (lf 1117012562409291866) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 828752501456273430) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 1106053) (lf 2105537) (lf 127553416003606) (lf 1106053)) (node (lf 10671579287) (lf 98965375451188) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 9150593961442522431532) (lf 35738356244535) (lf 35738356244535)) (node (lf 999917328870719638) (lf 1103464381204840456) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1155211) (lf 3260715) (lf 108862791794726) (lf 1155211)) (node (lf 1368103) (lf 105559827677195) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 918834387058524214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 1103503965234642976) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5570207763) (lf 3318163) (lf 127556905664586) (lf 5570207763)) (node (lf 3288703013) (lf 1117012563684425818) (lf 3288703013) (lf 3288703013)) (node (lf 1044945627757707400) (lf 963875880085143616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 1103512766159634536) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13745439023113) (lf 963853892201398296) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 954846691403137048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 963886876006727764) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987)))) (node (node (node (lf 872488965) (lf 3211529) (lf 108861986488346) (lf 872488965)) (node (lf 10805829785) (lf 918834388870463542) (lf 10805829785) (lf 10805829785)) (node (lf 105015911309471) (lf 837768493448773684) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253867162) (lf 1103472078054785036) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 13758734477) (lf 3440955) (lf 936849889374634032) (lf 13758734477)) (node (lf 12416508069) (lf 1035937874518523976) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 1116992771199893558) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772475619) (lf 1103486373450989606) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801122323) (lf 3342697) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 7517011975) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 7896125307828606435400) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 828752500516749320) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6789122479188201341064) (lf 837764098019508268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512784544503578662) (lf 7527082324569524437036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 1117009263874408532) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 108862389141536) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 1116992772475125814) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 954862083760619572) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001999) (lf 1103478675661520916) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1695883) (lf 3227973) (lf 1044942878038360132) (lf 1695883)) (node (lf 15637815433) (lf 112159515082828) (lf 15637815433) (lf 15637815433)) (node (lf 127008023044291) (lf 918836586081779770) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1103509463866605616) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446929) (lf 136348502524016) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301381) (lf 109958679789640) (lf 121510062301381) (lf 121510062301381)) (node (lf 925741) (lf 8560172030501967134728) (lf 925741) (lf 925741))) (node (node (lf 120409073868947) (lf 94564711235591) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 9150422824656682041388) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916691) (lf 1117010363386036310) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 936849887495585812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9739988966106397196292) (lf 3244321) (lf 855785095276511268) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 1053944576715079738) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1116991671688364084) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 1103486372377247766) (lf 14967070879) (lf 14967070879))) (node (node (lf 5436088337) (lf 3375445) (lf 7674737355146901635140) (lf 5436088337)) (node (lf 129204227498147) (lf 1008923970718318603) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 1116994970223149114) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 1103496271069052996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84023517546408279848181766) (lf 123154362793995) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 837753101091291160) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 8486484170782192386124) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 6125012663782550487052) (lf 16040943791) (lf 16040943791))) (node (node (lf 120957017686156) (lf 864790093561856052) (lf 120957017686156) (lf 120957017686156)) (node (lf 16711622809) (lf 8043735273822407524396) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 1117015860944076896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001695) (lf 6494019608349008805910) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 6493992588950267789338) (lf 1597573)) (node (lf 14966579351) (lf 98963563118603) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 1116987273641754668) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798001593970114710) (lf 1103473177297993736) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1155085) (lf 3244337) (lf 127554489745446) (lf 1155085)) (node (lf 10846928735012479320070) (lf 105560632983563) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 963870382527004726) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 1103478676735262756) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10134659219) (lf 3440993) (lf 127558247841886) (lf 10134659219)) (node (lf 97318390292621) (lf 1035951068658057312) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 8634058116775067467840) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 81372987424776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1261025489527685128) (lf 83571944226840) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347856916) (lf 981868289167409176) (lf 169328347856916) (lf 169328347856916)) (node (lf 53331750363153) (lf 981901274516242516) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 7305676342096147333132) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 828753601639006240) (lf 1409392645)) (node (lf 123705863954585) (lf 981884783385329718) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819292335) (lf 9150449850652492824628) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 134702523580428) (lf 14832853205) (lf 14832853205))) (node (node (lf 253963) (lf 3277119) (lf 114361021104176) (lf 253963)) (node (lf 15637815463) (lf 1117002667811340360) (lf 15637815463) (lf 15637815463)) (node (lf 56630687883331) (lf 1116992771199991862) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 1103503965637296166) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801122309) (lf 3342703) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702695) (lf 136348502524004) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 954873078876897352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 8191102041038283653128) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 828750302635278472) (lf 918828887084204043) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107957911) (lf 810742498443296812) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322158224) (lf 981902374027870294) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 8560199054298754662412) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 6272640672762163413028) (lf 7231862348606289805445)) (node (lf 6644080675) (lf 918836583665713163) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620231119024) (lf 9150548929844295155764) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913153249393488019486) (lf 1103490770289606676) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1433759) (lf 3227975) (lf 1044943977549987910) (lf 1433759)) (node (lf 1044931881714614408) (lf 981901276059746388) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 963872581550260282) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808365639) (lf 134703731900490) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 11216124835161333678096) (lf 774702705502683160) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 936861435992506508) (lf 1053952271484534856) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 14832378011) (lf 1053936880133685292) (lf 14832378011) (lf 14832378011)) (node (lf 106115288719513) (lf 9150449846254446313516) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698569923) (lf 1008926170815397978) (lf 14698569923) (lf 14698569923)) (node (lf 25233924200) (lf 108861583835156) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 9740205143287027277830) (lf 3195173) (lf 114360215797796) (lf 9740205143287027277830)) (node (lf 29140078338053) (lf 1116994971229945914) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624729795) (lf 7379562420672666271798) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 16442900502) (lf 1843297) (lf 1843297))) (node (node (lf 11879456909) (lf 3490133) (lf 8560226106682844512324) (lf 11879456909)) (node (lf 129205167022243) (lf 117657073221718) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595147973) (lf 1116994970223247418) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 16443293766) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 100615985504407) (lf 774702707851493400) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 864774698855563288) (lf 3691405331) (lf 3691405331)) (node (lf 14027448519) (lf 1008918474234003532) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 7305604284502109274124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4228128799) (lf 918833285130780683) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 9150539918246993887276) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1098999269653250196) (lf 1117015860944175200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248805055) (lf 891813891356016662) (lf 17248805055) (lf 17248805055)))))) (node (node (node (node (node (lf 548869) (lf 140753999085790) (lf 1071957876451164182) (lf 548869)) (node (lf 4228112407) (lf 963869285364187188) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 8265123224305089069100) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 1117021358502264932) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 13490135177) (lf 3227943) (lf 8781442903887011250214) (lf 13490135177)) (node (lf 12148056227) (lf 963875882433953856) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 9150485880549023481910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 1103473178908606496) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11879587985) (lf 3490135) (lf 114362497499206) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 119856096378970) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035269) (lf 7896125303430559924288) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 16443375696) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 837753102634795032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 900803495874592792) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 1117004865827799116) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 6272631652368769122316) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1204363) (lf 3293443) (lf 828755800259641370) (lf 1204363)) (node (lf 53328528793625) (lf 837769590141796363) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405487) (lf 1116987273641852972) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 1103490769484300296) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 95117487743109) (lf 3506485) (lf 8560081977201117233194) (lf 95117487743109)) (node (lf 15503515811) (lf 963880280480464968) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 8486484158687564480566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 1103496268921569316) (lf 7181475939) (lf 7181475939))) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (node (lf 95119165653132) (lf 126452897726564) (lf 95119165653132) (lf 95119165653132)) (node (lf 129206509478091) (lf 105560633278528) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016073) (lf 82472499068936) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520954929289) (lf 1116976279800709144) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098979476296319140) (lf 83570400722968) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912858317001) (lf 1035944469373681748) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 936849888300892192) (lf 4630814725)) (node (lf 12953329809) (lf 100062269456395) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028272) (lf 9150485879449511854132) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 16442818572) (lf 1843421) (lf 1843421))) (node (node (lf 1187979) (lf 3408193) (lf 909831590682116158) (lf 1187979)) (node (lf 11879620745) (lf 112156897542151) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 900822187572265018) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806309) (lf 1103496269324222506) (lf 6778806309) (lf 6778806309))) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 126453166243942) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 9150548940839411433544) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 936849886690279432) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10671579283) (lf 963864887317676076) (lf 10671579283) (lf 10671579283)) (node (lf 105015642742935) (lf 819749697698054188) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619411) (lf 1035945568885309526) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 828744804740546580) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 581639) (lf 3408153) (lf 7305676355290286866468) (lf 581639)) (node (lf 11476967587) (lf 963872583899070522) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1035926877187637300) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 1103509461987557396) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731789) (lf 3162443) (lf 14899675230) (lf 2214731789)) (node (lf 58827831877675) (lf 116557561495636) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 981886980865081402) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 134706147819630) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 30238247673875) (lf 100064618266635) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953460909) (lf 810731503327019032) (lf 12953460909) (lf 12953460909)) (node (lf 5436465227) (lf 954875278705459276) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 127552476479496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832378005) (lf 1116987274648551468) (lf 14832378005) (lf 14832378005)) (node (lf 12953526453) (lf 7896125292435443646508) (lf 12953526453) (lf 12953526453)) (node (lf 186922681647172) (lf 8634112174264247173210) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058410315284664) (lf 828750302432985110) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 548883) (lf 135255903944894) (lf 111060741341206) (lf 548883)) (node (lf 10805829783) (lf 981883684142137396) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 1008900881242652716) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976631495) (lf 1117021358502314090) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 221195) (lf 3162411) (lf 999900283486847014) (lf 221195)) (node (lf 12148056197) (lf 1008911878707740736) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 1103489671583268896) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1204243) (lf 3490139) (lf 130855172161606) (lf 1204243)) (node (lf 24741897609229) (lf 1053962168901124186) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 954868680830386240) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642343) (lf 16443572328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7896026205551422750854) (lf 918817895927611416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 918817893578801176) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1117004865827897420) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 8560027917512914272268) (lf 974899) (lf 974899)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8191120065332397817882) (lf 1597587)) (node (lf 53330676293649) (lf 900819990092513334) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 8486322028001467220020) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 1103503963624030216) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11610988677) (lf 3522871) (lf 1044936280029069354) (lf 11610988677)) (node (lf 127005875298467) (lf 109960223293512) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284611965060) (lf 1035927976699265078) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7181459523) (lf 1103512761596231716) (lf 7181459523) (lf 7181459523))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 128651921014884) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 9150620994035402981440) (lf 120410416439491) (lf 120410416439491)) (node (lf 7181459531) (lf 828750301493461000) (lf 7181459531) (lf 7181459531))) (node (node (lf 101715631349909) (lf 819749693805658123) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296204436) (lf 9150620972045170425880) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912724066449) (lf 1035944470044786772) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221568645) (lf 3260687) (lf 1071957877122252832) (lf 13221568645)) (node (lf 123705863905425) (lf 100064618741814) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389105) (lf 918833286741590068) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911))) (node (node (lf 1695889) (lf 3547567) (lf 891820490707484740) (lf 1695889)) (node (lf 15637717129) (lf 112157702848519) (lf 15637717129) (lf 15637717129)) (node (lf 118211393167559) (lf 918836585276473402) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 1103490772168654896) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10268876933) (lf 3408249) (lf 10268876933) (lf 10268876933)) (node (lf 1450033) (lf 128652189499498) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1008916275210747976) (lf 114912724082885) (lf 114912724082885)) (node (lf 876589) (lf 7305793433487435923464) (lf 876589) (lf 876589))) (node (node (lf 14698111123) (lf 981879286095626284) (lf 14698111123) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 837764095402262572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 1035945569556414550) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 87970862596116) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1630343) (lf 3244315) (lf 828759099465662500) (lf 1630343)) (node (lf 12013854883) (lf 981886982677020730) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 1035926877858742324) (lf 5570617411) (lf 5570617411)) (node (lf 14967070935) (lf 1103473178237517846) (lf 14967070935) (lf 14967070935))) (node (node (lf 3288473609) (lf 3178833) (lf 1071984267011932264) (lf 3288473609)) (node (lf 102816082665643) (lf 1117009265149542484) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 1035930175722520634) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288199) (lf 16443228222) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 47832447049751) (lf 116557292929035) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 819738702581776408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302214727) (lf 963882477960216652) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 6272568601973985820684) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120957017735316) (lf 837768495797583924) (lf 120957017735316) (lf 120957017735316)) (node (lf 136901614280857) (lf 918828889500385324) (lf 136901614280857) (lf 136901614280857)) (node (lf 186922681532436) (lf 1035951066443448416) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 90170020102166) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 1138821) (lf 17249018081) (lf 130851950936086) (lf 1138821)) (node (lf 12819095707) (lf 1035926879402246196) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 1035922479141126188) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108007568553951382) (lf 1103466580228128776) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1269899) (lf 3309867) (lf 111061815083046) (lf 1269899)) (node (lf 30239724199971) (lf 1053947873035026443) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713432342723) (lf 954863183272247350) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942032) (lf 1103509462792863776) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1812127763) (lf 3342687) (lf 122059750096976) (lf 1812127763)) (node (lf 3288702989) (lf 123154362826848) (lf 3288702989) (lf 3288702989)) (node (lf 1044949476249747592) (lf 8634040102376557953088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454227529) (lf 6272523563778688778248) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143619768329) (lf 981868290710913048) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 963853889852588056) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9150548947436481200212) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 6494019602851450667020) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 111061009776666) (lf 1409359877)) (node (lf 12953329823) (lf 954863185621057590) (lf 12953329823) (lf 12953329823)) (node (lf 12819325111) (lf 837768494254080052) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 1103473177566429196) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 7527046280383705464964) (lf 3506491) (lf 12349472816) (lf 7527046280383705464964)) (node (lf 15637733541) (lf 1053952273028038728) (lf 15637733541) (lf 15637733541)) (node (lf 47834058006599) (lf 1035927977370370102) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 1103489671985922086) (lf 15504007363) (lf 15504007363))) (node (node (lf 29138736029701) (lf 3244399) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449468967) (lf 9060614244) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 918844281857867848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 90169080578056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 720660063086346376) (lf 864785690750451723) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512784544503578646) (lf 7896017206044386557996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 981902373222563926) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 7453376395475658784780) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 114359947362336) (lf 11074183301)) (node (lf 1335331) (lf 864793392096739386) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 954862084565925940) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690001951) (lf 134702523645972) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1302663) (lf 3293509) (lf 936857586492899398) (lf 1302663)) (node (lf 15637880969) (lf 1117004866834595916) (lf 15637880969) (lf 15637880969)) (node (lf 127008023109831) (lf 954865382295502906) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 134702926594110) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 136347495825419) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 1117002666804543560) (lf 114912724033677) (lf 114912724033677)) (node (lf 827469) (lf 7674737322161552801800) (lf 827469) (lf 827469))) (node (node (lf 8043618172539877081226) (lf 94567060504620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 7527136367765052981292) (lf 12416639157) (lf 12416639157)) (node (lf 14698602707) (lf 1008926170010091610) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 12349243412) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 12349374500) (lf 79791760533807327459983364)) (node (lf 8338730055520019054755) (lf 102263641997370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 7527109351664846848054) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 1103489670912180246) (lf 14967038159) (lf 14967038159))) (node (node (lf 5436219409) (lf 3391829) (lf 108864805060676) (lf 5436219409)) (node (lf 129205167038635) (lf 117656804687958) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 1035930176393625658) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 16443277380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 128651921014795) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 7379562404179991855128) (lf 3557187619) (lf 3557187619)) (node (lf 7449731143) (lf 8634058123372137234508) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 6272586616372495335436) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 864790088797028363) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594008) (lf 954857685714108460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1098999269653364884) (lf 1035951067114553440) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001663) (lf 96767089967126) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 828752501724708890) (lf 1138823)) (node (lf 14966841503) (lf 98965375549492) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 1035922479812231212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 1103478674856214536) (lf 1794139) (lf 1794139))) (node (node (lf 9887652990688889487364) (lf 3309873) (lf 828759099868315690) (lf 9887652990688889487364)) (node (lf 10847144907794593103878) (lf 1116998269764829248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 8486466144289054965814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564843680) (lf 134702523777060) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 1053965467167572064) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 981890279399964736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 6051207670890045292552) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1261025489527668744) (lf 83569594793995) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387137825643986964) (lf 1008889886126374936) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192721) (lf 9150566961834990714964) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 91270202834976) (lf 2483134469)) (node (lf 123708011454623) (lf 981884780365135883) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819292319) (lf 7527172400960118521908) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1103486371706159116) (lf 14832853197) (lf 14832853197))) (node (node (lf 647179) (lf 3309887) (lf 122057602613296) (lf 647179)) (node (lf 12416508041) (lf 954875276826345483) (lf 12416508041) (lf 12416508041)) (node (lf 56630687948871) (lf 864793389747929146) (lf 56630687948871) (lf 56630687948871)) (node (lf 1053968771877191842) (lf 1103509463195516966) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819243183) (lf 136347495727115) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 954873079682203720) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 6494019600652427411464) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 828750302635262088) (lf 918828891312324652) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015777091751) (lf 9150395803058917769260) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229187940496) (lf 9150566962934502342742) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798647) (lf 8781559983183671934988) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1105927) (lf 3227927) (lf 828753601907441700) (lf 1105927)) (node (lf 2886000675) (lf 918836587893719098) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119008) (lf 981883681524891700) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913148743045081579550) (lf 1103492969312894996) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695903) (lf 3260743) (lf 13557497930) (lf 1695903)) (node (lf 1044936279761125512) (lf 981901273039798283) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466157489772093574) (lf 8634040099078023069754) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 56631493189671) (lf 134704134553680) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (node (lf 11216124835161333661712) (lf 774702706307989528) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 990906280989769868) (lf 9150639012831959007304) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856929895) (lf 111059801817096) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094669) (lf 94565516541959) (lf 10403094669) (lf 10403094669)) (node (lf 136902151184567) (lf 7527172396562072010796) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569875) (lf 1035947767908565082) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 114359142055956) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10268778629) (lf 3227941) (lf 122056797306916) (lf 10268778629)) (node (lf 55528894341157) (lf 1116994971498381370) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 864791190724673590) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1103509462121775126) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14026940557) (lf 3539285) (lf 122058944790596) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 1117010364392734806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 8781695141208057757862) (lf 1103509465343000646) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118208171548823) (lf 774702701744422923) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 7527172385566955733016) (lf 3959840803) (lf 3959840803)) (node (lf 14966989007) (lf 9150593979034708475980) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 7453178237092054122508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6375612447) (lf 918833289358835764) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 8043744281021662281772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 1053968763756265572) (lf 1761367) (lf 1761367)) (node (lf 16577847519) (lf 936849887629803542) (lf 16577847519) (lf 16577847519)))))))
set_option maxRecDepth 524288 in
private def p37772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218e103886291db230c4765285907e21b64ad886ca50702340748313007e027a940c111032605c293fc02f095949f604b821924e149ee10780e2a4f300c4256527789a61862898c099226144e60279138a4eb06c40f7429f80ca0a7a427c84f018949ce085857d01c549c6085926f8afe038a46ec8dd014549b61b280e2a4d71114118526991b220ca933c3e10795499624b8512a4c70ccc8ed526191b623a64ae88e88a77026c29d51f9818a47e40b9453d813614f292fc06d067a038a92ec3b310c5496e01a80a2a4b320dc449482581de15bc41252558ace01842369254a4af018492ac4ed0985494e07785750db62092477c8ef0b41494646e809e90a7214c0624849818a21244ad883300f1209627780611049477e42480c492bf477c14f494392be250c3cb51e780c2479a20fc3fb083d493e41b889ca49b065c902c0ed00fb018403e51e7807201d2445c19701da0cb4431c06110c62454445829d001a00148f3486380c220ec4319204917b24e445e524ba3f621ba8f4c013018a47a44104897922a225a8f5c09923d523564a588d4a493099c19248e39186238a46ec8dd0189491e42580c4a48b48e42265243a43e08c2920c06101ca027c03b923f906e210a91ec11702e148ee2e386510c490bae04882ea9167257c459523992a2232291bc4d30c3948d62e291ce905b20b447e51a78b7e1a0a485c95f121522c68d388b092a3254c4a8485190a2031247bc95f11ed48ce1ba839ca463111c8d7d1af116148be15983caa387470c1cd522d86ea0e6a915c37507fe22c44b09229929a1f62913c58101c54896035821b0782061a90cc3752431488e17680c523d22242447c95b111d48864a58886a43f21d441bc94b106d48460329210a43b018c06291f902ed486e44c835ca4330e6c8ce83fea42f258445852158e963802909d1c30fb1226e448889b06b106b602581aca42300dc03a51c5a38a1f62420c95d108147668ec8358a40f0244032825f240e0bb4442920f92ba2242906c24b08c547d6032920691bb21244ad883e910703a418983589053012402581f2903f220c445881f105220cc47091f4909b21340624825818a2124426881f104a20cc46e91f5a3ea01e2905c94b11b94826445891511c1481e12f829e898f11b430384c6a40b01d4001817086b70d6c0625203813e0d5c900c8411137257444d51ff813647f62bd80e2a3ef47dc06251fb9296217a8fcc85f129621328fbc84f22b605c21adc85106b6227e414889ea3eb001c261485b92b6216a8f9c063007203b40cb91f180ea475e06291d7106521c649c8870a3c7478c44151ef840205c28f6c95b110547ae133830691b3256c46c51e992ba212a444c11d030d218643089391111479e0b8807523cb216c8f1c95b1065215e4ae8856a3bb02648ee5151813645428f0c8291115477e44580c5105221428eec3450605075e04b81d6a3b7097c14e41d7824a075a8ecc0c51132475e4ad8848a3ab1d2461351d3812e075a8e8c59b0e3645c2457c7b1093a19242fa482f905e22ba8ced19d116109c63d887e684df09bc13887aca2ff19348bf51cf8bd2473647e87db105b20b44ab51cb83020f3a8e4c0ab0ac5471e47e8375105a229c1ce518ba31622c28e2c39d2387253c451c95f114546ee4a787da92031ecc8dd482b92a220ac464844690632404418894d0fb547061a78446a37f170c2f451bd8f7a12ec30451bb87060ea28dcc131073946de416891f0d0546d63ca839ca367455401951b18f6204c42fb51af906223128d6c8f90bd1232e48f882d119611228d5c5c50c4946a61168448a34f20c44628448a34b2314455c9611155468e34088f712be246a8d0c5c70c49467e3d885cf0c96054c2fb48a5914a112441588c8a33b2584450519b86e60e728ccc0870a2d465e3d8838502b20ea28cac63f0fe1464e0b583b6928b25143cb48f992a623e28c8c7c31011463e09587ac90d320b4434518d91ea24264b08908a31725844a6518984961a828c3c8f5230b2584480518392a622928c0c275068e0c028bfc247015607c28bec7c122f705ac30551798f3644ca8bbc34505fd0d561aa822b089945d61a18300a2e718fc296855aa2e31f5c8b7c6810b7f25444a9891c8b6b16d406785bea2db170c2f3426984d2099c207516b8856102a30dc47d0c3545a604d858308fa14f28b3c7b307ce0e9a8b2d1651b17459c38487151b15459e6c7870b1b1145966c38d850e1e36028b1cf6109d63d62000c00500020cb414f916186b2220c4ad88988fd31f0c3f4515f902a1fc20d6c069020206b4044515d91be456e49c88608ddf136c374c6e90dde1eb28acc385074d455e06a80db00654556134826b0f59454e037858309b145462c2853ca29f19142af514d8f421e9c30b514b842619ea8a4c6450ac5451e3d787c30fcd45162bf85bca287041c1b751418f861f24394461b8136160c29b46158c361e8c30a513f8d2a1a4c3f8513d8d1a1a2c3f85137813611dc89b513b8afa01bc27d847509b544e603481050a12022289bc54f0af614da89ac79d226719343f85131868e0c0a897c26d05fd249e4af8926a25b16ac2d980e2a2571ee43ed51298f761f6a893c5d30baa00ca892c7db0f1e0e6a891c379082a0ff2890c26d06860ac288fc6510b8e188a6bfc5970b3635fa27cc4bb09f1) (ReplayFast.packedGroup 6 0x6fa9b3c5cf0bed4d963e9818107994d8e17b840ea6c3092c22f535f8c7e14b4319535d8c824d5a9adc91b0d014d663e981810c2d4d5e0e88634a6ab023c04988e10b8a46b68d6890ca6a7246c48e88f712a217a43c687da968b08b43444b29968a2ca29a7d34f07394d460ae85faa69f1e3c3ed534d8f061a229a5c5e90bce04c424481f50ac64d26111858f0d114d1e2e88632a68b1ee43ed9343a47211229a0c2490472038a99fc15f07594cf60a985f6a6770d343bd53398a5a1e6c39f533785ee1d025a2c75116894cd617b8408a6670dd4200533184ce0c02997c36708b94cb6401840aa65748ec486920b92a21f6a470c5c50c51002603288e1241647844268009053d4ca6049857311cd4c9e04a80fb01c54c96326917f01c602540f853238c7e18e2990c53b0a7a11dc8a4531f9082236a98ec46d09de49be261915da4d201e2263c213021249ba0bbc0630c0e131c8ae8176a63700ec07784f500f14c6635a873e808303a42a3804101454c5e32381f4a17313a485c53159f7e1b847db466d8cda4c4e2eb86328ecf1df436b87668d3f1a7c3f68698a62306940c3530f87c2063a986c207076605c2985c5d70c761984319530981d601042a680a2a60f0c2c12d889aa60b20cc03c5303807201e28edc6bd23b54c0635f87aca5ff192c3f852fd8c9a02da97dc33f06dd4be633286968903120423f87aca5ef13bc36d807b23c60a7a32cc3b30cb2218414e52f592ba0a7a979c45b0fe14bc60b1864b03e14bbe2e785f4a5db24c44868622a5d719340f752e98b8a188a973c6510465479e12c91e723c60a72972c383074d4b8e2c484e0a5c313f426d52df8d1e095296ec7cb1026199440552db843a061a96cc34106dd49ee035927aa5af039401a8074a5ab205440452d3843e1102968c6490fe14b3e21480e2a59b0cfc10f9270a3e7096c17691f305054b2e35a8744a593173c45752c788ce1302962c11d031d4a2610d806b25114b0e8f784aaa583487c11952bf8b12136295ec37507f94aee916919d07f94ae632485f6a56f15f426c52b581f60f42959c8b7121e188a958c223036d4abe01884a8a55b1ebc3f848ef91ce23ba955c02d05254aa60a4828700654a9e3cd8744a49705cc92581c4a5334a6422052a58e8a1af414952a388ea1382931d1e324c54a862c5847509b54a7e3d987af07ed4a763e187e2a53711043e59299869a201a94bc46709854a562be84e0a5271f2c403529184364a3e08e8186a51b1d445ae52818ff61d0a44dc32b11360bb2939c47509fa12aa92dc9071249496641b8074a4af07e401b923ca4a703fc2ab80b6a48311d4255522ba4b201e28f7c47b08f21eb28f2c07523ca47ba904c811228d481e40987cb0cca201a901c8ab114147ce43f8892a3bf0cb44adc0e9007e0c4c4ad49618b8a12342f343d1a27e16f21e4c3c90f4a0f424afc3090a7e02da4aed2090985031610480c492b7023490148dd811a23724a9c06512bd252e3dd922a8ddf01bc3774825812620924a4c32d24a5207e033881e928f07ec8f944c78ae2131a4a2c08d24811fa63d787e8928307ec940493f80de49ca445c1fb111524f62b492569277023492d49358666481a03cc06100f101d6030807480f7018403d407780c201da0e1c08f03850a76032829c8147023405140a5811a0292176c09105d9071604781c48987019c261409f811a027a290c0930a41130603384c0898b019c26242a180ca0a820bbc06302ed05ce031817282eb018c0ba417180c605c228fc0930a3d028604680a090bf1ebc42f493192a62512482c9531209208e4a588229243252c498487f929621fa42cc94b10b1239e4ad91de903b256c40e48cf92b6239a466c8cf119922e646788b89153233c454486b919e21aa48fc921123d243e490890e920f248448348fd924223f2496c93f1259239649f88e4925324fc494482792c2209a495c9611255230e461893c922f230c49a49159186245a479c8c311e51ace48a86b29273245449d4933922a24ca440c9151101244e49c891290ef24e443b482192ba2082469c95d11a521f64ae887c8f2f25243cb4925928e1e5a413c9410f2d1ace49286b28027209c00948239046004a410c8210025207640e8012a47b03b4030923ca4c7019493151ef822e018c8f7521183f24842138c7c504e1460604c9180a2eb02648ba5177813245da29bc09b0a6d02de04a80b687571ecc1d543ad8f660eb229cc09b0a710ac603682b0860f026418342ff81320bfa180c09906010c0e04c8302a25f0264897430581320c123f1c7af0fc517de3d885f689b701bc26d418780d6061a0c6c06b0319063e035818e811301a4044418b80d6062a0c4c06b031117f63d885fc8bf31ec42fc45f58f6217d22fdc7b10bf50ea63d983a8875f1ecc1d743a78f660e9a3f2c7af0fc91f9e3d787e689bb01bc26e44df80de137a26cc06f09b145663d99158a2a711f48a9512180da4482945c8130fe14a261a69226a50f01ac10781a9030d48f692180749113083c03581a11111484604781130385476e35d8032917f155c2dc48bb81de4842448c4590fe1217e3e287e290970cbc079844506ad19661018065076648f2062c8931122252c4ae885f109603140b944e180de1382062c6590189221e48a88be883f0cd40328203083e476c443894b1175)) (q (ReplayFast.packedGroup 6 0x25401580171e65271649288fd0bcd26fe3ac8b1a936319342af49ab929e44a24c0c75b15951cbe9ff8203136226044e283790f761cba4c4c63b28351cbe04d80990fb6253c4c489bf1356250c351874513ba1cbc39890aa9357026c04b85c10b8a4c8c4e749819362260404a809703e604c40af91291356269e4a788a324652606324841d931226fa101c3f3134e080c20e920313620fc41f38f6f0c9626ac4c08379138a04eca004f6f87ce26ac1f8898106f21eec7b789c51ef304ec5324f6f87ce0fc43d8889125e13cfe04d80970b82171431c89ce9e6715842af8f178b5a12aa532c39d145322a4502c9590fb527ce9a9868293131d5c4ed441d87e610744d3420387e6269c101841d883a28a249cc095012e5062412c7cf24ed10761f883e708391dae3219366883b27cc1b98989012a025c894894f11460e74098813b03e6192c532420387e6269c00f80950132025c1f883e725e211542288f79140a406c1f883e725e211542288f7901a6026c04a808b013200a4799841d04061dac1898f6f07663e4a3b5cff50766420a101c2c105620afc101441d812a026485083131f35080e36a8203083a24e47cf8f6f1f2e3e8478b8063104a03bc7ce86f71f461dfc3b549398daa0c4c01f8ff51e7e429c852806301ca4c7485186f721524ca43b588330e3601e23b5c5730ed624e44284f3387e20f9c978845508a23de422180d30136025404c80291f4e419482e8feb1f0e41a48308203083a0b0415882bf00c603a483586d51e66209483386f720da1dfc994921a9f4f0c2400b802905253de61848095002e00a47bc83fb1f4e0a4c838501b9eee3f94812902907660c4c81182b520353de6184801700523de4149901c9f4f0c3c1858fa6a83b253c451922c9ef3025404b830f06163de2838cf8b061a41c2a0dc09b012e198c31b54198c8e092c0f84acb8eb22b2a82ed0651fd60ecc82e51938a3a188a58ac5c50bd12bbe04d80970c7a503252ac7c12325269e4d38a7e9447229c47e91be934f29541bc8095004e005c04b83f107ce269c51192f108b22bbc0f981630f621fc2577c64b0c822bbc58a94178b8a04eca0ac5e928270e74a08c8a911fd4bc604a8027002e025c97881eca03b025404c80971ee6406c186901ca81f025404c8324a81b174431c540b812a02641935409902a202aa02c75516b14ffe3aa875916754c762b7931ca407026404a8aa09f571d4c3a88aca95430d9c1924a4994921d443a58b4e94932ccc3a48b3a8d670a2c19340138d66004a51ac413105f1eec1db87db105e256250cc7b30fe1283e332869a940b1d6452449ff8b7a157a47ac09b012e175c31c4549806a01dc91f893a803f4ffc01380d1030e2a847d58549004e03440c3818f233e4ffc0b280d501a6007c04a809708261104121932503da07c409881510c8223d451a8757149123d604d809906f21eec9018a0513fe283c2e285e911ea209c3a686a30e8a2862901c7bb06f20e7490183b6a18f025404b8647048a07c27d5c099012e40c485683fb21912a8604a8097035206940f64549804e03440c3818f27fe034c04d8095012e50141218889250e11040f987ed0c9a1f9c56c8a55154210547d58549218d501601380d1030e063c8cf8095012e07b40f8813102a206943f6864d0c821f9c56c8b1515de288c2e29233114e23f42f6849316814ffe01380d1030e063c04a809727fe0694444940514fe1f9c3f681f0a80f20b42f45405804e03440c393ff02a227cc514940386e604c4a00c39d1152256489453ff804e025404b81ed250e025404b81f30c9a4ffc52f47e78f8a1f9a9ffc09b012a3ec42a490dea7fb1c1c28a49b5936a1d5453d53fb80aa02da970c1810b9e17d430b86190b124b8218cc8a306320e829fcc27304ea1eb29fbc10b0b754fd6032825910394b8623a92e0a7e714e429e863f270d15c6049857111cd4fc612c8280a7df05541d753ed80a24fae07e831d016d4fa608393e78422038a9f2c10727c7084c07153e1a1a613cc87153df8b16137a9eec57d0b710c6e19d831b27b7099c17f53d984220cfc2298440a24b231c46488a312a24492026c04d01114f5e38c87151ab14f5638787130e1635529e9c8130d2d4f2603593c8a6af175c9ab53cba7960fdc10893d18f6609549e7c64725154f369a19128a797084412a93bd8c8e1ebc9de53c980de18529e3c58b100d4f162b484ed22ba13129e1c30b05d54c1e3c08733260d4f0601a854301414efe02b8162a77b205c3f853bb8e6614829dcc201022e070a9dbc33f08814ed691f809ea76702641a280e2a76304ac8e953af904220d28fcc06323f14eb602d8032a757204c40353a98d6e1f443d653a78656096c18582eca74b15dc36b84c2a7471e041ae53a1842a04940c7539f8b12137a9bfc58326fd4e7610b8405068a11029cdc40522ed460e8c188c8a733117c0f387f0a72f10941c58408a72b193405a81f4a727088c341539186ce118a9c7c15107514e3614583a6a71705641f483a8a713190c2fa53878bae18d29c2c5d1115d4e0e2e885f4a70303fc2dd537f88fa136a257c0b506511296252801d095d4df607f80b6a6f70dcc454839aa6f318f42e885f6a6ef0e14207537591ee179a9b9c5d10bf54dc61f483aea6df18fc05a81d103e54db63e9861ca6d7173c2fc5369810e) (q (ReplayFast.packedGroup 6 0x13b42c8859d09c6035c064806d00d23e5c1138f3b0e520b4c16686d51e823cdc196825912a6081c0fd8f4d1e623c7e2288254844f01b403580691e420674113872905a60b3436a8f231e3e0964a1a547789d613b40348f66a8eb469c3ee547388da147aa38c7cb28c151be4f38a2104fe2cf2a36c8a30735269e4d387dca8d7035c064819104aa3c6aa33d0cf1e892a3e547859b153551961f187e8a4df0044002926ea8c712544698834a8a71d4458b524f8ea22aba78dc06b00d23c6a0b4caaf0ea22ae20b3c16902ce47a2867c4ed09e6433a3f2c7c707be1f92540c13b0bdd1f8ea2d924f15023da490483f307c61f8a7b4c06f00d23d94276910a8fc7035c06482550b1e519c037806b00d2009400a87c310221f8c3918f9728c651a47938f591e621394a298f5302d60ecc2558f4d28ca20147b48af8a8d301bc03584ed2016065c82a4f979336166c4d14a81a49e163ca33945b01ae03240358069004200544c68f9707e60fb41f18255150228bc7f48f3102d606543e18aa71f9e51840b1546780de01a43938516a8cb1f14a30524fa4120fd4a324f6980de01a47b486e11eb1446e9278358a1e701bc0359011220e0ecc37090f3100a446aa32c7c310221f8ca2e920901b6035c064806f00da01ac03482550e4e0b4c16687230b7a3d848089099220e41f482b90bd032e2a041968963134212e44a3546380da01ac0348f3b1fe2065c81f546180de01aca2fc5cf0c3151761f99208a8b70fd4904545980d23d927e6c72728793f1e06d80c90b7a445a7cbcf250322035c064806b2002065c8248f9704a93c960348f489e373f1c7e68f1b00d601a40c98f249f9b01ac7e380691e5d3f1e7e6819703323f1a7e6cfcd032a3f9aa2bc0db019246542db54558c8207440f75453948208b45154aab91460e72540caab131a08b454054518fe2192ca27c64d094d51362158460a897260c9168986a893247c34354478c821fc2a22c06d00d610dc1c583d2a8870ecc4c24ffd80de01ac0348ffd1e8a065c82154419342263425d8994a87f01b40358383079d46f63de925b237950f606d80c90b7950ee036806b085a0f228c3c5c32872461c8be5439827646faa1bc7d3090150d61968952903f207c14f51a5a34a1122a19c7a70f5609daa18c12b024207baa17c38b081550b612c942b866e0a7aa14c163284f192c2fa54258986030c14f5423809203e404448d591aa23aaa10d15709b5507e2c584daa8371ad43a354198ede1ad437d54158aa611dc29b54098f9a2022a02c62f23a54ca689980b6a643082c19c8422a4ff018c1048850a4971764799c4850f5906860d0818895fb080408b8193249529461168a0fa6861f7247ac7b70f76204c57e92dd240e19941a688f5141e294467b8a7b14ee31ec3bb876d087e038c67d874d19aa16c49a0869c94a32bf496e9207069a1eec21b8a510876293c3db8cb70eee038c47a8665141e204c9a0869d1e6616c464a4f33a40e1d347994a0f8c8a283c21b8f330e9a3252507ccf719aa1db43a68cfa91eb0fe457e92dd240e0d3433288130f6e1eec47a8a0f1e6610fc9908b471686382c3b9927ea6432bf496e87bb0f6e481c5078f33087e23d41fc92dd240e0d343bb876d16962d3c332881324ff191c9a093210d39283e1fc8afd25ba481c1a6866510261edc3dd8a0f196e294452787770e9a3254322927f04221a6a93fc6450882038c12985b10d39283e50786451e2f1d343a58d84941f2bf490386651026283c2c08696941f1ed457e86f325ba10fc39588f5240e0d343328813141e49fc00b802b012a1d3456a86971e2e158293fc81315fa4b743329207069a10fc93f869715fa4b74903834d2652038c33288132803042434d53298e9a2b42990c0e3268203fc959c1f1262e4a5608f91d2a4ff1a5c2d893c901c5283e04d853d0a76009407185b10d3a4c9c99048f595fa481c31d88f52616161c5074f33996e1db465d4ce18b0e1cdc2428538941f4b74903834d0cca204c50793c926811bce332920725ba204c3b58a0f1e661a5c44483c50b9e1ec430985f522761bcc3d64afd90261edc3dc87bb0f6a328457d8afd1b9e33846de86631016201c21e843f0eee1db40718dd30c761ee43a68d6f0b621a5a670c7b70f72373c3dd8ca12652104c21e843f086e338494a864f0cd2201493f86b50f1e1e34959527f95fa2bec93f529595fa2bec40987b5100e1ddc94a53ffa682420a959d3190e82146c17292b307f94ca63dc87b50f6e373c57e8afb1026202c404866b0cd21de494ac76d24ff038c6e9874d1ade16c46e9861f0e9e300c0569321229d49de0e083fea4371f2440351478f6e1f5a855c5cf0fa61eb2854c81b0fe1146628a92950a3142962e984a8a1471f4c30b50a18f1a1e3ca0a50838c8e1a72838c3d9120141b63e6842d2811419e2eb863326fe1872832c1d926f1418610893b2a0bb14b42b050298fa6184a80ec7ed0a4e157a80dc389029a0eb27fac0b506493fae00c927e9f27026c04c92ca8fcb20643f243238e5e025404c836705160c8a4dac28b075d1cbe4da872f1f263e9ea0289e89f470c4c7cc4f9d826217a27cdc09b012e190431b4f979032451a7c9c8190406451a4ffc0d5018e026c04a89fe9edf206439387e49e67173c33287cb0c2d09461288462959716b435049cf8136) (ReplayFast.packedGroup 6 0x3f1a039c2630c9e4f24036806b00d23f7446e8f250d1a01cc547857515c23d047b08f271e7603dc196860712e20b3493f8f3723c2096414e83b31e9a4f4c06b80c9221e06bc78f40739e4a01cc0378fd91fb6193c03591072176402c078856b065a0824166907b0072046484a90550cfe25d44a3411980de017c34c81e51f720234189925080e73c9432793c900da01ac2ba868b09de13b484c9011217a0b34104860701de526c83e8971032201cc12c895b286a1a5c25a87e1023123767ee826309c6036c064806b00be51e4a45947b294213a427794692946271c7fb9009202a03bc166913f1fde16e47f480390a7e155c0ff88dd1ee1271e27182631fba51e4a45947b294213a427794a328d2193c9e489c72182526c89f819720b5271e13194a109c63f74a3c948b09d213bca5186070412138c27494690c9e4f2406d80c900be16e457d853f138e42e4077949b00e6065c166905320f24ad446e8fb4a947193c9e480db019201b40358ff12126427430385b9138e2beaa50d47b00de3bf4945549b8aea017c104860712e2000e077832d11ce47e4419800300e9522e27180db019216f4a3c806f2916098aa3cd47b221701a4716928a938f0b342ab83290eaa271a7eec06922163c74885947909de3f8c1698fd68d1b01bca4d868d1fb9442e131806922163d2479284e301b6032403785bd29174364792864f2792138c035806909d251a48008607227e06f4a4589949e4b01bc79290d923bf13b4871510ba3be442a570c68b15c1477e13191df09c6036c06488130b7951fe87b84f52219477e32784e301b6032403787f116423f040d791df0d3616f4a3f549589d213bc880547fa88613b427490faa8873bec2798ef2a21f193c9e4806b00d23cc47b08f270cfe181c579510b869e0b4c570868b28852b86037806922c63d9a345c4ed09de4462131c4e304c62b84887910b09da13a4345947ea91f00e4a46c0ed032e07ec9605441a1a60b4c880468ba88243fc34590faa8ff443c885947f15c14b069608074a8ff138c274928b28d33f0477b510b84c62b848878813221601bc27191071dfa13cc87b94410fe1442e570910b102601bc345947ea3eb0ccc8fa52e18fa64b82a29ca8306a62baaa22c76d2631442e037910aa88701bc7ec82d3217542fe873911d05a642fa887cae104c601bc034910f1eb201a42718e2d1ec213947a9928b2883009400a85f324bb1914253524786264762887cae1221e516246ec32d04b20c4c46e80a30972210c910829ea3bf01a4716510f80d238b489e4fdfa426466a7e8cafb150e0d4c4e34fc1804a00543d884aa9643008400a87b30f62058a58fc1d1285d2c763e69444945328a49194b17a8a62c82570cb171f8201bc0368ae11fa22c74a4787c90e0a1db458f4fd189763f7a570cb1709c6036c0648069221e2b847a984e5248d2b867e087e3164a2b84034910f09c601bc244943d22c63f42887cfc10fc62c9458b84e909de2b847e8cfd10fb92c5e7e087e3164a25d4131806f00d601a4a4a8fdb162e1c648868f5921b2442c80582cd01e241ec16990bb065a425482a946903f6251c92e856d21e22014887509581ae032403781af04aa079422191df1f713f864a788a323353f7ea388af29fb701bc03690949fb3441c27b910c9fa3253c47b85ee84c701bc7ee949b09c6098ca1e868d89da3f7a131c4e3293613a427682631fc23f7c037806d00d601a4345868f1fb63f447e48fcf036e065ca208f230bee1e8c3d387ab0e0a20147ec83d32885098e7f0876b1fbe523401280150d1a3f6c89984a684c3098c1308826a93f1f5ca4ec8271299526e0348f1ca93301a403592b0a92720b43eb548f8d6a2c7e58b874b163d3f0633e82271f82523a7a8c4e71ea1523e27180db019201a4923c5bd1ec11b8e3d387a10c31059e3d9913282330cb402f924710a250d441091e10dc61b7c08c811b053a209c0b3894d0fae2692a44c33524b93f1e16990bc9f83524ca479489044e138c06d80c900da3f1c2de9099059a41f401c825905a642f4077832d12b601d48f3883321e647b414f495b80da4264196806b2022035c0648191032e415c12a81e50886256c7e0549589c65252a4bc7cf28c1525606d80c900de5252a49c22709c6036c064806f292652562de9106a92713bc11384e301b603242de91188e07228c1d046ff8e061e8437f54918c924d9aa47c22709c650f47ef548d804a00543d884ab1cb5522611384e301b60324a44548ba002065c82454898b7a438aa43d16f0fb952164c19233130d434627490d0a8f7138ca1e4f23804a0054255422780de089c86c8f211e46089ca3d84f309c6036c06b806f004a00547b490f7290719ec9bc84aaa9031f74416916ca8f7089c06b80c900de51ec0d7825503ce1164a3fcefd0fe151ee790947b09c6089c03784f321ee009400a8153095551f63ca878f0c1151ee790859b28d2268aa3cc06f1fb951de0cb8fc89f2f14b439f4f239e4213cc11384e300de009400a90f728e212aa790c227151f01a40378f588b3b02d42b1422789da01a47a4859b28ee1f8c5aa84eb0fba256446684ed0b221674113897900da01ac034805f1e4e3cec59b83f107d60b4c16683e1151e286c7a08f37149e09fc19683b323b207ec2244227a8ee1f8c2cd8b5509d61f744ab886912f2)))) (q (q (ReplayFast.packedGroup 6 0x1ac42784e9201213b480884b302624c5c427806b09da404473e913e909f01ac0348f26907f19340fa4693908621fc141465d8c9217ea2dbc5c50bcd12e62e29374894f20ac3ee422783f603cc8fc41718bc21eb208cc073022204641e8806d02e213b40ca822715c2426416990bd01de22ec196883310b647b4166907d23ce096414f8f3721e6445a113c22700e605c40ca83d1022204c403580690b6e06dc32e84a7097219944ca44b980e605c40ca83d100d204c403585b7036e258c27784e900da017c25b84b92126510482990b901da07ec7a844b987a212dc25d822700e605c40ca8069026201ac2db81b712c6138c277811900da017c25984b91f0a416c81f80e505a6410445d832d106647b4473816f054112e633e80372919129e27183d109d201cc09890ff094e12cc25c465d8c9e181c9e489948b6f16dc113868f279201cc0b8819507a213bc274806d212643fca20949b217116de0398131044e1a3c33e84e307a205c40ca8111094e12cc25c82090aea181c79b8865122a197225cc3d109de01cc01b811900da447484d8fc3222642fc046846d117620cc9fa82cd20fd089e0398171032a0f4408c84b90b6e193c30393c9044e26522dbc3d1097216dc0b88073032a13b40888119026201b403580690fc626940db82230d0e248c466947b15c242641f88a9f05a642f445d883310b64c3422445b7964a16dc3f144b989c6036c06485bd097116de327860727922bca25cc17107a213b427484e321f612e4a388f2289730f440b884ed09d243ec039813109c6036c06b8025002a12e43039483222d12e60398171032a0f4427784ed026201ac0348af3132a1f740db89570446247c344422787ea2bfa0b8c07302220f4409884e300d601a4349883f1e6206dc0fd81710ad212e425b856f1ec226844ca81731ebe525c42e84a7132621047a9848d008a263c4e385511e3105c6349806900e604c4035883f036e258c798806d1e7604641e884e301b6032402f8227109e3d9c2738f53094e12cc7af8f1908da05c429f93170b6d089e0348073026201ac0db8f3107a2138c7b084e5044e3d4c4cd895b10261a82427c1fb00da01a479d80db0192017c1698f41065a03cc42788770b7a19f4119483f80d222fc7b083d112ce138c272883f1ea5259e08c83d1117e2b84792807302221a4c0348f610ad2259c06d80d901ae017c547900d1e9a3f0452083b108820fe4790884f23f221c42ff860728b24ee48a581d11e553c8603480730232044434983d1117e2b847b08569201a3d34716820904023da479587fd03ba1fc2520c11907a222fc57080691ec201cc08886930ad2259c7e080d701922a3c12a8f2500be47dc1048f2107c22902792c06d00d23cec1968f249f8301a47e0500d80d22a3c0368f3b00be0cd41d9820723ee3f0607b8f2585a63d02547c08d011e3c640ed8f2a92cf01b40348f3b00be11542288f411e9a0cb407b83b3040e47dc4b183dd12cd22fe34983d109c6036c06485bd00d21a3c9e48f650c0e09144ca469380d238b408c83d100e604c427180d7019206440c98f31117e3d4c2728f61151e095434a86930d1e17f49e48f650c0e2b6c246913315812a3e22c824b01b6032489985b6917f01a403981931e620644716811909c6035c0648025002a22fc12a845928a125063d187ab07a522fe271883f92b6442a08cc07300d2046414b81951e910a5e035900082e300f4046811103f6271c0738843107e47ec41188e7052e05c208cc06902323d22259c0db019222fa08cc11901ca0f4427484e301b6032479285b91f62155c869411980e600dc03a8f25023212cc035900100d20f44039813109c601ac0dd943d0d1e4f248738607132912ce419885b106a01cc01b83d10262138c036806b00d2017c0da896309664124800908d094e25040fd811121be15bc2368a8e896701a4039813100d606d44b1883310b620d41e884ed006e01b402f90471ffe422c4a081fb022205cc25984b7151f2a3c4104f378412181c0b94a8f852e239a08cc11907a301bc86c8f37151e01bc7e090bb09c60f440398a8f006e009400a9095032a04447ed88bb106a215c80684aa894f009400a854f226e4de4253509580de01ac80543d19e6e2a3c03783d1212941ee1a9844c87a301bc2718efd07a13f0683d82d31f8143d687a84f309ea442287ad0f509ee43e284ad0f709e6441a83dc2d300de138c7ec83d181b603241e84fc189c601bc7e08eff20f313d47794f379e6e01bc82a5057840e522279bc06f00d63cdc82b81fb2015415e0379107151e01cc0cc80ed006e089c960500d8bc60502113c67d044d3f760cc80371f8f07ec91e4fb58c7e157a7a8c8bb065a475a418c7b91062182279bcf3703f601ac03781ff201a39e489e947a9e6f138c06d80c90b7a2a3c039819901da00dc79b925910e93cde33e8a8f00e606640768232844f19fc11349c781ce02824bad3c915fd21be325936690b3050442c886e92b7009400a864324b92376037806d0f9e1c0234cc4eb1ea11a3618980a288af115c3f844b584b20a72131c82d0fb9046627490d280e701cc323807309c6046406d80c90c9a16da08cc07304c6138c0378025002a3c943468119151e441c27990f70be6513a08cc64703ce2b8432793c900da01ac88784ed2132404482b81972936) (ReplayFast.packedGroup 6 0x55c63d48408a34f469c3ed556f80b212a2ab6c7cf0f5955ae1f09532aad318f42e8956780b6015c2fd47c78f5e0e2c3e387ac97e7171c5f9482b90561f62208c38b082155961a795469b7f170c6df51c98c9a4722a87d50f0fad558e09d85e8aac312442f3555f80b612aaaaec373128646eaa99c2ad2a65556e09d93a2aab31d5c70355578f321e6c37d50ff885643faaaad4130bdd554e3e383df0795554625d87132aa21f6a495c92b129955464aa892d0dc9552e3a5954aa3830dcc3df8826985f1edc6174fd9882647025fccbf91fb21d3c5fccbf70e962fe2aa7c7d1079d23fe47f91beaa9b09fc8e1d1c32251552e3a78bd8aa730744a9c5549a82650e2aa3c223089955161569266aa871d3c5dc55418f86201aa92c7b72a4954fe13f953d86e60e6a8b1c64122c53cce2418f32aa7721fc14055398c6a54de3ce87f0aa6b0e2c212840aaa671f4485f553182624e8a3a6c74d0e96358aa97c34f064154b61568700a74742849d1552b8e9a1d2c68455298f4a45aaa93c57b0a71549638587d8aa4710dc3e6880aa36b46d42f65521892645b2a8fc7cf0df55476287804f0a2d43fe87f880aaa370834108840ca3870dcc8e155198e922ce2a8bcb4d0e962ce2a8ac6490a9e15ec2fa85d30ba214f2a89c7cb0f595446451950aaa1f253c485911eaa1b15ec2de550ba4660e741b98c78aa131f3c3825507a97e1f6aa82c7150e323112a81c53d0af6158aa80c6830b7f16fc3eb4d5f8e2a1c5c6af4d318ea234c2a7fc64909464d42a7ec3db079153ee3a48d54a9f3166c3445469a8d22d2aa7bc415279953d640893dc957b01cc55e54f384864e52a65c0dd01be532a9adc90b26b553c60e09332a9df00bc00e8162a9db1714a75c0b529d34d2c3ee54e7805a474aa72c74b1bc5538e1b9839ea9c31e5431454df8b5e038aa6ec5d90065491692287daa9b704ec91a54d9846a038aa69c43729a54d2e326894f12ae23dc48f934aa9af204c90d54d5902a201aa4fc6a90f6e527aa69c7cd101d53462c383472995533e3e48704a99b0dc41e554cb860e00c429e54c98bb600caa63c7070fb94e8e3ed894f114623dc9d154c5821216f2a61d1c30fb92296452919aa85710aca1554c192a21f72a5fc703129d3cee2ed87ac8d171a2c79d54bd8b8a23848c685e6a977176c0c1936ca973466ca5bd183089952d607b88eea473113491c87d8a7c34f847a454b38e96343a48cc909123152c63cc87f0a39f170c8e754af8e9233ca83fd07f037952b61b58328a8572054a1554ab81ba0952a54c6890b7e1f728ced333233a48b2a53c4bb0dc95296248916ca9470d9c19454a199f61d44678549b8ea233eaa4bc5ad0d2d51a63a59468a7e34fc469851cf8f72473aa4ac74b0e92372aa46c05b0ac5522e24f8562a91337243a88dd29fc33f8489448ff91fe22a48cd5483841a038aa3fcdf10ea237eaa3dc8b3224551e603989f8a8d31d24704545194221d4450d544f80e62a92a20c7511b651bfe39286fea86b021c0db53e9a7d234c2136c26d06860c1aa15c80d10161f2482054058e924fc63a88d24a7d31d2c69353dd8f86202a9ebc7511b994f4e3a587491a4d4f2e1b48328a78b1d243a58df2a76b1d243a58daaa74746d42f4537581ee47625a5ce0f0ea2381a597cb2f0e921d2c59b4b2f965e1d445a54c7398e631a43a48c6a98e71d443a58c72a567191c95952a9851e4aa29abc0f727454c4607893c482ef08240bb47678aee1d9a32cc3350cb13f063dc8fc09e9b163c7a6468d807e1a3234cc4ef0d314bf6a4a947ea0bb18fc82e50ab8f6242aa96ac03927e14b0638593d6a56b042c9ee529d867e4fa292bc19924ad251601a8944a2eb19048ba50ef8c7a43ba4e3c03d138d1676326859c939f19144e741a1841e0682379c7cb0de549fe32093569277039449d525d8dc22ca285dc815217549661c2840890c30864430525190224a728fbc8170fcd41c60a89070a3031ce48c0519190224642897c343225d47860298292a3af44dc538481f8dc2207a8bac1d10c6d458e0e886350f56103a89bc08f01224cca88ec58d221f0d1c071510b8b321a0287fc7a5081143e611190f386ce1182416c82d2255420e1259082a1df074479050bf87160f2a85ec7230fd142ee2169408a1731f2c96a50998f521c0284ac7ab079d424e22893caa1170e14205507f831a4b140df507d8616212a820c587068e1cec3bd481fa4de207a81fc66f270d4036409880aa0130d841494cef8e2a1c3c6774733a1c243bc39990ae9bff1c543878dfe9b073c5c80487530ea2360a804cf171c0a1d5c6c64f178e923c5a7ecc7551b653f062e1860c9ed3190c2fb4f5f974e2e442498b949ea31c5c388871b1c053d3627690f48d171a2c8b14f3b9ece1a2e3458fd89ab71c2438b87151ab53cae6ab93d51aa12a3e01a8a8e90c304b4a02417590c205d2792c259066a0a72790c5d10c693c6635c8032964b11d495b4af38dd6507a570c26d22e92a3e07293b500e9290635d852b0e7d266e00e847724960e0ca144967823a0ef4988495b84ca0ac245fc2f7064122ee121881508bd21960478117040247a242ec0db019201bc0348025002a12b42dd8510909f1a94259c70b293d0f46370942a8233032400a92fc80e701ac27183d10232213c2769011287a04641e8807309c6)) (q (ReplayFast.packedGroup 6 0x4de2b6bc30b088d3cee3e78f3aa13f025c04c840e9f47427c7d19062a9cf539c17f55a1818e0344ad048c38136230ab6ac21f08155b4e0a88254acf7073cb3d56d186760d043a056cf86760bfab66c215031157ee1c283a8a8ef085409281869f9f085c8e94f1d870a57ea461c477006523067988fcf28ee3c723b4c76911862302b65c11102e53cc67988f2703323fa2798c193032a3cc2b64c4830a6d5b1e1e783cb2d8b086c0c456c383b6077c0df56c18b12136a0e3c1c703de083c097515789ce3d626cfc6410bbe073c6cf8dbfabd218e26cfc6412d0218d429c81cf22ad365e6cb8dbf1b3d5afe0e58634ad7b1f44b5487acad770cf437e542188ea5082b5cc3cf2d6f04a43d656b58fa63ceab59c14900655ac61c3838900655aa61c696a8a4a7015492956af843a06f2b56c0df09b55aae2eb9680ad530e3c019400380ca000ab43d6872b395a9e2ca8688ad4b406c1d6838700655a8e0af83aead43072c11a81eead3f04ec3db9234ad3b071c0a1823503d95a6e32591270066052c2fb569983ea07cc11a91d2a3971f4c8e55697816a26c2b4ac18107915a4e0a883aead234324b47d0b7088a4122b46c18526d9048609081230f59463e8c781f2ab0b0704ac2568b819e037c12a5689871e0f2aa6cc24129b15a1e10981eead0b19342b056839ece25147e256818c8218cab3bc5952ced59fe05481f0acfb4d0407180a9256559ee2ef8634acf31b7c4135677891a43ea967c5c70c51109e21392ceaceb0724206567381520dac192565f802a0094034806f095a144296dc015004a01a403784ad0a294546013965e99ff4e148a84c7d8c324b6c3094b7799fe31f40b58b76990332045bd816b1a2d59c69d081eeacdf1c2c38a8c6ea2a3191c24e85ad115e17f42e985630ab607948a8869eacdb01cc4dc566b83a218e2b34c72905b9599e13c82d8accb1a5c35086692681598e23a84dc988f31d438b8c468e1b1c347064dbd8b8a170c6de566182d640029dcd651074d4a1694293b8acbf005c0b195a2a94f198c9ae475f8ebe529a97cc81325f15976613827f18e947de1f191f6a12709148494f9d91ee3e72b2dc43b0392102a5f9c5c517e5279e3ac89e69b2f17142e38d96ab3310e4acc8408acb316c42d480e2acaf192c2fb56558f9e1eb478cc6b71e31578e35c95e2a6571ee48b581c1265542fe21b87cd217d594e116816b1fcd5946143828f0065593e3e882ad0d6e133438055e18fa65782ab6c5d90d6e55b2b26c5d92751592e09891beac93159c8f45647810e1452611c7590ea21d2c61156458cee201ab21c0f70f020cc48ec555d8f765572b20c22d1e6206547f449258f820dcc492563fab26038aabcc493092234ea85fc38b2af242fab1ec0b1107d58ee1b9963982760e72498c3730f8224c2b1bc1c103dd4aae02b92aaac6b00b4b0856338c964bbab18c3532bad58be0ec9048ab07560c3a4874f0e96306ab16c14f016207cab15c4910b6d460e8d4918307391fa639387e8ac5320448c8858d27b9589e0d281a903dd589624e957eac47161433d56218b0e3ccc29e54df8b4e537a47cc8f92355503632581d12819587e1168b5cac3b0744ada561b82d63002b0cc72724a1585e393885eac2b325c5c9816b1b21584e3288682ab0b171c32895852475504e09d9412ac2307bc0f8805102c553e611694f8ac1f1ee4995560d89764432b05c0e1068e581ab04c58d0cf5581e40a90b90cf62032b02c1290315580e3e48808ac03037c2dd55ff8bb2544aafec07315714e3e1f5938eabf70fa49c7453b8b0a14eaafcc5d90f5957de2bd853aabeb146c244855aabe708b434151a3a34616da47cc90d11f216daaf8c0fb2bdf01540f955ed8b8e19448be55eb856a1c02aa4c13b2a9157a62c28538abcf163c3278680abcb04ec58a55d98f9e5762af1c2a70e0157861f091ca91a320744688494abbf134ca8f55dd8c9e202aaedc7d12bb3134c38055d7845a1132aeac7cb2b2947363dd91cd0b6d45be8b787da81f707bc0f980fb016d574e02782dca4ff19bc93f55d186a620aaae7c3730f760ed2ae6c131044620faae5c7491bb55726039898cab8f01a40de55c5ab4a1022ae1c1092391218e800908d1e9242dc7eb90c9066a0ecc0ca80ef10c557061f881bcab7f14ecadec5850b0e5502addc5c722f930ae3dd87b9185556de034806f0192036cadb55b988be0b1423055b78b76144aadad59d081656ce10881eeab63192c2fe55af8816103404c95a4ab5b166487155ab812e026420655a98b1a452aad3c0c701a2095497855a587220e4c01955a3812e02540f955a184aa07c2a94d5292b29567e215845eab3b07bc0f980fb04a9540ea818560ab370cec1805599868e2022acbc0e10cf5565640a842b10154d6e23b8538a3ab19449ad911e984b30943a791d4aaff192cabf5593848e11828dcc5c10f2a46e2aa2c7d12a89564638086fd2b1f162c26c51b9a37217eaac6c1c10c51562e1c58437081556261c584370811561e463844ca70718f49c15585921a24148be4c259c1e1d54612554190225502a15d42b0e2a1c6c6a9542b9c0a1c646ae50ffa856205487f5583ab061d443aa8c18ab0738143ac8c22ab03061c30e557f82a617f2abec7d12af71ae43d6557995c21022abbc6490162128c2b1557586e62992ab9c38b2155) (q (ReplayFast.packedGroup 6 0x4614455894f114601cc1fb87a500d63ff478d8131104e181491987ff1006257451281d1081525761b9816b22fa0e7c80383b90b92237e2bb825912b9209e03589f52ca627aa39ac5ff0232032406b82550faa036c035867b0f921f341fb860513d6400c0b589828c0b01bc036806b00d2400c86d908f1e96412c302819713425d344c246038a361cfa2cfc73b0a711086459860084c32bac3a88ae282372bec3a88af682331f2c06d80d7023219ec40a865e82335d1c58b94510f96205408d87990b3e511c3da87c90f9a1f6c4ab891f129a22ac4a788b31146110c08c841310021a0434180f50842098448588b30f6a1e8451d8a250b8e447c1ba92bd1286146c39a82e50e8e2932130c073230a22ac48588b31146017c1b983b5076e180c57c8a730b8e447c91d9233245a4af4304826108da15bc021833310c9180e301819703f6490c03e460380de01a47ad86e11ed51086221806915e228f45358373246618041db925702d610847a541198c06035c01091d3102a1ed43e687db12ae247c4a69185129e228c341822308be0fc408c8a67130e2894add8a6a82331e6491981310fe204640f64603902a1ed43ed8957123e43e4341459f902a046ca2897470f961ed43cc87a5162e54a40e090890b3e1fc43258add26562b6a2cfc7db129e255c47b890b123e46ac3418af1044650e4acf842187e2265a08dd451162e5d1c3e5842111be167c3da87c90f9a1f6c4a788f71146180c32888150c9e046c5258b09211229ccba4922d15d255748b686c9164d046e3da87cd0fb6253c45186030c0e194446f88150c9e1e6408d8f3923f2209cba48a3714c20dcc0b69233245a010c56048278f6a209c1ba89430d4a2c0a8fcc7a321124cf456e50898f464d7279cc9732e5625ba08dc8f711661e8c8df811b21123ce44b98969a26e4d744b450898f32511c51e4f39827a1ed41b98ac180e60644037806900be0fc48448f45053201ec4a188330d5620722cfc1910f9a1f2458b87b50f4601b4035806912e22be451d80730fb6253c4ab88a311ee247c2e68adb07e22bec08d859f0d12088c0da959f026248cc533459f841205cc8ad88390ad6167c8fc829b00fa3ce208dc11b022217a22e6c073154e22bc2e64913931e1d5c4ce48df8f9a205432f88df1476194451e48df902a1ed432f8799117a265457894db25fe2b6a45ec65102d6265a413ca670ca229aa32fc799288d18061ba83fe8b9b2b043ab8af688435144ba387cb0c021f3451d83730f922be440a864f08861ed43ed882f129e25544a68413114624b4455880d07721d7414d829908425d3441386a515ed1086105807312e2017c3c888270aea11bc26088db11be22f448984210cbe48cc91685cd00862082413c7b50dca1c3c57d46018f9a1f24a288b172e8e1ed432886550c02292c5848373225620bc4a688ab0772209c2e1974b15d1209e19a918500e61834130882708e24bd2300cb170ca25d1c32794510f6a18043ed894d11564614306967906e60ee4ba6c6df2ab959e63da87cd0fb625348c2860d00da01ac51e974d1fe21ed4b3c574f949e1664518574d8f9a1e8c1ba935d14491806037806b0c02402aba5c8152e931e64b9549fb915e27eaba3c7c3202d5d1657f8aed00d6008400a89a502c605ac09d8fc8a43f03b41188077a43e01dab9ed73d16a9405e5aa8751167921765a480db01b201b40358ff10dc2405c42e935f0ef55d0e24497418b1e144287ec4e921f95cfe06d80c900de01a445785bb0a2d5cf62cc8ad6ae7719242fa49fb93f61d5c50855c184865702b9cc64f27915cde037806b0c315cd63e5806f00d6175cb9a57338fa65ccab9ac66f0c395cce1eb943ea11301bc03690890c0e423ab98c06d00d61ea43d083ceae5f0dd4413530580724fd4982572d81e203d40ce572b8c7a1fc29d7d3af00f1501ea0387d6ae530de420a83b4ae4f0b9419056dba66e0bdcab854978c8a525a9abc33126ad561e0c99586ab3f2054acf5685816a5a12b35c6412cd54cf6325933cac9f1c94b2750839036420aa68c73b29a11a36074868ca56b140495a53dd90224f72b65c63b2db559ee320967a834304740d046f38c861bca4cdc4831335031603180c492bb1b844ae83d0ab0f07ecb6554b789e600ec03b4319a96e48ca18bc3170632561a1b1c36b06c6038aa09d43906ea504a9eec7c3100e0d349ee57258f921de4404572385561bf28ddc7b923755c86108834d0d2e5c7e0849226ae3b1e14226571b84a65c4ab8cd3430fb114962928632ae2f1174b8ac34127c95c4e218842f01c55c46043818103755c3e7eb8f49032a4002a56c0a929595c363a0912f0e09568604b80952b415c2e04a809b0ac14bf604b809b0c71455e97e8f5322ae3d9ab84c1830dc55c1e0c186192d82185ab82c3cd056a0f4ab5ad6a92d6905e60bc83ceae071e8c3d2812eadbb56940198143039a176cb6e57018fa20ab4ac856ff81f202dab7bc6412ded5bf60f693a103695bee1528276adf3092c98b56f7ad0218e4336821901c55bd63e88700ade705fc0de56f18ba217548e956ef8c96568c0a995a6addb048c0f954ab819a52aab75c20d23a55ba60fa81f1023e4efab73c05902c55b961c791d2adc708440f656e180660734ad756df8bb2121ab6ec17b025d57e63e995f8adb719849c356d982a6) (ReplayFast.packedGroup 6 0x28a23b1d4f508261d8c1f983e314551d8e1ba8b1701ae032403580690886460c12a96408e632c5c1da865100e6260c4c2898d132e2c744c386dd2c32269236ec7b9225628a44a78131114623dc9bc922d132645b4368899c8b9b25f43aa89a2897f127448943b5962e035c06487e3076a26944c18985225641b458e894f12b209544c58987114623343b1922d00da01aca2c909b2026416444591e7082e111a1dac11901ae032403590e728b2404c0cb905904aa1164228880a85370ccc39883110d8e47ca09fc6b5266d046608c87a3162e04fc2e688030fc628844ae87cd14a625a442e933d15da0a6c11186831046246a14dc7e30f461ed458b85cd0f922d243e68abd14a60dcc99e8aed0b86064425e84bf09c617fc4bd806d00d2017c36e8229045e208c456890312361a041da860b02da0a6a1dac7e30f9a294c4bd87b50f4a036c06b806d00d2017cb9483b514fa104c20c892311ce102c589867b1066070479e94b711f10a6e1b9829b05321b7c8f48797138a011c9bd49238f4a1e8c0e8932d26b9208e45188f72a7a45b43688b3c8dbb170c1b986831236247449188a311ee2414466953d073a45b430586dd089a112402383b31e5a250c077882290bb294c58b80d7019201ac42e4969827e200c3f181190f9a1e8c06b80c912d24cf44d2825507ee3ff24b4c13f10061f8c51087cd14a60dcc4ae8b170f6a2bb42e1860912062414451891d2a7a0e7434186810262088c5aa946f0b324e5456b495d827e200c3f187cb15fd200e09f864f10061f0c4ba4803823204fc2e68b1701ae032403587c30f9a294c401885d934a09541fb965290071f0c09f8b170f9a2af43e486511626193c3d188030c0e4cf442e48238d5a4eba401c06f00d63f6c805813f14a60ecc08c87a301b2035c03790f126ba1102302c06f00d6436430390008b9b1f0c54f413f823217344fa813f0c9e1ed430293c9150e1f3451587db129e23dc1b991c314ca04c440193791505200e8b686d1152518163278b1700de01ac54586510c2a2a1a2e6c13f0c9e2c5c3da87a312ba1f6c4a788a311ee1f34b9c86050ca225cca9e85cd15b616dc3688af68c0b181409f8b1712ba01cc41188032e721f343da87db12b223344ab891f129e242c47b87a50f4601ac0348af1147a2aa41b98a65026206dc58b806f00d2088c224933d149a25968b697430d11200e4cb86511005208e3e687b5162e25743ed8959119a1f5408c806d00d20644116844d069e0fdca3581312cce541a302c6410f6a2c5c4ae87db129e22cc09f864f0f4601bc0358635038225940ff822d045e208c30289690c2a25ba4b4c4150c01181608c813f12ba1e8c3278635038225940ff8b17045a08bc41183b10faa036406b896907ee4d742208987082a18124b4cb17027e25743da87a30c9e18d40e0896503fe08b4117882306e62994098949890472c5c3d1864f0f6a1f6c4a788b312d2228c02f89770caa1f344c2896d26ba4cf45128a3712e20dd4300922d082e4ccc2e18135027a213412d89430d56208a4bbc7cd12e701bc0358615147525964b2813e92df4d74533496d8f92292a4b2c7b5162e1f6c4ac88cd089a255c48f86890f0e1ed43ed8959119a112432787a326ba1f34527841514ed257609f864f162e1e8c3e689eb2252253c45987cb140e1944505895d082a4d744f7495da6ba19044f7863506f249da302c06f00d63fe430390c4827f1f343e48b170f6a1f6c4ab891f00e618140358069027e51e4517837314ca04c495886828ec725644668957123e08bc343873581ee113236ec1110b96182a09fcb170f6a1f6c4ab891f12ba1cd44a6918512aa24b44a788f70c0a1e8c36e8a17027e4cf4500413f93d625940c8806f00d2017c8df85c30d0645b4340860b0c1208a41178489008a163c0b684bf0a2604fc38388551422286c47386a50ec6236e14d86e68dbb1cd458b87b50fb6255c48f894d230a253c47b88a300e618143d1805f267a25c436e8b2914962ba4a9e85c322da04d409e86810c12119c2b484c311b62c9c13d88208dbb1b74432ca450ea2293a36ecb170f6a1cd44ae87a30c0a1f6c4ab891f267a25c4098894d230a22ac4a788f7114601bc036806b00d20dcca9e804312de170c341916d026a1a043058609044608a4117848908ce163c25f81b50a261c1c169949f10ca0ed422290850ffe557436e908690cb242c02f829b053221948d591e912e625e44bb875322e625b24b7cb170f6a1cd44ae87a30c0a1f6c99e8971129e228ca9e804306e62534455890b03221e944b78a4d2b9e0edc0b6814110aa4fd457185c9109d2936209841514c2102c0e081d124762b724b8c7db129e23dc8df8a6506e628da4aec119104f2a4c3a88a9a8e6b2c5c30281190f9a1f2c3da87db12b223344ab891f129a22ac4a7890b03221e943d18971140e2a1c51d837314ca1f2457c85cd15b61a0c09a86810e6a20bcae784470536089c2c98afa8e6b104c20a8a67081607040e891ab15e118163ea81190c0a1f341fb873528d6200e3e589948e6b18143e687b502621f2c5039575147518163e687350f6a2c5c3ea81190fb6253445583f70192035c12a87a500de1f244138983131626844c2860506e61ffc4018a65026225744c384152e52433437090c492bb1904b0e48278f921ed43ea87db129a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c2a2ac3db0795512e3cc879d0426083c30b54498e1e2e9a6d8cdad1b6a1c246d84e038ea2380aa00c3e12e214dee3d8937b27031c3c38a8da6a6f71ec49accdab0e1636ba996c7990f3a133c309857f0a2d4cae3cc879d2e6d4ca63a88c74a60b04ec5d952ff8fde536407180fd03e94bd63f787eb0b66093e12786a0a5cb1fbc3ce80d525fa19ea95dc7d107a54abe35a8740a123424480283b3219549de215962929ea464440a97172b3d495e35a92438eda1d02918c3211fb2496290fc4152246111c172952ea3fb0dd495d51f9824200ca8f3c815085a4cba8dbc42b08b946ae21b9532a3271ad48c1517d89a645f28c1c4d30eda45f6392951ea2e31db437d51398e46494287cc01b255d43c639282dea1b71db485d50cdad6a00ca862c58d2e29426e2969174a11f1f2c33c880aa1130b6c16e808707ed421e10c96d4a10b1f243b686fc8ebf175cb6447118e221d7a82cc0310052008c00d95c4938f173c4b8c7d303021862073c7b90ca245c201ec03d01ce027c3ad89c691ab192c4b8452188d2148446a849480930124b7f50558b9e4d62825c0590be9404e2e39192a0230f5c972500781320d1cb8f50038fde07ba004c6db00113ff63e795e30d6e00ca40fc577103d151e01d84690a8e518c7fcc0e500f13f6e3bd858d10153f361a3830689bf15f426f4fc9a24610549184f71902a5c4c4054f6b8c9217f27add4010d2d1a4e01f83130d261a32423c881108d3d2e7a4819720013d067fb81971e813cf608b81c49e734fe417f4f2da7f245da790c57b0b713c7e27d8b2497e311b42b784c296ab1d543a88be09627032c06f85b8960715ec9ad4af180322bc257fc37907fd2bee5de923317a52be610e818c95ef02440478f7695e300bc2544ae9806200bc1ca91ee95bb44e43504ac1ab3a083c0f74125824a5b3254fc04b02c52a6e0808254952706340c580cb00320222008c58308fa1382004c0090986002c00889529517018c03283b8950f14b49914a838c76198c31a4a7d834a29ce08e818a94d7086c0c64a6182762aaa52bc63d207d29360c081bc945727bc5f88bef0e2a2fb2511c0ef223601e2416c82d22d9282e36691c293f71adcb5491ca93eb016c14949ef8e0e49420a2d6b1006605141d4498b82623da235bc6b709aa1c024bdc15f120125e63e588070cde25de2c2853692eb0d3c1704971a24e17d24b7c5350c6525b637b851492d70f54480496987aa4b924aec05b118525262a89380920719bcb5548bd881621263cf91328f2f0bec17795828dbb083404b810923f9182603088488c0b02641a180e2860715bc23684c084eb0c0c17f82750e7d108621088c68b9718f47904473869e599a1dac815073d03d607a811a873f1ec497f40f582320ed407a87e310224944904864f10160e7c3f18073162e1e5c33f847302d61c9c4c6447380d63f34808439f81ae032478f40f5876a11cc1b987c1076201cc08c80db01ae01b4035806901ea2af44b5898d225605ac4a7894d12ae39f47938ff1200220bc45188f7230a21a41fb8413287220544058aa50c9e19ec9bc860b28ae04c42e585c920220e7cb96930481eb2c5c1da811900de01a4304816b134a44ac4ab891f0c0a03d445e86dd0a2e579caca4605876a05ac4d2847306e61f041d880db01ae032412a83f70c0a439c33d8a650dba04c4a2a48bd876a18240b589a508e60464036881501ea1b742158809117a42341d990c8917b269406d80d9059a1c94169877b133a22fcaa6897c8c130ed41d88073019201b40358069002a39f47938ff120020fdc22188150c120b341698fef1fee00e419680ef00f220ec44f835706120c4c9948f708c130ed41d8806b20020fdc40a806d1fe201a4793806f201611cc1b98119162e4054304880b2026104c22786571fee20bc4bd89488c1301bc03485170b1e0ed41d8806b20020fdc2218f2708e60dcc3e08073162e036c06b8021002a193c33d860902c65d147e4882f117a264c8d3813d03fa487a45ec8c12256088ca2489568c131744b9f4473876a1f041d8811900d651e44c1816b2002586451083f72256253445591851206193c8be85c10b8627ec500416d944648ca07ac3b502da05bc40a8b172256255c48f894d230a22ac4a7890b1166228c4c1837312c61f0408c80db01ae017c33d88bd132e202caca85c7223e104c4c3944b0d021a0c4a186090ade11ccae792bd1006097407a8333008647a2481c8151016565420989ef06f20eda47cc4132bb921760778078876b2c5c06d80d701920ed4327867b0fc6217412a88f9130a2c7436e48f980d601a401080151e6223040b185d111f22c7448189fb28f1240e4818a9f14fa08b491991b7114d240e895880312ae247caf98a5691f30fdc51588ad845a412242ec3b50c9e1f8c06b80db0cf6205439889eb130a294c895894f11ee50e451b87638f625caa36ec983134a1b744c3473187b650ea1dac3b50ec61cc2411c72728c91d8e58b80d70192208c3b189eb20da27d412a822d0f2d208e08c88232b2a41b45124823962e194406b80c900d601a4010801504aa23040b18797045a295c8778a8a8f2f01bc03588228ec72c5c302811901ae0324037806b00d21d8c3cb82551e62200c54f822d10473fa4303905490071ee4514479780d601a440a906d1016294c22887b91e62) (ReplayFast.packedGroup 6 0x201abe7c81508be117486288089e5715cc79557cd80b253bc25557cb813a0c347d157c989021362be3c34925a531066218c3f987e124c620570182b6052478c52c380b24b0a9dfc3a5277d572e02a92c2a9bb1f244055299a532202aa0ac57b0a6d4576274915ca7c707c402881eea45f015c02981f2a2bb45741814f51854a472a091c12329b9246634189190c45356e3a283270b0e5052386cd5b1ea21c3438c91498e263802386cf510e1a3822865c0870e4a0b8a386cf510e1942be01882ff060a0d1c5205033880a21827adc2f7064d2c3e0ad8b0e9bcf056cbd74dd98b9e174cb804db9ad620eb232ec4a30cb935de1b482dc96131ee458492071b6e1d448a44d7589a61bfe15686fe99531f740cd886912ad2c3686590af07f640ca585c28b20212c26585914916122c34ae54ca7870625a41ea922f08b92c3e14897ae961b2c3432287490ea635da586c8130eee1de43dc87bb0e922c3c5868dbb1952199496e843f1eb6038a585cb090f6e379c3a4914896131ee43db87bb0eda1dd43b98b0b1bd2329c6ec8b091b72199440992dd087e038c9f187531aea191434b53e38f6e16c43a98d74a29323d46ee506b8cf25a327d4c09b0b0a4f8a7c7d06b1f523e3c1858fa09fff16b48a44fd59ffe3f540ca8f46af8b35e43ab8de2af871d4c3a88d72973b2e6c3a88b9caf831d4c8b256238432588ab72c21923a5554e1c596e4a6c31e8c3d583cc9eb3206c9b04819af0613cc7ac47e590321f94aa982bd08b95efe7a59048af7b18fc50c57bb893a3daabdcc5350e7d5ede3ab8d6a991f1d5c6475671ace206d2a73c6a72ab946ee1b98a6123754f9e17b8744a14f00cc35e82fd20e714b43a248ed8066449c473c49b0bf121ce06495c3021225742af4845841a539c0ec95fa8c43192c05884a30ac1147e2b5820b11cd07161a693e6814315ac07585430c420714439887111da211428f8007014141ae83590a7061e41ca835c313061a41aab71c7ed03e9549e10b96e2a77715449be801d2a4d3cae23493ba9ab73cac9608d5b1ac15ed604a80b12dc15ece2939318af63154c9fd57af870a0eb2bd6c03b09e65e1abd5c6d923e95ea6184835896070cac58157a789da5e1a440c88110755e9603780e30056136a94bc56909ca4a5a27ec47509f94e9627793a4a44f042c91357a3a73a205490d429d90ba001414e57a187660a7239bc7370a7314f429c863f0c695e7e3ff87ac8df3102c18346f58dea1be43d6579d90021ce43d6579b900e1e8439f52278682489abccc4e5258d5e5e1d98f24af2b204c34d5793a7f20c1abc8c6b50e761bf2bc7c607098913862c584e0af1b086c0c756b78696162c3bd54b58f0252d28f1c1272d6d0a868f182a0a75b47bc9d6578b843a0622bc4c0392f0d0036006829caf0f03c403c4b0386160d62579c17d0799257e2a78b028b4703dc2b687810b46257c1ac44fd89fa2bcabc2c0a903e95e0ebc18f5309da43eabc1c4e509d23d82bc0d78116ba1d6c5c757818eb21d5c5ad577f8b9e185a4adc95b05c55df60c290a2ad7f1904b5f561d8c9a156aa37c05b095915260728548a5cf01543d884772c3949e63d8801b24f1456e100915b10e221dc0b992e70389196612c865889830154a37400f801e1302bbdc23d0d3546b62e291ad0c455de63ac875717bd3d5627684e51ea95dde2789106aedf006c01884aa9f57057c7d5530f837e4c3c0db518b855a0b827d5c64b2b452d1e0a895a29657166434449efaede27bc5a38b3b0e1e2caa5a3cb4713dd29d6894918b22451ace04a80990d6529be7d58ad494bf29bc52f851d14e92d1e3858715168d2b66ad0864d15b21d5c5a05775813602542af57738f4e1d12bb8c7ed2b410c8e9bb8322aedf3e4c524541b81360264a0d576d8f4a1ea437d49ef93de5d92bb1c3f11542025404b824303e21fb4bb18462a1eb1c1c27790f4aed7034c063836eaed35d8c5505767857e1c02bb2cb410ea22d62bb1c42b06ce1cbabb0c0d301a21cbc22050998f4a4262208c099012e10dc208575f813602643a2485f8fda217a550c095013256ac550872eaebb026404b83db081a080a9bbc099012e4dda5a7c9e5169e0b9c53d51718f921ad48b8575b806200bc1ca575985165a4aabdc7c92af55d5ebab82f32b895d5e01981d52b5d5d561458320aea719bc94957518e4a454aba6c7ef0fd61a82ba5c2bb03695d263cd87990f5e1ca415e8704ae7338c4b9c8f08927748fc49d53058f5e1ec43d98c75260a36d2ba3c101009959e627684f32cf15d16293873eae871c14394552d8f361e64269952cae7f1c2c5d65679acf23bfab9cc4ed1dfd5cdeb378c670e1e31aab96c7b10f6628dc4c2813b13d551b6493946d0f261b4a267c4cf0c315cae07880ef1da15c6692f86fcae2f16142c6873ea4271eec909953cac7f0d8cb1f571597521d445d94f218aa203fc790571181ee0d5a994d32918d95bfe3a88dacadab092c34d56cd8ea236bab5ac75116cd59e677c805b28dd599e12c9653865a0a7ab20cd3f0ea234f2b14d6291af61d4c6f956298eae1d446be561d8aa612b2aeec6a52381573e6d287511b4156ee0838328aa671d443a98d6caa5f1fbc3f5823d2a3f199c34d54b78f3e034c84f8440a9331eecb8c546f8f624902a35cd5728c71d446b054598eaa3072a2bc7af0f62)) (q (ReplayFast.packedGroup 6 0x60f62eb8616b0771c3439490e8aee730743a88c26a5fb026cbb992fca96b15b4a5a4c219842309c3848c1ca18b2024862880ab0734dfc3e78616b06f07b40fa86411f9d01d601b80ed033201d2c1ac10b0b79002e875907721c64364005908ca89b2054a2643d5a0da10b41ea97ce92030f5c48058338f56174c2ea9651267d60c63d287a90df960be05a9502b05b1d643ab8a2aadf70bd435e96fab05710f4b9257c9af921c12210c1c1084146f62e38651237960a635e8276b0071d241ac57fd8ea23792be9cde50ea237b2a08d411162922c620a88b120455ea609d91c6af4f173cbd34f658f9611d47b284daaf4f17d44e3979920a95ade68087511a0548063a896b691071a349008882af4333b43a88ce8af3311d4b6041478b9e4d9c4e3814708ea17d2bc7d2c91b052aae3c78aaaaf135b546795783ad5200cc35e90aaaefb50743ee55879a1e1d4468948f99236231c11688f92351098e38c82632ac152a640e887b050523e647c8682884310842244afd8b361c6ca5448758f0a0d62113c41506f244a49e6882f129e25640c981ff0222561c45988cd23f6448c57f844710ea02441958afd01e6089c3298232aeb3161c29b46678cce5df2b77d6d519aa1d5c67956d58ea25ae63a98ccead6f1d5c68656a19a121d4c6935643ad821b8ab16c7491a4949ce02d9272ac471c34874560b850a0a3401953898b9e4e22abec211211d4d3e22488c71192228c4a8934ea38f471c58a555181da415a811c41515fd311ea828c469fcb1d446294f29a04a40648118fe511163ca23f3c3e30fcd526e3a5949aaa7321a448f819f09ee1a22a30ccb30e9632ea9e3d3c7174e1d2c5d853c78ea21d245d25117971e1d445c85113823251827e1c7a50f3e1eacbc94f658cee4f1a2a4c7a90f4a1eac9fc826d1f9a1bf22a1d113222e3f0c7b285430a91055e3d294d502ae203aa72d4e51bd5055e06f80e101aa5694b548440828f051c0ab8032aa5b0424c0154b7866a5e82a4ec5752f1d3d562758f54a8e71c94a96545781de01f296fc21325bd20860168820a7d73eacb77465781ba195a9bdc56f28e54d5e27b9788a68f042cbfe530d90365b52972c5692f312c2633e8b08a52f1bdcb5b520f82164b628f3c3eb2eb146ce06894b6a21f0f6c8f350858d6a4212135c26b13e9424e9bd94569ff303449724d9f806a3fe235bc7cf0d6d25262bd89488c0b01b43024b2590265f4a57bc63d268d2b2e0468af683af08540eb499b8c8617f24adc7d31335254e1c796b8926f15b4b2148f18f725542427c7b7109d208600c8d9e8ecf09248494657885e582a2d1c0ef263913163228aca88ff1904b5044718c9a58b2237c38d2af90f46320953885d711d423f85fa8503454c592855e84531cfc3a2858b221d069e4ad82e0818318c4b1140bb80ae46ca006d1fb24420034986400b84b20f448f6883324422274446891711c6221443e920f0dc20cdc2bb8279052a4a5c869800b1f62015406084e309861314003846d08e211bcbd390df1e92154c28581a7009243a49f583090efa1c7c856828105d61ee489583752939002e005825907a247b4419888d11c6488437083370aee00fc07597a712a63d2405d90e92ff60b5485b40c184b20f4444688e30dc24a5c86980c10b4a437a0d3d0b705b203dc3c097a90091030612c83d1111a238c370929721a601540059221113a23cc44283370aee019c236925501823d2485b80f9284603dc9ab85a3034e254c1149048801709641e8888d11c61b84046809300163ec486f88df09c63c84871929721a6169602a84770aa612a20d3c1ad034e3f5c800804302222082060c6e1285a223447188df127a13ac7a482d521d102ee05d80c1126e23c43be84eb0ece16842d284c3098a1cac29f85430cae119486f95e921cd491e0749246a6630d1c39d9330a12b1e8c84a4819af06206487b5467a8ce435ac13c15d02963c62286c50d0a161672c12c6810c46163c28d961cb047170c9a546558caa1822c10c96704e145ae20a8a548c5f1eac3d195950c5e45aac0fc6a50d5a2342c0ec3db2fd132a60b58ca8b0370db4c0cc24708c55fa640a97e8b02f193ca80581584ce3f32c09c5892331604625085f8855f0abc13b4a5586f22952c07c2a9055a1deac06c6452515602e3239188b013171458a86252c6f04c4b1b580786c23fd2b6ac6472da954eea9d8842b00b190c34b4c698ea231a2c01c581038960061b18460a20f10f4a0448199032441abffc3492242102227cc59b09f15ff62c085bcaff722149108841113a1a343a9888287b30f640a2815512015fe629687ed0e8a1d0c3d387f90c655fdebfa80e30cea3dc2bfac6730ee65352b7bd6f70a66038c338c6712d7d5fce3e696c6afe31ad435c8306a447024491157ef820e0952bf6d75b09015fae30c811d18f9463617e827686930d2415845418b8e15042a58623231a45b2653c42d194d5fa6be7880a92cf173c9b385f500b212a4017847b08ea184c30c821d034a061c4b390aaafcf05449b457e588565f3caca424d849a5f5a8dbc815236d5f8e1bc8942afc319bcbefc5d726bd5f7683987a7150d5f6e031806103390f961f287e6afb3417c83a83b31fd955e6abc8d3f091e359abebc36d08c55f562e187b9280d3f1e0cb8fc6902f206c40b83f6afa71f2433497d18eee) (q (ReplayFast.packedGroup 6 0x8260a990b480ef2b5c2498b3c80071fa4001807714422294a5c89a4800701dc45280030412260c4ba8b168bd3191c32786633012265a225c66512e508260018a0f162d000e03b88a5000608241118473062f619c4c142098cfa035c064820904aa4122104c06b00da000c1e4841300ee209c1049071268a281a001c82700ee0c5c2f480030412281c87e8a3b0fb6256446681512bf6299c20a8448841301bc0358615216a193c09889f2800717a418b867d104e229406b80c900de01b4035806912c609544c28fe7208640f479787bb22520ecc8d389590aea08244668003089517a618b882700ee229411185e908e6260c4c287bb2252253c47b8b1d026257ec4c38227131d2c764528b152e6a265a2f4c06b00d22654503815103690c5e03b88a501b2035c03580692256170c4a788f70bd204c418b8223036a260c4c295fb20021104c374317a256253c47b916d0912255c48f829700de01a4ba0868880ef229414b87e9104e01ac0348317026201dc0dd839702322c5c037806d00d6269407a8b1d0c9e263c3dd87b7130a26841e49731100a54224c7d16f0fb6253c4ab88f71216247cb9a89970b8a16dc244854b304a263a58ec06f00d6465c30e89850b82175c3dd83732252265c4a791cd12861b144ce4077827a04c403b486381da03bc92240778cfa138c85a89a500ee618c4ca407780d601a43dc912b20023d244ac88cd10c607ec07680770465218e036806b00d24914224834f0826218a18bd3a3062d283e0358069141d0c5e41387e9052e2294271806b00d226940de81bb044607947a48fb1062e2512507c245037922960358069004200540c88a0f114a178c9a748a5941e06440358069004200549a793cd141e209c03580692f7e5c3ca388f4b026207940ec8b1d114a598450348a58f76209c036806911492c7603580692e1e04c47a5934307f22c744f590fd20023ec481892452a0e4a14941534380da01ac9e889eb140e0f24895841326854f460c8806d00424f44919839d144a0dc4bf953d180da01ac45488a312b2231c89584491476104c1e453cd8fd22bb43d8819101ae032403580692f7e5c3c12a81e725154d3e0b1970e941f01ac0348a0f2f7d465e037806d00d642549b64a0f81ae03240c893d092eb191c3d9928a852f0a5c8cb447380d6571a14bc29709121fa455e8073104e035c064822312ea0954507934f145e296c239947894b7057c2fc87ab0751283e1118073289e283c52d8a2e941f01b403583c92e62104c039806f00da112450788c90e0e2544b7a87db0f6e2ad24bac7e9157a01ac0348975289e4f3483894792a6206ea9e6c07330d628ba52dc073225211cc9e6894f28f2104c20a88f714b64b74afd964b154d61ae3f48abd0446209c23994792973054485a4975844601cca5c8a2f12ea42d2a5cc297091201b40359095284d0a5e41387e9157a01cc037806d00d60a5c1e48413232e088cc36986b138e52e2c35c025002a61aac36c8270fd20a5c8cb8223157a035c0648025002a0954c35934f80d601b41e4841330da04c40af934ea8bf1f4ca2f586d80d601b41e4841300e61daca5cd345154d4d3e9a79478a32f01ac03481bd2f7e57224bac1310fd22af43dd882700da01a40ac9479114b0dcc8e294b90e0e25d2239c7bb0fb6253c451806d00d20dcc1cd847324890a5e039986d289e51c45538a2f104e036406b806b00d261c42098441052e05acae49197037606f4a3c813104462292c38c06b30de4002c30d861165d61be864806d07664232c36c025002a178cc35c4ab21a5524e38394928fd31fa4c34c07302d1619e3e6943eb0cb01b40359090b0c719949e4586180de01b435a876d299d617e0369085165d61767cb87a726bd616e09885fcafcb1aacc0f567f848e59faba1c7ab309657be17e840ea9070164af7542b85ee4d8c206879f0f521fc49c5c7fb266d3ce63d684071e71442621595ab2fc9279e4f38b3ca1fb1ee43dd8a3a9ec7306c3ad8d849e9b5c4cbf4424d87e20932707cf4d1ec643f488443e982b20fa470790b580d201ac0dd4e0f82b24dc49c587ab0bf217dc32483e9232e0e2470787b112ba26d43d487a50f563d546c14f5d856e5d0a7aac73f0e8a0d1c79c4f4d9e9a3d547ae4e0f870e4e2a703c02f0042240495490109abf50ac7038d5f1c1d3ebe04b94829883310462a848d189d03a60748faf01ee3e92074c0e901d642d2c2cc7eb08c51d7e2c1875f22a53e261858f88b0af5354220577789ce5ddac2ad101221a139488c4f7f811a024c7bf58538c5a1614b6458518812474a8d6c51d235957e689385faa19b57e48665845b08a19eac27c8132e4961363d6984b8bbe612aa64c8250bb25322c25c5dd006561268758781216d611e65e8d33082a33f2c22c81310115c86409900d2e421a6aa4bc8af093a16b4a4b85d325c61442c21d3e70b0e4cda006c3b310960cbc006889ca63f097c19982eca6131af417a8740a5cb0bdc192459f8b0e167a88ed2e5263e4c220bac207076605d4a5b4d6581324472000c32d01de00045114d399a7235942488d80a23703bc88d931ab083032c06f85bcabcf45ccaf3935ea83b50743eb52d18f624b42c1fc42b0811590e32885c72476584c30581c104460594110514dac8645327f9c06300ca3fca8fcc069009647e21e3c3c70691) (ReplayFast.packedGroup 6 0x1fa486c908d0dc243aa4cad6391339263ea9f875113c125f603780690fb21c1c28b497392e625f43218003131b206c8c4497d92e6000c037806b162e25f455e83f107ce046407a85cf0c3a193c039800307b628bc1f394792252255c48f898d131e12bc557954d2cd9263e551910b15712636001807307b628bc1f39479130f09e48e1497d92e651c44be897300de01ac0348025002a42d407a970f075226343d588190bee1924254497d957a25cc001806d00d201cc16c827902be27e4a1d91c3145d25ce55e898312fa04c44b9807300da01a45528aa705c21ee4a4991be92e72af44c1897d026201b4034898712e62a9417097330e0e3c8c5578a2f0f761f5c3ab874b129e2a8c55b88f722e62c54554497380de01a44b949879306000c0358069004200540b182430379260e0018073289e0fc41ed83e72b9228bc4fc87bb2376536c5539735155125f60358069037601bc03580692e1e26344b9cf231031259640d920c92c704ec51449138b1e45ba239c003048611ca06bc0d7075923760af933f0f5617e2452c1970326384a104c00300da01a41b38208904f0e14c1f47fd8c7a4dca3f1c77b100d1a1e01d8685a3da20cc42e4543948a1d644d640d78f5617ea03bc28b267d000e039800300ee035c9278073000601dc06b87250fc50c5e116868681af2ae43928b4280ef617c0018b4300e62ad4034806f0a2e494403b85ad0a8501de5a180771342209c06b80c9162e0954116905b0d0a2c9a001c31724a2000c80b4559a22603d218bc003202e1c9cc34416986e65522001c07302d22abc0b48077133a1edc0b48b3700061c3c3ec8959119a0c5c16987fd0ab2275a3fec82700d601a41a98f4120f5156600182cd095e046a1e8c813073d0c5e3db8169166e1c3c3ec894f11ee01bc034851507a20c5c24e811a862f01bc03485150912145c57192db0b5a0c5a1e8c07713390c5e03b80d7019201ac03482551e6217ba0b4c00300e601bc0349525129e256445988cd0ea20c5c0b483d107ae2ae4527851505a60b342ac45ed882a5b5c8914559904e1d6459789e1117e487c53b41698eae54944ac88cd129e23dc4518169091257f450d855915a212745754559827646d20b4c073157201dc00187d507ee01bc03485150a220b4c1668ad10eb216b40b443d18e161a94a92894f124e1d4424486d30eb209e44ac88cd129e22cc001882707ae293c59789e1243e29dc17b9230862f01dc4d1416980ee036c064806f00da01ac58b81190b7603d4995861927921eac1e987fd082605a419485590fe105a603b8827235225f203bc00307c201cc0b483d104f201dc18b800307d60fd42f68ae315da28045758715242517b603783d100060b340348515093a0c5c13c83eb07ea618480b87e90bda1d44387921314211fa65a187e38ea22c9a371c70f164d1a1638a87091691150e3a98acc87a3000c1fa90170a8601dc18b882701b60324037806b00d21eec1e8868502a658940db8223048a16ec28b870724711a163dd8a0115d61a143ec871515c51a16413806b00d2253c4ac88a3119a466c22681312561150e03b819100e6209c06d80d7019201ac03480250d0a1b8c0a996d9233e55fcb1281b70a6e3f449fd8245162e16ec33d85ed06a6150c32889ca8dc7514c4e04685869e12bc2f6811b8ea2046a2f6cb3707df1d5c568411b8ea62b2203bc00307d6046c18b8077162e000c1fa85c300de01ac03490172256253c4ab88f7123e46fc2f38131091206dc9a4851080ef000c1fa806f00d601a412281b702620fbc2f68a211692466c39288a70a2e23f42d680768bdb170c03780692256253c45188f7233617ac50b84890e4a14521f7c06900d606dc098800307ea0fbc25fc81309890fbe2e187c107de288450d870f280d0fbe8cd88a711fa01de2e191cf00ee17b208dc11b07de405a08dc317023601bc03586150c9e1eec037806b00d219943e58b170c32469c2e091290446253c7ce81b68897204cb0143d187d6000a18bc3d100de01a418b8a3b07de294c527844b097e145a225ca4f0f721c1c3ec844b097f16b44c1444b929e23dc03780690a2212248b68a37093a260a1f7c3f500050c5e1e885ff062d0f461e8806b00d206dc09883ef02a628da1f7c3ef000646fc47e895722560fd452943ef87a201ac0348a3b12e6193c0db87e30262294c1f78a37274605444f543ef82b2444a1e8cb1700de01ac11183d1147625cc371864f0fc6294c8d387b70d06292c48e88dd12a2531a1e8c0d7000606bc1118b170896294c1f787e30232193c3288811147a0f4494c444b80de01a4895894f12ae23dc48f9613147a4de44b28a36862f112c51d429793821d64571420985160b62001c29700de01a44528209062e000c28885ad1225000e4528209052e000c25f8992862f22940018209132651c406b820901920954452800313261fa44d28827132a03d48958397129e0c5c45989850c96057c0f795fb0382408c4c3420992c6283c58b800304121a1456d912b12b223344ab891f104e2294037806d00d601a40de90d920023d2484682230c0e1a1c078905708911a165078209162e258c001829700de01b403580690c2a11cc85a864f044604c40a88a010232186484a8a370f760dcc8cd91c5114e1c1c48f85170b1e1a124c1c7531461258e00187e915da)))) (q (q (ReplayFast.packedGroup 6 0xdd44b287dc808b3524662896f19061f346aa8d570b8a2ac4556872b0a7e4f543db837f280e1f5c098894f16aa1d5447b890b05da16dc3b080450a42188c314864f0382201c3f680b503e50dfe6ab8cc51a922ac4556872b0a7e1d743aa82ed8f6e1714a0387d7129e255445988f7125a16dc022837f0f261ab43558495303e235c089889707fe100420b82ec86ff250c372838106fe119c468496f9aaa355c1bc84150eaa2f848948965929e256445988cd07fa24a622382e511f70d3c7fa44b38f6e1a941bc84b291bf000cbf484311e9a0d8cc0c43d580061f341ea48cb936a0b8c0d68462914b25dc39f48658e6233123f4d1710c3651123c5c7511a751cc63a88cc68e230fb490446e38ea2352a370c5f51a761d4469b45f58ea61d5c6aa45e985ee55c49f345cdada203f41b745bf8b7e101454345bf8a5a20143a145178c82145a2acd1750e76458a2aac1312f5d145e00181d10a2e4d740ad97428a87000cc25896f0065145ebd7838503a2426c917936301f5075600184a9150e07548534483886e55aa23cc7ad08e7000c8ed44578006198c4c4972107d1107e9ae81d12d0d0fbe3b6813e87d3198c9d5406f961e01ba130c1653079082600193b882331db490d40f5a26a4d7a06dc42d1175036633197948193232c344407385e6193405a807308f2120c2b0407380065b8401984052dd901be001916326ba0bccc25406dadd607d2035c49b2e7501a6303911c80bf000c0ad96b2804b042c92f4023823a062200ad1e30311000e001801507e6482400a40218d521c4200ac06f002a036c01284ad0c9a000c13080210046058c1f38b21023201ac03483ef25e65efa011c06f01b6009400a84ad00be008c00181190c9a115a02fc05f000604641b382611e36173202fc0230006046403780db004a0054256864d25e5008e00182610f66008c125932b01e9008e08c800306ce008c03787ef0f36032480181f52f62017c9cd8745165d017e064811900060d9c03787ef03ea5ec4130806d00d601a4a7e805f00e6036445285cc81b3393474683b32e5901ce00a87b30232000c1b380230526110c036806908e501be06d807300060464130844300de01b40348021002a03641f382d308aa113c1ed82c502c6144c10495b70c9a20fc20f855108ae017c1f483b308e73a1c70e8e9900723f1a1f4c0030232036422a844f002a098406d802107ce058c039806900de0b4c28982092b6e20fc2a8864d08ae017c2218e8d1cb23f74711405f80de01b4035806900be39ec7358e4b1cf2385473a80930ade03b401b819903fa47c419a8e6e841301cc034806f023203641698513002a098406d802100060f9c0b18367019216b405b96f881b301cc08c806f00d208241f483ef01b20b2428a441f8232000c1b3854281b3000c08c836708860364036806b00d2008c1d791591fda417c79a82ff032e418c81c845303b241d4bec841f203d0fa6001820904f20fbc03483af0f66046403597bf08a6116c9cc4209802a098406d802102c60464001836700d601a4b8785cc81b701cc001826100de01a43d8864b01b64bbc1048a5b01ea144489e930c8413036c039811900de01a4169851481b7192c3d880030232115c039849d0c960464001836704c201b403480150046036c14982df0a0e26342ac40db8232000c1b38015019202dc32580db00de01b4035806902be25ac1d783a903ea5be4164909908a62c5c9fb83e91faa5d3cb9e8119059201b4035820921210fa613089a507d261944c243ef84c2046400183670b990fa613089a30e2a267214bc46711bd098600183f108e501ce08c800300e60d9c55c8755137108261048b370dc6082638587151685046e4c382de8233046408d800300da01a41f882e08237046414b82090236098406480f5265601bc034851501b616ec2aa87e884c301bc0348515004a00542d684ad0f62190c3f44119800601ac03495c10e0e082408d8261202e0a5c283886507d2000c06d80c900de008408c80f50b7631f440a913487d31f644a691851156253c48588f71146000c40d824b0c8e4c34230864f0826618c1f495b10bea04c42e0944d290a0fbc91989eb14aa281a1f7ca6722f628921f4c003261a092c0358069004200540b188c10bd2264a14bd0170006046c14b89830f62192c854943c852f000c06d80c912ca16f2130c7310005082608d820900060f9c40d84630f6644fa104c00307ce082408d89e7162e25f4383800307ce163ca1e82610b7e1a2411181bb902a118a08dc11b0dc2000c1f3896482371b8480b8973000601bc0368069162e144428b84890e0e0f9c16c827904c206ec24e83e900d601a43eb8957123e046c59b899d15923d2c595411b82360fba0ddc72500060f9c104870703760a5c03580690fae253c49388f70bce17bc3c881310da65c3c4ce42618f6a50fc43241bb80060f9c383806b00d206ec09882610bde23ec47e892912ae1f5c8a3878b0da62c9a4bec00300da01a41f382e090cb1eec3db872514951b86a2886e112fa000c887886492fb000c4be83db0a8525f60368069002a008c14982d88dc3405c4b986e12cbe1ec432587e9a2be000a370c06900de145c39285110f7625f44a788a306e6000c036801500461274370829305b20fc44c7899515c51b86037806d095e5a5c7fa82cd2082) (q (ReplayFast.packedGroup 6 0x265632389948007000cba14f19800657e26b2c0031ac939ee0018fae9ceb000c7a64db9800661326aec0033095356600191089aa7000cb904d518006433269fc0032991051e00181469a7b000cbc140bb800602ea69dc0033065341600190c4994f000cb0541578006055a114c0030451321e001927697c7000cc134b4980065bda5a1c0032a592cf600197f6966f000cbf44b2f800636e2593c0031f51048e00181229643000c9ff4b1d80063c6258bc0032ca92bb6001970093f7000c4fd4aeb80065ed2571c00323fd2b6e00193ac92bb000c4ae4ad78006489a0e2c003038923b600188ec95a3000cb1f4acd80065d5a564c0032d792af600192fe9577000c9364ab980063dc246ac00311a92ade0018ffc956b000c8034ab3800657121b1c00306c52ac60019712955f000cb8d4aad80065c7a36ec0030db9051600181449553000cb704aa780065b72552c00329b1230e00188c2884f000c2134aa380065a6a53bc0032d61299e001965894b7000cb524a5380065aa2527c0032cf9292e00194de948b000cb284a3d8006569251dc0032b5d28de00190609463000c9f24a2f80064eca512c0032539288600193269437000c9a04a1780064c92263c003098d284600192a8941f000c9664a07800649f2500c00324e1038e00180e293f3000c8964033800600ca4f9c003224d27ae055810c93cf10dc96e413fac82261409f49e18d7657fa4ebc49316fd272e1c5843726c9270631f903e93730bdc4d245f5870a0fac9c6413f827e1934370413f9372518c4dc85f5008a1b8409f927f0ea2353c6a585c512fa272c4d249b98bea0114370813f24fe355c6aa8d4d1a9217144dc499788e64cda2fac003008a04fc96e843b0872204c3329523240e1b842fa9133236659649ff85870ee65a5c61145f5800604fc33292070f962accb9044b9ac26265c48e413f827e193432389c0827f04fc2fa84b9008a04fc4e085f50b861d444be89a51ac2353c4e5c0b505ee4d2cac49129190927062fa878b8eae1e2a2fac0451aae35546a18d4d0b8617d469b89b996aa1d2405a8d5326960bdc8949589190526963a587511ab9265e3dc920a827f000c4098045027e44cc3cf8799213e596cacc9659132b000c409966489731d446a2413f9b0612e402289950eda04fcbbc4995894a12e43868729132a3be494549958ea255e225ccd571aaa204c2fa8d370972059c62144b9aab64e8c5c2813109722d52432d1530e091b161ba8992808b261402246c1878229aa311c751132901164cb804528c5105e00180b5272a1674b4286dd03e501164cb8865008a269469f8417102a188c32786630cde19cc33a8d4f1a8a170c3dc86c5190a1f3421689b90e1a1b041ed82ad299926e60018abb2a021d64111980117c51b163dc85c306f21b14360c6c10d962712362c7b90b861f5c4a788f72fc61b148b64623882e26944dc8997008a18fc3a58d5d22be1e749af4417934a34fc4dc899710ca011420b86630cde35142e187b9138232144e58d4f0fae1d645f180b52695105e4d280451372265c20b87b91a8a5f843114417934a21944cb89b91382321420b89cb8e0e1c3415690850c45105e00189a51a7e0114432899713722aec3eb894f0eb21d2c47b8be31aba14b4bf0935f288a35142e087a70e5235648b69073082e1b4417a8c4521020a44c2549c19a0644a420a894f12b222cc3ac88cd224624a45f1496f8f9a25ba4dcc9a5135b17d469d49a58ea2265a4d1c70d13431ca47874997932a35546ab8d3d008a265c6a6874916aa354c05a852d2fc251146a1870d0b8653a24cbc045132a265c6aa494b882a1eec1ba91c512965264098899d8382088c0f749979026198c3a480f51aa526562fa8d3693271b4436594c2931f0c1c7e683451011263605a968503e6146cac649878d6a5c32022c045130b260c370497392e635524c1c8110f5e44ca4b2c96512fb1d444b9c75917c525965aa8d5491970f8c9044045808a59021eac367095d011602286e107aa51ac38689ef0e0e232c38a86ab188e25943e4896e92cb282c64248cb9a9235544658c4312ca2d524b7c003085a60724b2c815221e0d9c64187bb29b62e1446bc3f10486118a465c81516aa1cc61f383670516232a371ccc50e2a331a1eac6e328c6000c02286e30e620f543a88d4b1576311446b8c850f9a10b483697cf07ba5ea45c343d58e621d446a58abb07aa321446bc7bb0b8a1f5c4a788f7112f5f8c36285b68ec319a484146e58f9a329a371c003008a1b846a48cc51566355c6aa874916aa354c3558c4306ea1b8c64187cd085a42ecbf4876d07ba3544b4f8b848dc7310c3dd94db238a2e14356c13129e51aae40a8166808b0114b2044b9848a4e52259c0b5064d011602284b30972188e3a58d5c897301143a884b39aaa0ffe3a48d52808b1b8402286e30dc2011439887511ac2340c1ff87070e1a1b2c84282ad239a32121ffc7511ac21d645f185c507fe32145858c4506ea1f74a61894f0da212e220bc375109d0ffe25987bb1ab21f643b692af129e0f66172947a8703321438a8c8685db340c38a8d04808b35246628d571aaa34044b78c83008a35445aa82ed0e0e0dfe156908485db511428d85c505da193c31194c112190bb6001876d2612511429587cd1566535c4078d4d082629445c283d91886) (ReplayFast.packedGroup 6 0x5624ac5965b2c9e560c3cb81cd194e038c0428d76879b0e2c38791ab18ce348c7ea8ba3045a1f3421b958b079a0494aad8da70c96173cb1785f69fab1c3c21b838b163e102c9b28ddf0382583c6e34dff8e9237fa7e8c7491be11bfe26887770dfd254e4a996c69f670ab4aed4d5194a635426a6cd4d0e3637ca7d7c75517ed3ea66f98f9d8eaa303a7b8c755182d3d2e8428f41a25e495a79ac7071be61c3c1bf8dee9e5f176458b425384a65f5a791d84921c5376609885f884a30fc412844178c9a105a6b0d19b18e5225e2e288969aaf4e1c2eb96ab28ee60e430a4d55816a19340f84d538c8642a26a7cfab1e81238e47180b508a5352e40d824b08c1094640d8250931b19344c64d499b3e48fc0524d478442038a3b8c76f0ee2038a2c1c76f2832160c98c486590ca4c626a2c66b2ef5262e2e0898a9a8708b4a7b4d4188262942398c8150e6134de1f8932e9a6b1f341ee8b369a073f6c4044d01849a39d2127c24f01c5331e2e78b16998b27cc2fb4c859aa6201a641c7b90f0a4912622c76d1889035e2fd80d70baa174c14882890065311e1b0836901c5311652084d922e1310e078931c97c31f243b6880e96ef083c0c64069a1ba3ecc87690e5200a01a486a4b5583920d8a587c247046e452c6b281d108192ba633b80e288a7192c9bc85f70baa01b209fc81508a63412022c13f076a01124dcc42d2ec22ac24d6c7cb0cee5f42036c06d03e5238e32593790bee17f42ea85d30952238c02a806c934b202cad48808930b474c0f849738cd219ac2178a4e827f011409f862390220e7a09fc13f12e604fc5aa415782a6192c409824503ea1a8492995b0827f011409f919f02a6055c1e886231a9e35846a289ad26de4e546a5897d844612e2311c04502ae04fc1e8864b02a6467c31180b526de07cc0e087511a911e2e32580b503e60734ad18b0f2f5e0a24476413f827e25cc09f8b54870314b4a06413fad6e055c022813f1aaa35845c38381188a0f446a7822d0f1605dc64289b92b1105de8e187bb04f205dc92246e3aa7a466c1ffc27907e704c4446413f827e0fcc0ab87511aae2e146a6822d0dc6320cac482f707fd1b8e1b9912923861eec532895712b209e4098891f119a22345958d3687e7055c3a8804518860e061c28076862f2ba42544157930a055a176c43d309d0b3e20a822d234a29520abc045027e4fac09f804502ae3d2c167870d0dc60c5c623837505da467ca3187151a8a44ac4a788a30d9a0e6a176cc4705da1f2438383f30f4e173c2e98dd92b220fdc1c097c7082a43221f9d46306ea1c1c32587b10e2a17dc098815d17c6299440187bb1a8a321415686b715910c5e3868707008a192c18b8153233e0fcc79a933c862f310c6a68d011aaa1c34383864f008a192c5c28317026225f43d385cf1bb20fca18bc22d24660c644538789123e0c5a4bec5f70089238ea4184a88d0f14b4a22415782ae0b3c383870d055a42146af89a529f50b3e7a582cf008a192c4be8153267a4de42ea868711c525f67a582cf027e0114471897d02621d446638d61134e31124bed37929221d446818d61170e35146a78d4b129708b425c48e38f160b3e09f8045059e054c6628d571aaa340462183750fba530c4ac8279119a1d4c3aa8d3717c222369ca9565095d0b3e6628d571aaa34046a68b8518861f74116837512ae2564a61891f119a09e4595907b089a34dc5f08177869e12ba0abc0450c96055c0a982cf0f4617442ea96990ba61e9c8cf81770e0e1c34ac882a713e601542fe4177808a192c7a58177059e17542e8815702a62234343c68712f922363c581768d0f02d4b4c43f39aae34046a18c83188644ac20a894f12b222cc46683f2859f055c99e804482ef33146ab8d011906252c62141579e9604fc02283f71e46055c3d387ab0ba2173c2ea85d3031640045bb983b02ee05742f889f3059e0a9cac842cfa1a660ec36a90e7008a174c2e785d10c961ec4153908d059e50cc343880f1e5e0d1406f98568d0f1db4ac7913121b260bc30385b51a6a3514ad68d40859f099c16782c9215a3d2485b868723e905de09f983b0daa439c79180450c961ec47eb81111a8e1db4ac7962111c6436486f90e902ee181c44686e29a8f203c661cfcf190e5672471c1110daa1db4375962121b2437c0bb8607198622361138d4682af01147ce815d02963d2c1fb87b11f5202ec019826f27f23f447d786d52af6055c30b8c7d251e086c40786eb1ee1055e539908d21ce42b480091f5111a238ca4e90d92b1e055c26c4fd1a84e01127e6c21b0c393ebe3948f4d85be3d3416d4fa98f622ba4a134f9dacae01127b8c2df05b6013c7a6c10301112b060928ac09a9335246ab4f4b9e820112664d47715811b8e3718cc89e83192c69dc15f1a7617da79ac7a71bb13cbe3d387ab2f91321e10b95b2933b037c3bd46e18c964cf40a982450d3621840f743f38c022674224413f87a20116022813f085656ac37083f3190d35266a68d432c1e3522370c045027e10acad586e1166e3c8e3e491412c451b8609f83f10dc12aee21588152b2a582440446e1808a04fc55d86e09e3718bc87f8632957710ac40a91330f661e7c3cc84092cb656544048d65048e564c08580ab23925f3441f484586da2aea413c42b2116209c1c283e7236e567c9c683651089))) (q (ReplayFast.packedGroup 6 0xf3e4a7894d11460f3a361cb2505da093a2f5c13702661c6479a43cf9452262c1e743518b8604ec3dc912b129e23dc1a8950687bb44ac4a788f70bd50f3e91686c32e5d04de099870b0e2a04dc6e78df713de0f745d683cf12de34b21e7c1330e2a1c2c895894f11ee0f3cb3789010262057c8df8dae879f04cc3858715045a44ac4ab891f2c2637a44ac88cd129e228c8d48413163e0f3c67b497b8eae362a1eec1330e161c5409b8df70faa1c341ee8dce900759bc58586558eb2307a1eec08707c21c54385912b129e23dc2f58daf02a65b640df897d1bd104de0998719026e011206dc3dd01b517ae365916c88df192c3d58a5309424d421a8c6cf0bd504de09b89ef12de0d421e7c6cd24590d461a881330e2a0ab43e8870706fe28449f483cf18e604cc38a89ef0caa37146fd8ced0f7244ac35383751006253c098894308de171c6ee465582661c549e386550d631d2c6e94655845a27bc3dc912b129e255c4ac88a3123e2334b0991a90826195413c9507245a04c42378ce686a304cc38a83cf055a1f443838351172a36946ca8c571a2644ac508894f12b2336c45188cd245a46a413c84130ca90d461bf8c732ab64f1a09bc7d1055a0f8409b89ef2c9e1c1c04382df194e0dfcac1413382661f4c1a889ef0c8e1abe33286e088af016c16e414d829a00ca127c8131a8a27e412741798c76115a09bc38f02f104ce1a88647026604dc6e588f50d62378c3578c6b12020f5c4bd8131246a36aa357c7d506a21c3432386b11bc61abc5d388f51026536c1cf8daa8dc3204c642413782661c3c6e387b906a2204c3ea870d0c8e1ac46ef813717461b84633890107ae25ec09892351b4d1b863878dc70f721f54386870729b6369c3a99165093a16b4457850f300a174c97146b18f9a115a357c24507c2021c0df813102a6473c6d54137848a0f8404381bf0262054c8e78da6826727bc1a88b251ee2372c3dc8b3516721f4436a86470e0e0ab41e7837f18d638147e88de30b8e1b845d38a11225634d46798a29129e36ac1ba8131026e04cc4a186a30d5e1ac4b7a881d05d624bc26c84e30e391b861768b251436204c24186e119e636ac8e381312b064e546c14fd186a21f4422b4f718e360d4479ac9ef164a0bb40228a1b1aed381e3a48da89aef204c32389950d3619ac4fc4d359a6a1ee4aad8c589a6b31cc568c96329b63392508c38b2b1610dc481c12507a50d461a88df31e6a3f421e6c437163d0d464f78351079a1ecc1c18ad11c02240480887b7026228440af8dab1a6a1f4c91a8de32496240a69ac351079a24040af8dab0262473c6e54ad1879a0f3e3e89071070627bc38389011c0e0f5c80882ad14220f2c1e786b72d8920862c68ad088df1ec42e8846f0bf2128424e849900662b2435a8820879b0d4463587d5079a1c347008d77174e34d43ea870d13de556c6d5864b25924bbc9b384a10932052c69e8d829a6b0d4470087d50e1a35dc5d389ef1b963dc470087b70fb6253c69a8cf3145204c447b94391b56255c48f822d2c264de46f14d7786a227bc6bb8f7192de349a6bbcd771b96467ca0095311b5535de3db87db129e228c04383e10e0e34d46798a29245a04c413c82e3069e491411181be9a6b562c58ec1c103a2583c6f143cd86a231ac4f7896f055a0d444f787071a4e0f345d38b1d0d6e0dfcaad8dab0f62173c2378d83190753fc5514b1d86a20f345d3822d1b961ee4895894f12ae256447b891f119a50e4b0991a91b56378c209864b0ba22c7c67991b114510f3615689ef0e0e0f8458e8dcb079a5a548e58241306242642c581c4963b0f8415687d113de1c1c895894f12b2228c466848319e648b413c82db05be0d3c04184470826499c1e4983102fa1dde3bc877701c50d461a8870f0e3627bc4808b0b202228447b8964f008927ee2168d3486a335dc1a843cd855a1f444f78707030227ec0a7807f0369004e021912b129e23dc3dc85c3026a45b43a4894308d609740094351879a1c3c1a88cef18ce348c58e8ba3045a320c6e38fd5246604c409d886f1b4d3f5611688a3118e5c7258ec7d50e1a1c3c7ea8b1d1b8d3f568cf94012a62369a58ec7d50e1e44ac401894f12b204c445188cd245a09e43aa8753182e22348b243518e0e0dfc7ee962d0e36011437f870706fe0ab44f78351082610fc21e80e318e602143838b1d04f20b741b49582963b1e147f343518e0e0dfc1e6835118e50d560a58f1886a31c6c022964f0dfe1c1c1bf82ad13de0d447d984d31aea1e9c3d4877920d64aec0718183010a2c741aa82dd15ae54721aac9ef1fa90d461a88355278e1956895895710d21ee4b2782ad13de1c1c1169245069e0b740388081033a294c0b292ba86a30ab438d827906a20d563a48dc886a31ee48959507129e25344ab89591146461443488cd073648b43ca837114e22dc495d822d06aa46a409b8165248a182c0ce8351041619527eec70706fe58b438383e1055a1c6c022808705be09e48c5834f0dfe0dfc4f78fdd082610fc21e80e306d23f9caa18c689fcf44942234fdd8e0e0f84156871b008a021c16f964f06fe1f444f796891fab329cac143cd879a35de4f7896e879b0f3438787d507c235dc3868c67174610dcac58b1f0382377cb07955b1b8e369c96497c09aef0e2c38d89ef0e0e0ab4022837f0dfe) (q (ReplayFast.packedGroup 6 0x3ee1f882432ce1004e1ea815506a21c5470380fb06a21c3c38a82610e9231a45988b2d06e6470c7f08d83002634fc6e443d582aa0d4438a8749278e31cc7bc8da882ab25d407d815512ea0d4438a89631be22e9489489570f060f5448f8689045a34924b1c74906a106d69a9934c81f737fc1a840b784865bf40da80b7274209343f680fa86a304cca3083512b06479c6398209ab06360c05a87bb0fb6470caba895904f204c446694a3111a4fa20a2c145005a0822365c8150f9634022fac0870be90d4609994610d960d44325826112c62dbc6398d832b0632ec7f080b51b9637cc09881f503e6595c1068b1d2de12dbe099905f26ce500cb9b496386a2192c13089ef02be360cac1849d01ad1b2e1a882610e0e43921a8c3511b6516ae0f9968b1cf50d46099835128c232849e34351826651849e387bb06a244a44a7895911ee23342d583d59b06560c14583d48b57360cac193e9051622342578131069e17bc92286cb045a37ca1a8cdb313de098432385ab026625d41a88b6f17622e9c5cc896316cd0d464ba835119433de46394351826630c46598351194116ae2d592f8a1ff349c3858d2ca1cb190c6c185ad093a4e14872850ea1fb062c53985d51ed143d66e5870b1b9d42a640a90a8a1db5cfc5d350a9a5a2360a557c7c9164a2aba6d9d3b51b6517d60de90a92f19055613085f5010e0fac4f787071b06560c9c689b5070e05540a284cd24c9439e147815526e117d61f587b313de1c1c6c19583051617d49c689b50f561ea41c383890a9205540198327099a125c4a48486a1cb45a42ad50dd85e609da2d9ccb31b562e9c8dd8dca8b5716ac2d990baa1ab04cc659870b196d36963858da484a30d9c12850cd82625eea69fc7cf1a7d32ee0998cbaa19715fc2c098569a7f134c4f787072c8e578c24b849f006605ec69f50c59b7a179a85dd2dd2676481a2d9c5b309a64b7433292072512185285ac7b90f763272856c7b90f763282854c1bf023a06f263dc37318f5326e0998c9b0e2a325a65dc6cd0e96470c65d4a5b8c96057c06b84a109320a2c52d50a7865a288a55bc4d3156d422e845925903921e5c07150958cf24a4a848c7bb0f6e32ba83ad22d2a7a31e2835cce50ca23372833c9330e39418e338866f25314186abe96f2985f1eec6174c9f8f6e327a82fc7cf09a6173cbf59366a023405c14782872021412e33885d72cf6560281cc3eb2fcd407e3d5838918f9405e1d383af02b629da808c05f14ee0ea2803c21f043618526afc4d10cf535361f890ca993f1ee43dd8c9e84c3098402242e98b8a5572130c2610e321c6c8a44261808a09841e8871b0e321b540998e0519663534ac183091abe349c894895705d233cc8038ba7045a4044635828b2f5e04c4a9c5011a252255c48f96a702ee3612803d12912b223344a788a30bea31ac7fed53d1eaf466c13c81311e9f22346c142e9a2522564466894d11561eec20a8a7529ee5ca422382e923ea08bc8b04d5f876a0982663c7b1198d1a6687a86991e9e13c47ab4ce1b016494cb7c47318b6e3182130c1330faa098402287190e36357c6e58dab19661cc46939129129e256445988f7119a560c5328c6b0516487c67985558aaa46fa398c0450e361c640998cb31b5609846e58707102a3384ac1873106ce31ac23191bb04862e9a670c3f107ce2e9c8dd8c6a955f2cdc73a8aaf2fad258e2e194e684c3011438d87190f9e04cc3ea89ef0e0e560c6af8dab19661eec4b1828b0f66479c3988d272252253c4ac88b3119a09844098ffd070a5ebc09892351bc6175c31d97bd19c2544a7fecd271966487c67942618e361c640998cb32252255c48f8869174e36ac6a695f3045a193c34484f109ee47340ce82611bc5258e65987bb18d629946938ffd174e258ca6d8cf31e2f49fc6f14a6586e61eec89491c314ca256413c8131119a223478b4ffd902a34dc12689ad15613fb609d91ac9ef31eec1b98f789fcf12346c24fdd81ba565a7ebc5c710613f56aa983d29fa30494b824f718cd2038a270c4e125c6201a579c43f15e53cd6029805703e937ee55281f4849f093c33486e09bef0b8c1df82dc9bbb1f341e982a91a053716337863d20cd33866e28ce12ea5344e2ed8d128d3b199434e4dc58cde4c4a6d2cdaf2ab62eb26c5c45f0d36283c3504d75819a03842dd490180be24026a2c17d079134d60e7812e9a271f4cb834ced9e923f5c0cc9048990b2d0c0db4c118f9a10fc335880a966b2fdc3ad8d62962f170cb97499589322a8a4c5c759182125f69f180b703e119c62eb867084eb09d43a1497b8f6217443d6480388ae00ca21ac6330fde1eb2219c43d01c50586219843501c505360b0814c8dff156cae5855e88af412c2fb413780b6574a099c457026604dc3ea870d0e161c543ea86ff1b5e4b244bd46ff8e2a1c2c37f8bad2ab6200a37fd40120e204c49d1966e8bd71264019445782661c6402281370e0e3ecc3d382ad09a642646ba947313de5c2437f877920d62c5c07180812a3a14540858456879f1d2c6d9413782661c2c38a85eb100604cc38a85eb0e1604dc47a8dcf0faa1c344be8bad06a236bc1e78cf713de0e2c3e688132cb656644fc899492fb04cc38a85eb0e161f543868137010e25f46d787d51026525c4bd43cf879e44aa4bec5eb02661c5438583dd1b9d) (ReplayFast.packedGroup 6 0x22cc010806f04121acc90f87490bc60dea104c64704110dee6f98cf32f5e04c42f540778e961d2446e406f80ee2fe4037828b00ee1ecca59912912b223343a58b9306f64f3c6d0437b845a11341a7837a8457191c35742098d5e035485d407780de01dcac141278f4a407c2658a7680df560c00987bb0fae2564466894f114601bca59874b18aa54f48cd8279026222343a6406fa7a601bc00987bb0fae25644668957123e253c451874b1b06011411595a70412049c5b2422b8f626032104d5a7024e417c6354127a33604c4476406faf1e0082033c67915d100860aa958300425224104802100ce01cc1458013193e1f5c115894f11ee170c0378bab174a1a94bf1855516e501be104802100ce01cc1458013193e1f5c037822b129a22ac4a7916b02d60a2c009837d096612bc093900105a640521bec8f7237e04c4bd78cf10eae334a115d4411b5101be4a69185129e23dc64f8d11190234ac68b8d250d4a170cbf1860b1982193cbd7806f02622c5468e4067804208240338bc518e6004c3dd87d7129e228c6118da92c762e92033c02118e608240338c992ab62db2033c01300421f744ac88cd129e228c639820906e629847ab94c28043004c1158073193e1f5c4aa892d0042019c65880448253448416c4021845601cc094912912aa24b410487d500ce004c39480450e960084ac187d530761ca41cb801305160292010c4a500423f9c88040a5a10212bc05282b904b24272010c4a52202123469c80211ad908ae104874b0e9216ca094c20900ce004c115812916f605ac3998a99059a0b5c16982c117f20e5c184975506fa049e0c5818d274229ac093802d01ba1be21becfef1fee3fc4793832d25aa03bc43f889d30050dee257874c8457082403387d507ee1d245ca87331b29089665987551785019e0338154841f0cf4158406780ce525209cc0a901c504a63a48d9480cf4f1c094806700e604e2033c41f09c6019a09cc7492429019e3dd816b27a644a44a691850b86182c7e0857500ce2554496894f11ee004c3b28749293e12f4a8b837d06f6083c112822b045a47a44298139122a2c5432d420f82d644a44ab88690f7632a40ce8139041d107e10493b4841f218c8844129883e170c094874916ce55743538ba682531f541fb93d30026379c0b58013041e04a4802420facc2296c0c68a6b041e0b54b48441f8faa0fdc0098de727a60824009841f16f71d245ca441fa2522534455894f11461d248b58c571b5e336c1b9919b293e04c42e085c71b3a529c320841e953340540c68a7d1526083c7f18f670332416a399ca5b15265982094c18b031a4e845358af9024e00b4017812901ba037c37c85390ef61cca52dd66111b70634539820f19d908260aa8d4f0412004c46d91271532552c64f93eb14b62dec24e952a96f7192c3eb874b187244946914a99a24e236c6a795831a2e2a645bd864b0faa296c80d83f72cc144963549124a24f560c46d8d4f0412327c00987d712b223344a788a327d6296c7fe8c7291b7353c67f8d828ecb1aa43b288da9a9f1f546a783f704121f54c1d4cb18e9632c20e3c7551c0905360c5818d024e071a03bcfab02be01dc4da814d1b0544964a788a3129a46e48e0511d971e35b4af68d72996332cc6578cb10042327234ec8130d391e2e0af878a9f671c947d946af8f961aba4dcc42b1371145e7cd851680df3e6c0374f659eca598a242c7a70909207e271881ea227206cc05510b82124b7a608c81318213dfe0478f7e91cf174c4734d5b865a5fea3f2cd5b0e810f7e1ef87e490e702ac439510980c24eba4adc02f12b543963e29820a1bb045c8ad50b9866252d25a4c5d716911cde01d915c853b0d3cbe54205865a0a72050c205014112162428736903f13dcb3c4337866e207a566d5ab15992acead58ab280431ef4010505fa9f2318a530cd1114c22dea80dca7319912f166588759178908261048155a8c21d440aa420980e631cc00987dd12b223347f091c31b06560c104813104f22234a0248ed8c96223405a8279051a0a140f99075039a23b26f3c72521d109b6155836105b101ceac1828b0f6609b49bb83852f5e360c6f384b315da01cc3e487ac9e2f02b49e5426d84da560c1458d831bfe381e16984ae97631f3c3d48bb114ed37fe145938d070e36ca2a4c3290a920c9a6d9c4b3095e15261b08306829b1eac1d1814c84db560c6c1826d05161ecc2a4426dab06360c1458397002609b4840909d04b2029629f8309016a3f1401f953b0149351e02c84ac9a770ae4baa4549a71a15242594b898922123c5c4426d851609b415c83209a031fe43fd8d4699ef02c402e4cbb811a491a650c6770d9531a60ca9014976313543824b998f560536473814c96df3eac69d414d870e053432e8a76828b0fac53b8144965b57dc2874b1da17219dc5584a658496191cb7c811f03e1263667b870b19e516ce2d98c6a81f70a9c86e40b781f6193405b49638912263246ece051a4e2994635469f972a46fc5cc45eb974e349c6d585eb162a3c5a2f5c22d0d06066c327816b00de364458a8db686a301dc46e901b070e12842f5401380260d4438a813302ab1d24658401386a21c540aa80130f761f6c3a489570f06360cac18c731be2247c34480b52b9a3f82130c1d90d3d004e383826121ca004a1eac16b1469)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fa530c2fb0a5d27a64f4985493f32cd43ab875917c927a6bbb90fb09d643da372c7510eae363a30ec61d0dca36b24c0cd870ea638224b4ccd71a1e29d464b47e3a6b236d216fc28f27dd083e171820f05bd10764c0841c8ec31d14574873e8dcb12342488d868c3b123c2488d6885cf27a41738a7e8bdf29849468b5e8a633d7c2f78b948a471c245d945098a1211763a987511b0d0ea61d48ca887cf445c3a98757174d0ea638d8719174d0c8e3ab875119290c6e06682b084a7040c194423b89b6507c9bf80e104e906ee06e80cb06dd002640a86e503760f9c191800904a63d642178431156227e43b04009837600241219038828b19ec3f1400980120a2cac18323102a06ec1f3861d0752439c78e824d028a1aec4b487a5271a459c291845d04760c6c2974523806214c211dc815049a25a43e4845f08ba08ec1b2831b0592038c28787730a4525a635d8e75104f1dcc5b643a9864620541f387b300120a1c1459011303625a43d28827075125a66ac8b371cea45dc4b4482797da248c4134bed902a606c9cc8531900245dc2988ab092d31dcc298c5310a45187619183e712d21872596c4d322e125ae3e587732c8925a63e58b37086210bc6ac8ca10d961dccc2b461d80120a2c1f387cb1ab20c8c59b828722ee0a3c21881bb202200bc26585d9030e18744028a988e8f1334392976c8cdb1e943d5821f1f9914be29587448a471aec3a3451d8a6619b2284cd8f0eae3822249c4931b69133e38a870f1b4e48d46ef4487890e1d543a9875117d9121e7b187570eb22fba1d7cad715c61cfa0f3d7730eaa03ae3ac8e0880130f9c1d78009102a118c0f38a1880131ecc1f383af074e1e943d4838712d20c8c68e91f9037602147b783890f56456416a82bb06ca0d9c17f8c77166e39d4948896b099e43a4004852f0ce65a02004c013099215942718fcf0a46121c24b850927f6459400495590a3a30343ac8de48013425c85890371f76440c80791110666080407580088a4711dc2918b2c8a1f004423b85310b76143a596c011165931de2668c769a3b06ec1f383a712d20e1c1d78d1d05c60b64392912105620c840ad834b07122a64ac14d1d87ce0e9c3d2896906ca0c8c8ac838706ce0bfc1b68e7512d6560a5c1c7a50f5648da530c7550eb22e9a4b5c7a90f4a1dcca6a85850e8d1aae10f8616899f133c73a404d809a022402583ae83770f9c35581bb12d225ac1638d1c83771aac53082432d260b1c0dd4a618646404400e86ab14c22e0a68ec1ad0375345e24086189a2700bc6894c27983a1c5c6134ceb9f2633aa688c2e30de20b62634cfe318d23d9a675c6b519d533b62da84a5198133ae79d8f2f0065337e2ad937f0d31336601784aa9983296c0224a61ae8e29825c1c08906da06ea5b7d6e3306e1182355c6ab19822e0c5b784a499a7560c17e9258998320540b387b319821fc252dca5b19a613c42798f6699a73d8427a91189983191c2da804507ce4f825c3c58b29a92e0e325864d09492dfea16829f065a430a476d10122ae23b47b34599970e2dfc2cc8b82996327cc2fc4c9999322e842cb8b8c99532ecc38b8ba8993316542cd8b90990319242b04c7785aa0aec84c4bf9813614ac0a246158c2a01125e2c53101c52eae078807c96f735fc6c78db52cee37f25b9d0d923be3d225b6c5310e7d2ba61a382fe95331d043a1809b08e529860d683ae94b7440487d84f71ea5257e02c84aa925b44047b3915709e6137c88c492ba2da2e5a476c4f3256e446246ecf6725ae3f1244bc57d30691a6634c8e0e90ff15fc34d42539036094a3b3d4670ece43447a3486384b2356cb2948538f52121a30ac61521a51e2e2cd80448ecf433c2728f428abb025404d855c8cc30d043bd46159e9213a486c41798f9a05e22f5c92b0fb109863b5938926165b2c330895f04c10dee0a9837a80ef174403b84770c71107e25784b306765e4a148d27f0bd505561a58808804300840aa428998f21d5c63b40218042560a0acc8f7112d036631d80d88043107c3dd802100261d9c3ec894f12b2228c45988cd0f16360c32680b50dc64e540f98c73044609140e0815920462234a4c82890522104c42994a1272a090432680b503e6568c0e695fb211601cc943857d0afe1852429d3950446193405a81f312ae247c429887f016a004c9b7886329da51fa43fccdf304633aa431cddb304636ea429cd931b46584c66c81d11b351e2e09881511ac11d9e20f93f08ecb2c542db874d8262258a37cc7511a3d1a9e2e7973a8bd71f2c83145cb8ca64dd22d9c5c52381107e010841f23ce560a2aacccf19ba3394835901282b30564bdd878b11c512f62e391c0883f31cc3dd93d300261f644ac88cd129e228c909919b04f204c47a7958286fb0a24597437b848a191c0fa80af272a4cf485295b0814b1944c1240778ba236fc2e540738b3a230cb4b402180420552037c14b194d0086ac1837d051601cc010837b00de01dc14580130f761f5c4ac88cd129e22cc6c184af243e0d3c0528b732bae33aa052c28b095e0e5c8ac82d301490df600987bb0fae253c451837b18e625644668ffc86f701bc692806f1a6108262cd8bea80ef1f2c32392dd240e204c33290bb01be160494c869d0ece4562037d58300ee0a2c039874b27a644a44ac88cd12ae247c434894f11ee) (ReplayFast.packedGroup 6 0x4d8c0ef8f5a86a3066c0048b0b00421acc14587b306a2152c1d1815b02922784239805f2a260bd469d94328a970d441f5819b1616002401086b305160eb43d587a90712152c1b0836916921f2c336831d0e8a186c63e466d80da1fb44b58c472a4e423a2a5c19b05160eb43d487ab16161f2c3d9800900424f3c35987d506525d5405480af22420bc4597882701c619e433682dd0a960222336c6790f561f2c394854b8996185c3368d5919910d460cd8b0b0f66002401093cf0faa0d44395828b06120e5c64f87db129e256445988cd0a960e8c53e878505a20b4c15c8ced09c6334c7b3909d21024b5443d887d111e20d498f8d9f21664fb47e247858336002458580210d66056c0a4847305161ecc194975503ca02a40f581df05ea0bc450c805f0fe63ccc4138d010e7d152e0cd8b0b0f66002401093cf07d60d44359828b075a1eac3d483890316152c16882d306c20da43c286410fee038c29986730c651e1667684e300421e143f28745002214523c2c34f06120b9418e8cef18d25a0a2a5c19b16160fac14583ad0712062c3d487ab0f66002401093cf0d660ca4baa80a9015e0b9489082f1165e119441385bb01c607dc3fb854b05ba0224287896910e622b46778a750f0a43524b4d09d1fe6420480a8fe32182446488a8259065a010c08880f7012659223fbc6752d7d152e16b819b051600245858021065202a43d993cf075a5d5417883eb0712062c1b883510a951fd63b9873e8a970b9464f87db12ae247c4a69185129e242c47b88b307ce2304111968b144228dc8a587f50fee5f142a58c988fef1d44b6a87532d420ff420a8c908feb1fd4be28c99218a590c6ca47f58ea254cc8b6896886a3066c359828b06a2057c47147f38fe61fd43fb873f04422f12669d16510e622b490f8cd29ab31fb48474d438b6e359a677c7d522ca21cc4568fc919a71d4c86a454b8d12584c2a58d6e993337cc3ab8d7c8b3332642cc45178a2e06f20b8d1ef02e122963ff88a499772a6404c84732f7200ca480c7cd087a0aa41e54517a2860b620cdc19b0706145c1d3828720e21ecc65d937712021f3485f958b086e27847e84cbb8a2e560c2438b6d8f6660345b646558ea21952290c59b0a41066e4ba819a996f1f243b686b529ae112c7a092070cd61bf438284410e4a454c1a292ca8337145c00480210faa066c5b68486995f1f243b686b528363d04808870508fa51125b6c0090c9a2d1c5b64bd399661c3c6574b9797ee1d546d5498d931a1d443ac8bd296bb408c6d79122931b2f3c3aa8cf2915b43fc38a870f1a4521ce677898c8d3f1f243b693191ad25d444c345178d3e145a417c379082a20ba34fc48702cf204c0b3451780120f5c01083eb0faa145c34f85ef17b621cc3aa8cf31be6350c6594873979e303c6a18bc28d3f00241eb802107d61f5428b85ef17b61d4469c8759045a2f4ca7b8bc68a631edc3dd8caf0f6e1eec3a88cb68a2f1ecc0cd980d090d06d69bb815b029211cc1d283850f661f243b68d590902533c16086fa83370e14004938f036a066a147c6bb0f921db424094cf056e1bea0cdd5fb0336145c5ed8b9703b217bc4568d38836b06d4bd782cb051e0a1c0048385271e4ddc2f784870c9a56d466481cd148a11cc2978a41273a1dcc46088732115000e49181d100061eb20dad37702b60524239815f074a04c41c2938f00121ecc0da851717b62e5c0ec81df19a6278485687db129e255c4ac88f716ba21a448f88cd0a621a7c1169051248a1a0c3448f8520765f6c197820b0ad632ea298c413273a1124297822d0a61334e0048385271e06d428b813102be2f6c5cb81df03a24ddc0ad814908e60e940198d59231a0bf466982b90582104c6d08dbf099e1eec86a4dbf9f1e29446094da196be43b47c74b9782be04c41c293770f66102c207841305fa017c4f090ad0fb6253c4ac88f7119a11245ae822d0d3d2d763ac8c128a2f057c0988d27174e32cc6f98dab0f764d4caf992350c9e145c6f141b5870a4e3c004819b8ea236840ec81d103822f6c1c2965b251e056c0af813126ee1ecc5ae841319a62aa44f0819b172e3e741168fe9036a58525cbcb9f172e583c5cd419b8fba255c4ac8869119a36fc0cd822d1f39066e83d819b2c362f0a6dfcb932faa2e5a6d0cbdb070a102c209875116bb2d747d485ef0f0603225aec7dd12b223342238353181e29445ae4c05859a0ad48424bdb97b61d546d04bdb97b61d445ec4bd597aa2d841678c049b772ea465a8cf5059e37326d9c7570eb22faa6d7c2e503825f726d1c7570eb22f5a064c22d01912f763aa8bdc9b431d646934d9d9c0638326cdc1cf08e5133e26787e3246a37a43858de29b2744cc6c140fb8d7203ea6bfc02128d135a635a8741225e1bf26acd3771ab2017a55bc725156d356635a8d589ac31d645fd4d5ba8ee07ba5c0cb8118393566153918c97031d547044b7b96f6187487d49d79702275c5c24d4f9f5234e63ac8751182534c6b68836e9a575abc83f4d1daa1a1582654c729041d0c6eb6782d8809b083c7a6831b009931de0e886410bba14d431c4c43851636ca429c7ab10a530368e9806d2da607c25a3cb472b412fb604d847d20212e56a11868a88f700c4017847b092e1d841458073268e12ba5b6d011166b1aec857852e95d300e46214a7f8106)) (q (ReplayFast.packedGroup 6 0x1cc462b44d58cde5752240c2f70fc90fb62968f9720e60bd40198d5d26464d7c095979e87d724ec96b43d7866647ca1d5c21901c50e8e3ab875917810e260659600870f1a641c2c51300890e0e17a87e486fb47bc0b343059496158a17fc6ed12d909de13b87ac85bf0bfc182428f805200ac35f427784ee27ca145c43f08650a1e2c0857f101906d635a886482e3149c0714167a2aa4c020add25717c21db4bd141518eea1dcc07140d79f56057c06b84a109320df4019414980ce2ae2026c7c1009904e63e4921b2bbe202437d821f1abd049e7b38a8f1f8903ee40a842f2e49028e3a987511a11017e296863f150e18dc3d387f91f2d013692d95ec8013002465187bd197100263df87c11ba1000e05183ed00120e149bb80a30f66000cab68969051603ec02f97ae8007028c3e48009070a4ddc3d9812715da056c02680031b720a1c07d9582809b1ecc00480a30f920e14093937715da1eb40a4815f009a05c42f084811e6604e49c69685279e1fcc39297670a2904e6ac18009070a028c3d981b5051e4562093c0092f5e0a2c02695fb01463014612400981460fb4051800907061ecc16f83d72c9a2c2c0268fa720210026004804d02a2479c61283eb136a0b7c05186b50eda3d04a0d94cf09aa490c093838707122ec4b678a4500fe3442093c0a30f660eac79d8a448013049c026800912d24e341c3813912ea2b64808850f1886360a09cc15f024e26d44b4412785be049c33780a30f9e190482584d31aad049e05182df0f9e013400487b302ce04e41d1956d02be25a456c814902b6049c02f82a7156e4b0c3f983ad8c9a60ba09cc00901460b7c0b3804d0a0a25a414583ad0f520e1c1c48ad90cca049c62187f30e4a134c5c195df213219dc33c8779057204e419441278146049c1a84505809a25a4a34828b075a028c1a88f9317310b7e05182df07db0fb485e42df8146141450c804d05be1424a348bf92889143e051804d0eda32bc520938d0e8e1fca282c0a30f92013450c87b30a0a2c2c1c182ad0a1d14160b3804d00121412287c9530d6a309208cc8130eda4abc08c844b05e21b0202ac0550a910d463b687e906a24aba0b3c1670a1d142e3a88d6081471c44051441f94ce453a051c04d28d2028c2a5896905160d2605a8f5a81cb02ac2b040a38146152c32680090f661f2c072850b16160a2c6218f170d6602d425784b3083e0d24016803106c2175c033982f181a037ca65877b2d2e203c89d90068a17013461280e58a9601343d9980d024e079a051c54b0a7e013400487b3072e1d9c57c830916160a2c8f380b5095e37fcc0682d105a60ae4285875f213a42047b38fc525aa00fc072884701452be60268c250ecf152c3d9980d024e2db41eb8766824f00243268b470516479c78b80b5095e049c25947678012152c3d9980d009a2db41f5876695e71f345794a7d9e66158253bc645139e1aba50cc0090f66152cc0683eb07ae0134282c50b0ea214124b4c04d03cd1d9e2858bdd0eaa1d9a456c0c7011122066e691bf1b590c6e890831a8927124c6c748538b0e201a3f9c4a5008a16d45bd47858f4e1aec25485fa8b571d1439f877527b5152e2a592090a1d0d2640985aa82ab0ac41a481548ecf2f245ea8c148ebf14143848cf91a5e37e46e88cb9059e2eba360c66b088119b689891dd1011199666492251ab2061a302c4411a0514162828d288b5742ec96e866501be4a6a2a5c3ed0a1f0134284450b99fa2ecc6998cbd1baa0b3c6fe42ff85fe45dc06e80e10eea611440745059b7637d2267c4a10ff911ee1a283a78e821d0c35d853683371b04090caf91015029ea2285270d6a1f243b68725057a16f443285630fda4252026c19b014e00245858021009a51140908bed22e104860cd80a700122c2c010804d288a1ad43b68121057a2fb4a67412183360a2c0048b0b004201343598725008a029c1d389b50eda511435a87c906523c842d2805114ee11f438282c30ecd029e0cd800916160084026876d26121ad43e486b305161ecc0538a4108f6421415c832901662cbc090803288f7029c0cd800916160084026876d26121ad43e486b305161ecc39282d30582219419480b3176233aa053c19b00122c2c010804d288a1db495787c90d660a2c1a8908522e2160c3f4847d014e0ae419440a78eda4c2435a87c90f66029c1d180511b71029e3b692af075a2cbc3d580a70c0a19d45f0921b2f461fb431a4351a88a1ad43e4876d0e4a0b0443294cf09aa186c3af89790cde1fb45f097a30c6901360cd91e7009a1ecc0cd800916160084c06828b1e2e1acc05a84af09663d6c093c36105ea049c0ad805f148214ac23d9684824f19342d5883e809b066c585828b06a20e9c35989b502b65a4c1c384cf0a0a049c02644cf83362c2c3d9800900424f3c1458351074e1ea43599017104e26d40ad96a32d2604c41c387ab193e1414107804d010a143c39f877501c61fdc3ea84cf21d114160cd8b0b0f66002401093cf0faa0d4414583a70f521acc80b882706120e5c39484e30a0a4fdc15e82d51e92423483b90e325aa00e444097868a0b066c58587b3001200849e787d506a20a2c39483a70f521acc80b88270f56456419497550152448417885bb01c60b643fb850b0a0a214ca68800a86a300240cd8b0b00420a2c1a883852f5e) (q (ReplayFast.packedGroup 6 0x2534010851705561d443ac8bc7176219545fd85b318150aae3268f930d6a1c943e4876d210a160c1558aa5063732bc6808cd284d7021c0c8853f04d60c2405a8f4907d63ec2135c5430042152c135831b0a1f074402f431b8fba253c47b87510eb22f1c5d8850f0da2484a135c54b0a86008428b852d2ff20c6c2d5826704d6478482e45178fba253c47b88a30ea21d645e38bb115f6143c4c9839924250c6e04397e100be5fe434f93a1063644bc17c85168a973b848994543800601ba0cdc6412cf6150a07dc5af239101be07d806f0cc903ee676819b0e3201142a5801313de1c1c1da80fb19de59ba07dc8150f9203ec09c90852fea299415a88de99df1c546d24ced8a962af640a89b88a9701bcc16819a80df2af40cd80130e3227bc2a58045016a0d9ca518ff505e231ec24e9685082e14ac0374c7b816a528c3268ced2dd1152e55e819b0e320114009864d13de2054a588cef0a9608dc123845102a220222a5c64d00262054a589179076a1c544f7854b18f61184404880b06ca1db432780672cde43549ac90ed230e43d2677c3b51a5e33ba55ec2430336004c550819b0486004c4f783b507e22af26a1c06b154533ae121864d016a07c404b88151176567c218913508c633ac29283629a7703842938c1504e934be11b82470c9a20548bc94b1181a39d2680c1cd028607ba677d59f0e5e2af2292c6730a4933ae326883f03e2050c7e74c158a4e1604b0e4abd8c9a2054acf87f108be118c8bc9135067e10c463d8ceb182a00b40a187610a4e2af2675c81522f245fc6068a1699bf1ca466f4ca182ba58f2593c9870a0235a2576c9f308f1066e1da819a90a72c9c429454b810a32820cdc54b0c9a20540cd915f240652c43cf882115da33bc550c64d24062054a58915f0f3e20848bc9135016a4e540f8811f182a2a842304c159f9e3e5c402935e90432054215965b2b325654410880895db193440a94b12406305409f8aec982b3fd460a84ae95db193440a80b5272a07c408f8ceb13730d9c46b419b8a9619340cd824322a2091c11b881522f252c46118151181a26e44044947823e5b9a0cdc19b0a9634042188b2f0aca0db4227842b2ec2205432684430fe245e4a588ee51d16303433682bd05aa0b247628eb31c423a7c04883330072251c7398d2f032248f40ff81f91dc63a0c57693a09a5f4a446ad4d01902a235c2a5819b08565d8440a91792b0631ee215843118f602ac60689b898f7193463d883e99f35b9c82e419b8336152a550d4b11016202410c83411402474c318855e83372054230845f0c9a110cadc8aa105a60fc41b6836505a21fc4a588e971d5a38c440580391f8e019c0cd8e7e99df1934121915119db091c11b80b506ce528c7fa82f101c6149cb4296970b4e2ab4520955e92db25b49724cebadd2058c00d8548928b38b44a28e4699c304148e44cd394821d0417e803299731dc40b84caf829e58f2651c52d2cd53286055836d0b5e04320b8c7410e7e1e5c0b84c998c9a14b40e5863698f707c408f96e720ba474a634c11d2c21310e4be806d063e1d143a085872d9125ce9848cba8ccb1994388c367049624e49868d4b01b251344b9466584964c3488980d90cd219ac5978d4b289a1c44359454b876a121c1b389690eae0c8c3ee894f11ee1d446c1921304f21b442a5866497930544b6d454b8a962992300d2332c6e1802554cbc915513056133898e981b0544ba24c05850a0e0a5fcc4890da52fb6172925697c31d446304b5d96ba26325eecf5b171e02cc51e4bd58d4a23c25e9c3730d4a46f25e4c2fd156504e63b686b502712f1e3a88759177904a61f8808706ce0c846a68128978b02cc24f905c8b7f14b49f385e90f4e16fa5d9c5c718052ec63ac8751178d2ebe13c9213064525ae1ba8c7a8d9720544b586ca961f0e445874ba587162e3a219c81308652e6615686be886730443e68151100e5024334843286ff1f343b6837f055a1c940da4b8fa66a3f6445f4ac98d6a2b2244dc6b51f6504661f7811885330a6444d4b898e161c54b9b90d52a9a307a5c2c13317a52e0e1b38486967b25a459e4b7b810e43c25b6cb8f172612345c249d79712275a5aad3a319352d1e3b69206967b31ac59bc753189d2cbe1b683652ed2038a587c6bd231901de31e8076855f1ae415748278d76209a530c6bb14c112162c384848a5f1aec297406b8ba601aa05bc3f1016d2c2e2c68b0e95f3000c84446cb87e21b2a576c3f119412abe40a8aae95b3568c6fd4ab78f96371240dc81b19c128463e68a108a8724ec2a145bf8b7e426a547c1f5023e3f3a532c641295a457c9018799167929163d196808e2303fc9be871100323f3a50ccaef22a1112e3b6844a936b556c6b14985974a556c6d4497da7ce610c29b49758f62354a4b6c2f70bd21034b6d858716a925a63ab8fe4869b0d342304953aeb63cca49dc097013618da2d9c6a50b65240e02481ec90ff0e2c481840a90cb21fc35048478f9a0e2c3e7c4372812340c1a384088f830a948c647678b8e5cba3afc3e121d11d1e0eb8fd48e63192c00c815d00d91c46125864712f90abe1c682ae8d835a24bc583c88d67092c3238a6513091a6621687cd166d19de17e8aa2829326b40a446659a8635e22f0c671295a190428e8b4906c6152e17883208a1f2fec2db8c0a8a0b) (ReplayFast.packedGroup 6 0x143469e4d458f721edc6e14d31987208b45b24d2f827636aa68ec8c30abd3406244905c99df2c9452749878eda261a676cd1d0b69328e0118ac099071aec0e68473194e02bc7ad4425830a084c9b0936c87bf0e2c21283de98e3076c1924c4997a6152a4b9c38d12e5310e325815d290617e2602c36703cd2f4e0ae9810978b127c058905c97630e34152915527f260a2267c15d099d2e2606680ab0a5a107a5bdc49118912d760358aa3094605742fe4af9a57212a42fc4a6598ea1c246384a3b87164cd23e7c38b132a1f3a140d153050215824efc6bb229926561c58437266925ce14296fa92d719cc0714947855a553a47ac057052519162938274829f1914357412383021f4ca008143029e00cc09184cb0c3123b61c68f508f830e2c3e040e78b36039a475ca990e8a161c0e248dd85ea066a457c2f320b11a7e96486492f4d0e0e32581532afe5b6499e84a109321e9c2ea89f318860e0a33cc0af0e6119960e789728c433e4c3b881b48c0300d451145cb802e00ac255970a8b671d449f445ab887e3512040c0af051a0204250815d00b9152e4ca88d48a63191c12286a08a2f55dc2868aa88637193418d450d893614acb0e44bf8956257cb1e4497914622cc30043438c9a02c4a464159816a19349ca894703e1049e32680b12915009601285430042056409387b100d60d0c20c913f0b3a5a5cabb809b0a5a2a8c14286bd07051066035800325e24e54650814b1546329c1f6c2f509650d0eb12837a824f056405a8003004a19f42a180210faa273c09383f71dc244cc1f68239227e40741a143ed816a19349ca81f12dd2412408f8a9f28ee41dc7a4948f2001049e0ac80b5004a150c010864d048a32bc9ca81f1023e11cc1f685ad02321f5409343ed8b3a5a5c039852d18090d0e50d8c4705e23fd2093d2c1024d09b6001854a84d70a4c13392a482b300941e8800306860564012824501b10566012815702b2011438c80250ea223d43eb894f11ee145a0acc025048a12fa053c7a708e6073c543402582b202d43ea85430042000c0538719008a1c2c29f802507ee09ac30f852d20ba5a5c27d90d921be4dec9308bf084d705642a180210006029c38c804513de16cc2a180210006029c13586b5004a056405a8719008a1c544f7864d07da09e414696e92d1614c48c18003215a1f6c4a7826d114614321f6c7d50a86000c05383f70d9a41da012c159016a0c242a180210006029c38c804513de06440438025178a417424b89452266017c6cd83ec804b150c0108003014e1c64022962502b202d438a89ef0e0e09ac35a8d3f215a1f6c4a788a304da106425780250572421220cc0b504f20a1428692e527ce0d842d5426d98ae31946de934a804b021c05a84b3095e09b45bd82f50b565a5cb4285a7004a125c24f84188b5702d4293852b154a311c6578419ad3a00ca135c7152cde282c86a41598a8600843ea8003014e2e2435a815907ee1c6402289ef0e0e1934135849d01f634c420c85ab1972072421d9445245e14ac51d45ab8b56008220cc49d15f20b8c153808111a90aae295803284d7000c1a181598a86008400180a70e3201145c48d3f0556150c0108003014e1a7c5c440a784d6150c20c80b50faa0fdc01081590a5a4174b4b86210b96029a310c52d073e188457b805f2ff21fe40e782f51975172e28390e88b6701ac326849d115e5eec1aa815d09660bd44f9415984d6150c20c95a7016a008432687d502b2029c3d885b30d6a51141f7876d0f9214ac3989309006627cc0a5918e8b671f542a1826b02b2152e1fb983a814f569c05a83f70c9a60ec87494450a4e14ac05396e92abe53142ce40a7a88a14ac29387c90eda02d432684af1e2e0af462381b50cf2029c0ad841ba90612aa0acc26b0a861064ad387d507ee00843268159093a5a14295841b06ab0a141468355194d05662a187d504d61064ad380b507ee00843268de708360a34b74968b02b214c617b92e50a5e289455941598a861f543ee894f1146106413583f7083609e43a885310a1a315c61b8c6102b230c2286c96b0735106e87484e3016a0c2429f850d20ee3ec47a4803f1a9110662a585430042106457783808833150c3ee8959119a255c48f826b0ea21d645ed8bb11a7217bc4ef89e3181608b48d4844d0d121a0c20c841b0b9516ae59a87b10d3e495c3e485cf27f2320a2a5c26b06871d443ac8bc70bde556c5fd426b8a86008432687d504d6054c8cf9625068602d409381f3288a03040ad43438c9a150c010826b2c4a27fc0a988e7233e0e042a587c90eda495ca22869f036a19dc1a18527154a58f21c0c7b10ba20e0429694ff150e4d7c0e784731f2e1ffc7aa454b84d658948cf80450ea21d645e38bb11a7219546058bd3180509ae2a180210c9a1f5413589ff0a9602d4093876d24ae51149848a4105e2149c56c8143029e00ca093c729024e60ec16582d1095d049e05a83090322049a2a5c26b008a06442a187d5004214fc2a5861f2fc214b42879445166a60ec39484dd222a44349bd88eb106e16ac165807f210212ac36891008b571a2c476925311b9152e3ee894f11ee1d4428bc759181658ac5fd426b8322138c043826b0a2e0c2405a9683059a381a28bc5430fba253c45980210a2e143c5ed8b5d1761143e326850f2a6e328a28bc5430fba)))) (q (q (ReplayFast.packedGroup 6 0x1d443aa89d913aa2fdc0018bb901062f0c0dc8c012b06464c3a8875501062f0c3dd8003027e27644ea8bf7177206e460082c30fb2253c47b8fdf026a04f427195830ea6305cbf08c090b8a16dcbf2955c85871c3c69f8c1683731eec3a88755239e170c09e81352aba1f6c8e1825d129e0a0c47b887b0bce11ac40e40838eaa1d440018bb917ee560c4ea89d9027e1f543a981330372303c9d187dd026204f409a894f129a255c48f808309c650046008adb0f72170c1bf8c172fca5cbc4a1898d06ee562421b88d130460bf42328aea81071d443aa8c0f2b0625942cd86890446020a0dcc3e10266560c3ea8245274604c49b4808387c243a40df81b93076020c161817d03021f4431042318b8a1d9209fc13f0ea21d540018bb9167a31cc62a8231132a0fbc2df8c2d185e317c89492350b8a253c098896284631d4409f800318aa31cc59e875517721b9c09880b51152317c91a87bb0f6e30b463390db0ea204fc0018c55167a31cc3738755177202d44548c5f0b8a04c49a9823118c634c4344878329d122a60e78cf88dcf1d4409f8003167a285462a8c730eaa2ee432680b5272a07cc111820d0dce31ec61c46e78eaa1d440018bb9186a28546398b3d29ee30b409987dd12ae256448f88cd089a1e1c3448c6308662e24118413f8ea226d46ff88a9027e22d4373496391ee242c4b185e6916b26541a4827923862dacaad8c9691531d243a88984827f22a4098813e91533f845aa89a6827f26d46ff80b50c9a0dd43a881f3038204fc13c839b2386467445482e512b21f740099257170904fe9ca82230c9a0e5c8a88a07095e22d4459834f12a2231c22687db1a1e1ed409f4dff8ea21d542f7955b17ed281e32680b5140e12ca4dac7530ea226d41f346e796e2556c66b45eb8f6e17ac3734d0f9872343caad8b789bf700c400e829281b75cdc06d4de981de4e9c01c922a963b02bc19245df8c82177a56dcc1d105a3002543d2631b3d299658e8de890b303341a097188227044c42c9210932f05444cb45958b2a011243cc0f324d5068e08e804b034621e2291c52328922ea2291c70b0a4521e60018162846721e4119477d8ada1df201ec835108200f2526c8110f8655049698808942f399c3f848bb816a41740e7852d1f2e4c243a187a70f521e6c3d082f1150e22ec56d8328941f2a848af9203048e08dc3cd81511f2d281e0f982e529e1177e0e8942a87e70dd43ee89a729860fcc4ac4319a466228490b8375096612bc172834f08020c640e082231aa9108620a8420839f073c2ef8a86928f143cac148dd86520c8405788dc925312bcc0a8ff4920728bc6b2984491771934b4b8a070c651dc63248f1887e709e446683f28ed31fb405495bb2f0910862108131246622844519217118e24a495e44218c9a02d49ca81f3044610823a6ca4b024e01ca19bca4b2d2d0c0e7c987708463285462f81bd045631620dec5c52256253c47b890b237e1d348b6412f8f4e1ea409740db94ca31b205bc7d50266150c1fb400b87e208c40de80b706ca0db41f8824309c6036c15d800b016e138c15d82d506ca0db41f8824306ce162445d821f100a0cda0dec3f1048602dc27183030b1206f40159763149a1362181c3f106ca0db412180b709c62dcc06dc57f01b63d64c1a40b784860fc41b68365016e281c2bf80db1eb245142dd80872d5e285a06dc21f141e24e43b440b7816e0fc418189031e8a06f406d97629207021c0224337af4a2114c1880972ec6240c4a3430387e208c425880b71e920aec005c2c7001508c640288ba837b090c1f885891bf502de6ff83f121be06441f882431c0e380c03e883910ee110c19b823103f220d4420883311b206f403883671c1a0c0c2ff80b69c1b01c41f88e0d016f036c05b4e0d8c22435c03893c11f725b0c81a433787e2090c6ff904503220fc41218e071c0601f441a88411c1a4f0419b8e0f0b1a211404a8f829c1f090c1f8904e866f06441f882431c0e380c03e8835108238349e0833720863e0c2c4809510890cde0c8807d1066236412183f108da0cdc9d2903d057a413205bc18f258a006405b4e0d87e2090c82341bd84860fc40de477d8efa1682703c07104860fc4b574e0381da03c482341bd80e206f26ffc09b0b0a21141f8821f117501be65e806f196537eeb5788449207068c97581a312051da604b80d5142e16ea2bcc38b213e25ba19cc3390af21da49904df98216157a6f4c7cb29a9352e323824b1a964e6c0f848f9827623e46f3c8a311ee0e743ca956285db2c9460882ed01c522b600b88ac896b0cb425a4a9f83ea07c408f8a9e80ab016c02a4ddb8a860082564c7b129fe2b226e8c75719151bbe30786ee84cf099c001829292db10ac4b64dc5a6c61ea49f34dc387e24e426dfd15309be598c2ad4dbb82a6091498b4db9819a032c2204daf8dd64f7a6d2c403072923be30893a090b703dc8ec88ef061214fc024460788064ec2007c85b11b2181c2ba800f1e6d36861788326836b1db40da4d4d83ea35340f94cd98032336229bcf330a6d366eb4594c49ad34e7c9ef8806841308242ca8597182508261048bee96bb19245ae4d6197b2587c6074d5f8ea2335a382c93f0e093566016801905252d46097847885cf0b9c5a84d5785660c926a9c67b100d353610697ee9a93167478b8cec8a1b) (q (ReplayFast.packedGroup 6 0x56ac101470b931637ba31dca251a09069e1fb81a68327000c4ea411ba4665e8200ac5230262000c06d813b002a18ec2844015802a148c00180db02761f8c84981310c964d9c32181930236067686a87151709046e32593670006036c1b985230c8604cc64f87070fb625344ab88ab10d20ee40ce829500e2046c44883f68c871c2c38a864321a91c2e3858b8502d6371a385c70b0e1e2e14321c16b21e9064e09885230006036c09d87e30266266c3258015032601c4798419382664d9c64f8523033a21ac50240158a46000c06d813b0fc6424c38681310446064c0cc80150c8604cc3259367133640049bc88170006148c05b8b851bde371c6ef958503dd266e3258d5a902f192c9b396572b62581440b46438446190a40bcf2720020afc56e464383ce4e54284401593de190c9b38f69133612843d187a713e6205c09982a51b3a2b74608801495bb3c9c7f884ff0db6402a40bc643000643f47939001102e2b723f1c7e3270236c231dc70d2f7618ec3f18db1004a1c3c6d345238a462eb45d187151b3924ae4958b92949b173cbf5447ba32211ec5264ae7a45a5e8256dc7511a352596215944d12ca2022559c0cf01aa1dcc532425b8656096c9e14a9f839a14bc899847315661fec3a043f780060fda539ca7316e12a0e3c78a7782661f62539c75116e929ae066843d08663772138d3670fda09c250fc64b0ba250349ae81d1143e11dcaf4942b2be1287e9b78946942b50448cd49fb8ede311243cc1fd10f1109e84f842693d71ee4a87412b82563692212c2110849277e35a89de8f831af43e040d78c96035a42fc0df10bd27861008f3c8a4b18fc29248ed87c223b2004cc9f001127560a78c748c0f085c303476f8ede5eca33bc0990ced26d62718b949313362c231498584b22dfa496c4e312590c16b858304914b1e84452497b8bb2345a4b2c24b1615237e40a88de92c71bcc53b485f81c2432a342c85f26cd12d601c868509692506a0e97a0916b23dc4858230915322a463247cf90221f0c3e748a98ea2318a44dc76d148121ee8b980ff20b9200e2e78c488ecb44cc3cd81708e6b1f2cbbf46e7aeb6278234bc97b15e243e41ca4179856259a206cc17901b10fa67188eff09d23be20bcc17907d1197e09980db0c76197c6ce466396c22efc09d8bfc8cbf04ec291463b826636c21f4c3e90492198ca7a86e71026203480687a3150608344c481511afd0fa64c48663102618ec34b88130cbe0fa234bcb430d2d1b9e12580d88d5b038c525808513d5188666189408ab316245c34517ad6a2d92286cb630ea62d9a053c0a7086514162bc854289172ddc535846088cb10a42304427884e10221ecc7f10f3e10221bbc06b100504865358120829b29ccb02814c8587000c61841bda8462a7a0dcc22f0e6a1a220a7c1b918d6053c62d805f18ae44ac4a788f72a42314c639916d0a5a1224b428bc6837331ac0a78c5b00be315c895894f11ee54846298c610eb206f45de414f98d606e46328a1f0eae053c62941b9858631ac639805f18ae1d5c6298c6f2a4a253c48588f72fc21414244875903722ef2161cc6b05861c1c0098b2d2a090b0e02f8c6b0eae1f74629894f11ee31cc16184890d0e1412161cc7300be315c63587dd12ae247c4a788f70eae314c161956109221704af38504858731cc635875718a6009444d8044837308c405a905d18c1017e635896900be0e7a053c5b12391017e02f83770f9a0b0a02fc05f129e1f7489481331861017e62b805f18c223dc48582310371017e40a8c3b00be30c401091290a1e5fe44a783d9186d017e4098c5718ca287c09987dd18e65f84296805f18b6072cc1180ab01620544053873e8587204c63282c318b6204463a92c908ca54146354465902231d44098c65102a30ec8cf8b67045a1f744ab891f0d06193c344858f143e29442328c730b9e53fc28681832efd11962098c3b143e30c401084150a2e30da1bbc02518d50b0e40a8c3b0fda0b0c111822d16ce054c0f781c12c1e4de463042c3943e12e463085d129fe0b0c3fc8c73014e3e5a161d35f18e506e65e38c6a8107020c09f8751058606e41bb8465000630b435693a288cb06e4887808286ef06e4161813f0ea22b9c4fd8c9683731d440dc800318aa04fc04182c308ca04cc6c887b90e9236a44ca8cd706ea471409887d9129e22cc451848b245906e63a8813f01060b0c001846502661d240dc87dd02620ddc4a78c391a4a345445989950f7232fca0e848b84f2281a1bbc751027e020c161800308ca04cc3a4837718b237244ca83f319b90dde3a8813f01060b0c001846502661ee43ec894f11ee122c63980b5037a0dda245c751027e020c1618465026204cc3dc87d9129e23dc8b684890e921d4432680b5037a608c1f993952d0a07cc12280c11be2375c674855929a5119664b8c9d239e44ac09880b530464e541228caa83734e8c0dc42c38586020c3a88003076202d401087bb0fb6253c47b890b08ca3154118837688cb1eec3ed8959119a253c45988a3016a0ec40108fe123861b8c0988279140e3d6c65f437798b2317c680916c8587020c09f83f119d506e6bea8c5881071d543a8800317722fdcac189d513b2020c5e187bb03723004161896522521c6c4a78fdf242623dc09e81352fc230242e285b72aba122c12e94a88587) (ReplayFast.packedGroup 6 0x247c4ac88cd05d60c8c47b88b311460dcca9e8279243e332c14c8ccc8647376c39580250eb22fac5e08bcb0f7629d40dc89352e510bae1308003004a1f744ac88cd129e23dc3ac800917822f945da82eb17cd00260128ddb0faa0fbc0048b3d062f00946ed8baf05ee22fc7ad8b8f28160d3c07e80af072620ac4cb84132ce90bae1b98299932645b2147c1c10a3637120dcc8b3082a5ca4891875103720a64223426f8c82237479a819a84c31d5c6ed802504a6007c3ea919322ca150c01280030ea2359c686832312d20dcc3dd8751004a484c3ec82790d8e253c4ac88b31286233490f8cd50b8a49fc6bc4253804a121a0c3c4cf18ee074433b8a3d081d060e50f87fc82cf1934b0e856301620aaa08dc517246629ca05dc11b115101ce23a956e80d3007c01387b10de6059c034812b0c96467c1da818300e651dc05d8d4d0e6202d418e878524ae2adc5b040bb80e6467c379864b02ce0ed4ad087b1004e01a409587cb0006173c0ae814b03be2cb405d82f5064d01ce8cf86f30c96059c1da95a10f62009c034812b0f96000c2e78c4314ae061c0a58b2d01760fb40394187a33e192c37982528307467c379864b02ce0ed4ad087b1004e01a409585cf0306061c6218a57028e00cc0a5825399925a1c39a418782ce0ed48cf87b1004e01a409586f30006173c12981870bf1094e0ae814b03be060459641878306059c3d8802700d21f2c001801f0e620c5a0c1d19f0de6192c0b383b52b421ec4013806902561f2c2e784af29fe4554551412b80061b9a034c3b502ce0bdc37987cb003e173c3d880690c920d2429791552ace27fc551406982ce0bdc1cf806926c610343d4938a80d3059c93f8147003e1bcc2da862307de1c343948027233e0fdc32595a1073e000c18494770392060c3d4812b12fa4cdc9f38bc908ee1fe430d80a900d1060e0b3919f0de6192cad085cf0f62320ca89416782ce204432592d1003e43920b3c02728d242a4010401f82ce58cc25084992592173cbc7965702960e7c00f880300e60a142f04181a4920ca20b3c6f3233e4b2401385cf0f62059c010864b2cae5684401814b0fe24c240a387f90ce2061c39a416782ce4b2428441679022585a0a3c03100e71af4039401f804e025c04c809b1b8a2a6400f87f90e69037604c8b6080e70bd45b04055988e0ca2013c14700e6173c32595670f621f4c02a91550be6009c1be90ab051e2352013c073051a173c3d887d300e6455406e8167004e350a0b3c0dd25a2192402a8167198e5dd44ff869500064bc20b3c05502ce06044e385cf0f621bd4af04181a0aa271c2c487b1286e136a0b3c9c7030201cc02a85f30fa6173c3d888250996059a039d19f00e6051e2f9978e80e7192c2e780730bed02ce16983ca80e701542f987d30b9e1ec4a0580730166006c00e805106521524ab986bf03061bd426b83d306d20582059c0550be61f4c2e787b12156051c059826f173102ce0a3807304a602cc0c1826100aa42ac2f986bf0b9e1ec437493891982225c16e426180e6015485581470d7245320c1c07328bd051e02a80730fa61ec44bd40b3a81601543e985cf0c32428c23a96c117c642aa039d40b00aa1f4c2e787b1030658cc02c91ef095200cc9fc84b280ab17cc039838b071a0e3c02a8d830c925c2c059803308fa5a12039c0dd00aa01cc1c7838d07161ea42f985cf0c925c2c05980332dbe35542948b4280ab01541c6838f028e0254019849b01b9051e039838b0be6173c0a3866704c24aca0a3c38d071e17cc6c185cf259219244ff837680ab0e341c585f300a901ce2f9838b071a01cc06e80b38b9e02cc32e80570a9103762f98d8280e70e7c1c7838d071617cc2e780dd0ed64e2413086950d2240a48518475078a0ef40f28a5300e61524a0782c914bd037606e8a53281e116c9f540dd8f621fb48af87ed071a00ac0a38459071617cc43782eb03ca259c06e818504223f0c6ab83c885d71fb41c6802b028e11641c585f30b9e0bac5aa842503b6259e12a97ef019a2be2437c7ed071a00ac0a3838b0be6173c4b34459871e0e3422c93eb10de00ca4b3c54903ca076c1758b5490df0e3401587ed10061f4c437849b12cd21be3f692ee8be7173c001886f071a0e3c5868b630be6026c461803308fa271ca1445f390de1ea41c6838f161a2d8c2e787b10e8a02640198b650be611d43f890290f521fe439f4b65a33e2d8c437838f00062c342e794288557026c1554b6382ba2c325b0c7412eb21d12586cb0d10de0e2c398c017073e02bc39895690ed236845a44b55ad0e5a34ace4b43871e0e2cb72968d23a5094ea11825301112c36437838d0f521ec4baf8d51161a12649b54b0d90de0e34658886f071a0e3c01987a90fa6173c46184750e7e4d9c3f687e70c320ef43b6983a90df2c344374b2dab4e00ca586d0ab0d7a1aec0a58b0d02ba00cc1e893ea961b1f4c0a583670b9e1ec4a07815d08f12c2e0a8880e95f33f0c1924a5f93de026c04c8097161a297c87048af915e560a559c81506da564a532cab30f962ae4532877500cd2b762dd858114c9262e11b84609183395c3f848919316230457890f91121262e2e7898b18f9266e3a987571965224644894209317176c017801915f123062e7936b0c325e6430b489180320074b568186902f07b49d088c08407))) (q (ReplayFast.packedGroup 6 0x2a7404780930e2a1f644a788b3121608bc2ef8a8d11c218a454285c700d22a22119c003135108be4fb913714b102fe05f8a328257000c50140bf8eae291a05cc22f04c24ef405f80b9000648243e1881102562c04506839f15be23e41fa89988257260c001812b060e2044095920913060e7c18b826307ea08ca18bc9c30eb62afa183c9a90eb627f2119c97f13061d6c4c8412d8276573a05cc0b90256560c28780f981f226f43a989e281f31d543ad8ad2817f04ac1dd40bd8aa24df205cc12b0f5e02e405f80bd0116023c04880030f86204409695bd060e0c5ca7a954127ba12141de8acb205e03e46dc8953038a40641e0853927764fcc29e902b0c3e174433f865b2b9e22a45218af5122a05a411943c19596023c04889490b9a40ac812867f152227441a98b2281f310fc07c43bd8e7619b207cc08b01c60ec404780911596409c51080f901fa0f041df8f28877726dc3aa8a9c86471d2454b4317825a04ac1838317011e02448164317ab7a20443e187af011e0234897866d0e7a1cec8c8821f1e5a28bcc29862d015619ec7ba8f810c1e542492e8f7c860f04b440887c302561ebc183866d0e7655048c890331e590c1e09683232b7a20443e187af060e18c410c93b1226614da183c08d012253d49ee821708820f8c7cc412d902204ac3d7812d062e078c3f8412d90221f0c3d78093011a02447cf8f7f0cda04b4a7a919110c246047aa412d811a024c0488f9f1efe0f549ce412b8f5e024c0468091077a0f141e5812b07763e7c7bf94f52a824f747e78607005a04b4bce8306877756f409583c5077a1ebc1dd8acb0f86260ca7a86070a6d0eee09583cb078a5344aa0412b87960f141de808f011a02440958219043e3dfc7bb94d1232104ae1e287c307960ef43d7808f011a02444c183c90b0a14ec4bb867b005e3ccc09596e51eee3deca6883bb23210f263e187af012602340488f9f1efe474c9d88861005a1eb41ee867b0c46000c40883c9131e1ce423d8b19152a284c57283e511f2267a1eec08d012602447cf80e10b1a1624bf88fbf1f6e2ca498a86d71f2a3ef41608fac8797260c1e283bd0f5e0f743e195bd2b7e14dc17b83cb08062b2a1e5c08b25ca0bdcb6d8acb0b0e0f2a1eec3bd012602347dd43d587c63eb21e5c1c9188d0f163d78811288d0ef63d78811288e0ef44088003016a0f141cf83c987960f243ab8ac48793023c04983c911c10f2e3ab8abe87930f243ab89fc8793244445c91370eae29721e2c3bd1022000c047809314e22c145099137116e0e7c48788e115c90ef60458323015e02a41c683a3816a360a1c6d36305ee0e4c206843b132d0df600189f68647204419143338eae1d44569432383c64ab218bc08f012640da175d02313d90a3e14789d885331d543ac8b38851f1d5459c4209841226a2131c13b26a90986a2e822f967e1d445ab42098eaa28720fcc7570eb2150c6ed818700121cac012826117be2f5c5e08beb14561eec3ec894f129a255c45988ab123e07e4117864f21de2fa43288be7233e2d6c1048b44845f1d64012826100122f7c5e08beb0f7608248b741f98f7626ec5158bd7179629d4b949023082a53dc417825f263e0ccc0fc8a51045e225491190dd0b2245ba130c1870c961ec400480251bb6150c3f893eb0372509c57890f904c60984022426384c616944ae8f5a84c70bdc94085e884c3376c01281870a864fac0dc864b08ae00240c38543004a01a46ed93eb0372509c87c8af1118611cc39f87450eba0b941308bd504c60a3c6688a7519250a3ea228dda84c71db468542619a0e333453a8c8a83731e9c2ea85d10ba6051c4be86790065061e3ab8009008a06e40c380251bb61d6438c826309221f743c885c5129e25643a88927116623343698279192a35e45f785df243e33520dcc757004a1d446b34187804a150c90040098a860024012920081af583c147911e8013098401280091ba2002401285431bb606e414c818727d6035c6478ddb004a0e0c3ab8c8d12962da206bc0250745002601280091b660c5c13082eb27420a640e680090a86376c0dc818727d600943ea838305ee035c1fb88a90eae35c45c685c702d655748e186a30d9209e43f28ffa862f002413080252f6d0bae3ab80090a8606e414c93eb04c200946ed875917d635ac1c182f726c62e34206837107a900262a181b90532376c175875703720a6413080250eb2073418b8be701ae312c8948a0b12b223340044317853207340e087570f76150c6ed81b9030e4fac01287590faa44acb07894f12b22fa445188cd0706035c626919b07de005418b42eba7d60bac17e854b0c9605745e984a10f5655fcada42eb881e0bac3d58bd285d7103c1c8854a830f4fac0c342998eae06e413080251bb61d6417582991ad62b0c6458be7199a0e0c20a8a5117150a666ed802503721d643a88bef19aa32546be8ad507060a62175c1b904c200946ed875913de1c5451583831ade335464a8d7d05330b3c5c841b984c200940dc87150eae35bc012871507ba359a0dcc75703710a2646e82f1015219d44b541b9800609846ed872b004a1d643ee894f129a255c4ac88ab123e23341758289115230ac6148c33037229d45f68c5085130bac1308299004a1f744a788f71912322c14486c522d90a6613080250fba253c4a688ab12ae) (q (ReplayFast.packedGroup 6 0x1f2421588150ef620348439606851f1d246f0426784125ff2131ca07235e2232130d65b039a1d32119c751045f1d54604422180061d4462f4209ac3201120eac13b1bcd064e3ca94e8825704ac18783131d8504ae74d830d1d3903e67d1829d061e41ba03ad3bf074a4aaa029c053017900f601e807481af250445440bf8ea2366205cc57f0755024e21481c908ca07bc0f888bd27da1032048c42b102a0c8a047c131140d023696880b52dd1022e0a888010441014605c8051129e0c1c028894f017244a41f680be80a3000c10483bd011e26541de808d04f208240478f5b0466014405c87d5011602442ef80af045e051c3ec83ef0e1a152c3f1409186920ef2047c8b30326023c048809305d627c2049c091011a09e411982091166228c1de80b9011644dc5318a27233604c41be80250372595a048c08d04f208cc1048051116602e453b87b9012244dc531806914d102461de8a030be62822046c051017203e40468261017e228c0498261012254f4104890b03a90246501953d1471023604980b902560984046802515c902360958261077a082417b88a30326110c05c87d5011a024405a80d71b760fdc7cc422f921602e43c687bb045d09861048995077904ae02880b901f303e445988a30326023c095409384c2024c047890b11c2178c10488a3077a0c5c13189952a7a28fa130c26101b2014445180b901ae03e607c8a7684c3036410488a3077a265406b42338466024c047890b11c2082445983bd07961d5c4fe843f158908ce2f18209077a0d241f2831684130824119875707a90826001805111660ef405c820904c226a44f189d9226e1c54a9289b30fb22ca43dd87b90d6a26bcab989c884c31d5450e827f1671082614c8051114602e44d4953d07362a0c4d7412b8256408c89b8260825727c4a9e8a2681f322cc451808f01221e3c200839b13e1035e05c81f90775014600180d700a2082206bc0f900a204ac48583bd0172000c1e888a900d2177c50480d7141907561de808f012601a42ef8a09259e283207cc00311660f2402883c101710146028839711660df402888b3226e1d4453c405180a20ccc07c4051866602e41cb812b11460ef4046809100a209e4a9e81d509461274135826707da16940998fa1059a3e620eac12b1146014413c83a102620e6c3ca83330ffa0752035c527182a1cfa028c12b0c920ef419988a300d6128c8dc80510a5a0756485808f01260752028c6491146128c8dc890b011e024c64080510ffa07561e287590c522732035c12b00d6022c09580b90c920ccc45991371216249c1de872b011e024c046828f0f261e541b9829505fa27cc1578f1907da122424e813303aa0f747b683990da63e347b989d9160a1cec20287550c563e4419c8f8a87bb192404583bd052a0bf478c808f01260f742a98fcb07324082157c08b077a0a5417e8402852b0dcc3c982af01160fb414a8403829600ca1f6c40301710abe1b987930c9202e404582af07da154c78c82950807009452343ed8126024483483991fa50abe04680911f0e0e647b64295817204cc1de808b005a2c3c35e82af19a60a54594875d0bd50a3e199812b077a022c1f689f30f8202e4012828e87db04ac451839d02624ae21eec08b077a0bf40e680328667064c4ac88cd11460ef404582f7066614bc5ee83bd032609e41d0839b02620dc499a84130892088c9ca4333877a177c0c9812b12b2233445183bd066609e45c787ab06e21ea41ce84811bb10cce451890b07361e5419983c5811e024c3148b04825722cc1de83c504660f7455f812b14c616fc1f68ae4825744dc09543ed87ba0f1455f823312b2233456f812b1216228c047809307da09e4a70839a87bb0f141198959119a242c1de80b9011e024c046809111c2100c21283dd160a000c18b82f7004a04cc05a8ff51f420b4c7cc43dd84f2116400183dc88b30ef42df852d1166228c49380b9072e0e6c1be80250f265a140998bf8884b024c047890b11c222cc21283bc887f44dc2ef8a5c8807024c047890b11c222cc1de8403084b2b142ef8a5d226e000c4fe44038126023c48588e107ca2c141f6800304c50fb61de80b903260e5c18b8ba500490f9645983bd0172024c046852d0b7e000c1be8025016a12bc0998fbd05a63eb21eec0b914260f063a8814e84670a3c1e0828f0eb226f41198093011e242c47089cd11660ef489b850f13650f163ab83c507ab1d6c4ec43cb877a2c142ef83c980060df21e2c3c50006284a1e2cae50126023c48588e111660ef41cb8b050bbe0df21e0c75913850ef61de874b169a1d441ded5191661098600189ec845f023c0498629147d064e05c822f04c2150c0c99129148d098605c8307032708bc4a788b304c2064a1ddca472a7a284a1bed1d714250c5e48588b3011e024c131837d226e0c5a1bec90b1166298c89b8262832702e43ea8b390a0a29e489b8192862f23845364263811e024c1314261929e22cc11780b904c2150c18b8749102a000c0458b31142644dc538842b064725b417b840d03c60f6218bc0b90a861d544ec4263940623845064261845e1d444a788b30006284c89b857914e108be54e8263062e253c4598261153a000c117899506450c5e05c8261060f04cc3ee426186fa2a7413082638eaa26da130c397152a02e451687bb0042) (ReplayFast.packedGroup 6 0x1a04111864f0496202a0c0cdd7116a573a074c1d3076a150c0058815000603a408680130302088c121824703ba581c0c6880b134a193c6b2806928ea2c6c0f18d051fe9078e4548dd71af62e7c6f88fed2b9d063600581d301d20ed408681810486000c11180130a861f5440a818c83bb0ed40e980e9021a060412180030446004c2a1800b0faa2054097818d8f321f2c3ee9133129a255c8c2891f049a06340378ba71bc657b46e5418d96564474648418181d22054879412f90161634404410d80162054086920308c22a841b18773104e2024452880c821b20541cf81d3076a002c0018243048e0434101815118f620244069607104e2292086c815265d03a618483b5102a110c215810d0486091c9ec8451025e503c558815114ca15940c68b7703d2077485b900120623c8c87580e900c6080419882ea825f043422888151dc2364a086c42b0826074c1da8543001620540019203021a060405a812f031a004c0f189ad21221f644a78267092e5e220f1d0b50fb6253c4858267092e5e842aa8cf0831b033c3f881510f321e6c201412f830202bc05a9203021a033c1da800b102a078c0f583a302a229941928dc3031a5c0c0978403ae2e201a1d1c3a303010c960a3840483c331e461a8ce519ae2dc43dd94da8303480c08680cf085610bc0f081ed08060d9c1928329030247ac02b8405904e00ca201d203021a033c005842b0496192c326842f102a3fac1b3939129460c9416582cd23d60e1c0a8861b0b125e6a0f0c00b0856092c1da81e106ce1934901842b085e20542318325065247ac5328dc30596205c1f3424b951e07c2086c81506c62ac423180a9021a0b2ca5641d38e22191c49c881503a6032c06f866b29622ae20e9c4870496002c40a81d308062034334826e880724e4217842b14ce1acc84180ab1ee1074e40a824b03a624e453390830cd2201455980e2876b0c1c4ab891f20da193c2168815221e0f6c4b7845f1eb24e4c1da43ef929e54441e2434d8e4a5762126d3c51be1074e1a0834c81eb1d546f94091a3de29f203bd22d238631e2005c1d32b0603d433781d30026000c00583ef12de150c85a87d7129e228c33a8673165e1904327809101b2205403b846108c62ac4bc28131017652b485a80a90596244c08640778006002c1f780f5044619bc0e9801312de150c85a87d712ae247c4a788f71146193c04880d900ee093434188a92b9e02ec09d8b9e849b088c00987d7129e228c3fe81312a0202ea03bc8150ce6000c1f78247156219d4111896f165e19bc32780d909120934257840320ca01da201c683125622a454095ce849b190412694b11011093614682851aba190433a86731aca24a49ad8c710c71002e07a88150016235a0e9c64101ea19d4339824d03a6100640a920329620544558880883a703d40e9848687df190450c426f88c2117cbae8844818303040f781312a16099e6278753029d093607a8815048e000c1b68461100a1904337809101b20e7ca23879b0e7e1d04060967f22ee0934b1a41d38c8219d4339866f01b22054133852d0fe21dd44028ff901c6564c0558df881eb20540e980f503a60fbc2008487048e032c7cd836301520604137440187de3e6c40a8ab1157220343d187f702a10fbe2998a452fe90dae59e91c3133632420e9c0912b06360c40a863f22be24ec3ce87990a4a202ca6a8ab106d624a2048c0912b06024440a81d304ce121a0e9c1d3085656ac40a8773108a564c0a841d38cea074ca944091885656ac1f7809100250fbe215881506ce118411195ab12de150c06c84d51a6e000c85a87d7129e228c200880d0c9e1d8c1f74401885620541b384611a6e56ac4b7862f09aa0364001840126ba150c85a87d7129e228c111864f07dd100626a88150c7a3c6c3ff896487df54044548b9f2b9e58ec65541b58f9206d21f6c13d1fc10f96aae846b007601ec419833904ba470a1eed68b24f50f563de8b1687972b9c45443c99b8e1d446e743c5978e2ee43aa814e877b0ab4aa2812525750c8e211888706450eee2ec847d12e10ed64df89d280a3014446843ab80a2216a1d2c0512fc90e66028851e872f014485c437d80a218221adc051126d0d2602893f4818b0144062433980a22072199c05110990c8e0288850862f014490e430d80a24762175c05106b50abe3ac8546853b191c06c93cf296204a43cd88070e8219a44814267a6724652130cc3f091e2dea104c75113065f1205fc0bf04c208246f64035806a429a130c26104ce2c444b742678a86378a130d7c504c2099a14ccdd70eb2301a133c00318c2378c6738d1f04a2009409983f284c30944be28de3004a26540bb425198161d646f141778e9637aa05fc233017e099a09cc8130f9a10dc4ca952310fe5024334980e825303340678a4e817f011405f82210ea2346c09c812904a236dc0348d99274604c49ca822302ee32944ca828e84a304a4583912b129e256445188cd0dc6329421b89952b120e2cac588af05de0982094cce5025204e63a98d72825310841f98133194902fe110829904a20114157829d221e205409c977d04f232940948b9b1ef20ed405f41398e0e004c38a870f0272377a128c299044225d48878b090a8602fc568825117350abe672829da21e150a14cc42b2b5602442bc8543051d0a563d2983f0cae))))) (q (q (q (ReplayFast.packedGroup 6 0x33ea08ccadb1a3d01b6026800301b2204c0f0822b02323044101806d0242078c3cf8239027204a40c4843d01c619a44038587066e360a0c4c0030456191c35782031822204c0268809025e202c6818ddd068e19841a58189064224a4360802f1fd60b2c166851884731e7c6088647102603641278847220e10f41a58a6b1dc21d1cb1341e383c2000c11581190406204c6c941219822191c40980d930562c943618139149d01b60f0811902661f5403680448233002c02681e1000608ac09088130c8e03e43f881190faa268432380f90d5e078c11c87751aed08e640986470fe21e6c40393370cd60a720f1c8130c8e1fc43cd82390492054499b829c8243204c32380f90fe2002c08c87d50e1a078c12183f70a4604843218e728487191c40980d9048a093c26280e10eea0bc41d3406d8486000c0f084e30c8e036409c806d048d04e64f3813880db336425296e7016a01b2123c64703c2000c11580d9182204a417686af09c6191c40987d50e52000c115800b009a35a4370892d13d2442c0de424387c2000c11584e321d2304440980d90e5260ac8d58cee8457191c86391508407265460880d9025210ca0f6c8b3115623340ee41e183c2258c24341e393de08aa0f0c203046e078c001814f001607b41298cf3183632cc69381e12425078e0058003029e07b407c87071e9621cc129819d1836078c693420383da094c0f680f90406000c24383c5046e273c9e7955b1b961e7c3cd85ef239e596c122813106364c5c0558150846f020c2434203972e07b401289f883db204c06c8307129e23dc48581ed13ce548cac5864f0382080c3aa82370c4a46842e28d94846f07b44f3958b1026548c32780d9060e253c47b890b0382080c3aa82508407080c05f8bf517fe5294604420397e618920f6c003060e253c48588a31822191c40980d9090e560c1e2898d139e10cc91980cd019e09242d880ab02622c8434e841f03da193c041851b0382189c12841eb845e09420f4cc39185a29d461a41e3a38607861888a7483bb29d42f683d72e51074e8c288ab06e612f40b583b90dbe18320b2c8a12a7903e60058020809b0134409879901af191c3f8404d8f9a1f243e587b5009a002c010818701f2573cac387db129e25344ab88a3121622ac8c2891f02ca325c6d38d91233654f402181d301ae366432895ed2c2648ec25e85c71062044c36f972883a7013407c87cd030e36ac0c387531ac5059602680f90f9a061c0018c5481f31f340268187000603e40b28b37009a1f340c3816501f21d4c00587b50f921f6c4a688ab129e228c3e687cb192236046bd8ac71ada34241f6919b0b8620b4a9e813503ba35cc4918ccf14ea074cbf141dd897a19448e883a482cb01340b2818d8006053a0b2c04d0f9a061c0c6804d0f6a1f6c4a688ab129e228c9d1813d0f9a061c07c81650f921f2c6e58de31c0232cc491953d19e629d41ea81d385365ca20c6c00b1a4d05962e287b50fb6253c47b890b0bce37cc3e5810d9b9636142a2911e81f31f3402681870f961ed407c810d0b8a1f6c4a7895711ee242c48f85e7091237cc0528dca821b1f34005802101ae378a07cc04d0f96020a045c5930a410136026808b01ae1f0ca34408b8f861422026c7c3009a1b9402687c3130101363e19469021a1f0c3e58d9701f21f246ce87cd0f6a1e840c68dfd16b232f46ea8e091bda0dcc3528651126224944e291bd009a4bb4486890709120114b8a851b2476182c39f81c102ca1ffc3b9877501f62a94045418d821a1f0c6da410d8f865bfc3e187cb27ae1f0c0f387c30ea237d43e187511bca03e43e187cd196a0434b098223272a04c447f410d916a246a07cc7c300064ca206bc7a10f463e5c3ff935e81a33e8c07c8f891f49032e8f088f51ed9024e06f8c0c8017205406b864d2962002c11b80d70c9a032c06880df157208640f7813100060ed42a18815012610c4086908f030342d41f787da821b355489982190f32202a06bc815001610c45c1898a8017035c005958281d307c494a81f4801703a432688150fe21e648bc81d30016060421595ab025e09bc123810c830303a432688150fe21e648bc80d703a60ed4005872f021a091c055824b1565043640a8a6502a230346a940e9890e035e0058815000603a406b810d073e10bc21581810f321e8440091330e7e480ca0a8ae30af60d8c017824701522dbc6e194ee8303035c086842b01d20ed440a885f031a26e40c0418d8c9a2a84123840083030ed440a80d7073e000c074810d0856217c21785430016480c46f80e3295a0d4413c90910fb607844a788a3245a2cf206bc0e903a60ed42a1800b102a060455e80d703ba078c42f842f2406038c0c694ac83c7004c2c78003050e202c327867b00d2521c0f141dd81ae060407481d3001610acad58abb15662b7206bc0e903a6002c40a80d708560a1c14a40d7876a074c55e800300261ed43eb894d230a22ac4a787cb030203a42c785430016205406b827906ce077420982872b2616ea0eec1dd19562e7cbd08a551b810776459916f20d60774b9392bc81af1f5c4a69185129e228c06b916f20d648b40eecc2d18be3164af6850c831b10bc42f91eb2ce62ac20c0c0e90b1e0ed42a181d3102a44cc3cc864d24062124410839f016a004c00587dd129e255c48f81810d12) (ReplayFast.packedGroup 6 0x1fe4041864100fe03e405192a70fe1028e036807f030e020c320808b0cde002c00190b50fb6253c4518957123e193cb1486830446028c17281e92a1604c4bc2810c819b0134036807f030e020c320808b0cde002c00190b50fb6253c4518957123e193cb1486830446028c6dc80cd01f2048440482e503d2030403b950b04ea04a613c81310ed1028e036807f0106022cb1486730cea190407c80a302424bf40a840a38132028c071412180da000c03f8187010619bc85a87db12ae247c4a788a30c9e022c32080f90d06088c0608742821b022c24340a385e2121a045c06d00fe061c04180f9009a14b434381cf2fc242443ed8957123e022c32786730146043439f87430f4e1ea43cd809908f202c45e285bd1f69043633986750eea038c6b280972fb9028e0c3852d0faa02ac43d8fb50912163c2d786810e1a573ca408dc0811714b4320893b26be617464c85dd0eea0544055887b1f6a2ab42d784be8107022c036807f030e002c041958718fe028c4d5408382421c1c045806d00fe061c001808301f204344a791290fb630b40ce8cb3193642843f4876f027e04c43268119816a2b62086c1210e0e022c036807f030e03e40058003021a23244a89129033a326c65288b50fd104360c3811902190486045806d00fe061c00580030fba253c4ac88cd021a028c08cc121194a266c45a8c908147349c08c88b50145048645988a302421b8c45a8c5e82430dac13c921f2f11043645181872b0e325c62a81290dc6358a045c7d500da002c03f80f90e56061c001808b0e0e3d2c848870d033a1f8cb9b887309c602fc3ed8a152386253c4a6895917b604f40f6408b8006002c036807f030e03e439583c5131a2f6c4d387dd06ea253c4a68959298622cc45588cd0086022c3dd8224811707741124083800601fc07c87750106022c243800300fe03e43ba8083011601b4070804d0c9a2904097834505f20b7c404880f0fd6193c09c810d1e96261c8be87070dde0e54a188d4f044651d2086c00300fe03e43ba8083011604bc17c81390ec2146c0268345101e193c40487eb05be2904326806d030e424408682ab0bb61eb4a188223029e04846a787911231053e03691a7053104e6026807f01f21dd4097834510121fac326806d0006020c04586a30f521ad439e81210dfe138c05f412f80da01fc0c3800301f21dd4041808b24ae1d0435181eb02431f54090819d0fc60ba4b9b4121830e42443ec83c5131a2534b9785c501a104363ea8019024e059c02287290476013c345408b81c24c2417883a71fea1674259805b2011020e03f80f90eea0384066806d1aea16f404182f1300d020e27180bf0b1e01fc07c804d164e01b46a7806d00fe061c8488003001601343ed916f129e193c32883c5131a2f6c06888a31166203c9d18227245a0dd42098bc306220ff203fc121060e253c48588f70faa000c041958907161044ac5965b132a0f343cb81c1090e19341e280d12ab617bc1f08483139608dc6de983b04a218a42f38a4b2be901760ed81d900ba01fc54d40838116002c1838959119a253c00180832b0e03440978d5f11461d440868c54825f0c1c4ac88cd129e228c0a78cdb021b48b41ff923281a303445fd87591b5503463a88fae8107022c3ea800301a227541e28121060e253c45a82212fc2020a068c08b060e253c45988a300da000c086827901a2353cbd0808f01750346001800b00da0484045810d04f219341838959119a253c9d1813101a202d445a84af272a2234097940b1b42353455281190b821492068c003001601b404593a30262556c08682790c9a0c1c4a788f70bde0f8409c84890bce05f404c80952ed6034479f417d860e253c47b84890bce17041f0808b024201340be8af3120206245528a7f01c506263b9864482fb0c1c4a788f7091216dc3cf87a91eaa14b411982508273048459a864d2e1634ec09c8a5300fe33da09cc64d2e160f845798901154a038c67081be825f04cca75410d860e253c45183cb060e253c451922d026626341cd80b50325022e183894f1146000c0458279167a48b4b77408b827201b40058121060e2564466804d0006022c2438b3d0eae1d4c08693a32ab6349c59d817702620f9c1a7954703c10436183894f121623dc00184872c522cf43ab8753028e556c59d8de307ce16dc4b0810d02460112045d6ef0e560c1c4ab891f129e242c47b88b31146000c2439629167a29bc9d1955b245a04c402183e703123614097832102ee0b941788d73257a4ccc2db84130382022c327880b101e1fb43b98aa503dd022e340808b25d104be0058d09060e2564466894f121623dc099834f094e1134209822303c235cc097817d07c25d2c2d5412f83c61fb40978c4683c76024bc2864f16150786320847f2f0a07d40f78151015e19920c4c003167a556c1f393a30262121c53788f70ea21b442db882d2f8a35bc320817708fe1474623417786420a2419441398252359c3a88d6282531d5c3a98daa8243360c001800b2b060484ac482f30f2e0f34ac581cd0716596c2088307129e1d3402281290ea20f3c47b962b02ed04a6001800b2b0604841e68307129e04a43a493b5116a378a094cda9116a3782090c1331b06048463981290e9233c41f98d24825304cc69383f319e504866c1813318e616cc3a5875107e6)) (q (ReplayFast.packedGroup 6 0xb14168929f0d6e1c04aec808509ae311ca97984102fe185c02280af09ae1ec45188a5b12be06da097c36106d202bc3f594dd00ce27bc042812185923b92059c0b3030a02bc3cc879f0f3a0ab435592ba816702bc3cd87990f3e048406980e1067e0cf40598858824302bc3f7879b0f321e7c3d887b30242041c15694732bc20114097915101c6135c38082d305aa028a090c121026604d677082d31e1d04be3f787b1021604a406a85cb0b7104a63cd879915ae1c12090c0af055a51cc3f787eb0f620484432869b0d42042c2dc85cb1401048602280af0fde1e6c3cc87af0f623b843f982d305a2172c38086b7127e12fc52d40af815e04361698ee0820b1e643f5833f06822022072c7ef0fd6512ca8f40d18f5e079a057c7af019a301405740c19c42065c74540af81821fbc35787af019a367406087990fd61ecc057870d01b6424c06881051bea0394694410581a21ebc3cc87eb0e1237f469980e591f25c540439061265a311c0f340d18f5e1e643f582c501a21a943848dfd1a6623e4b8a83e1197a0a446f685c523821b340b240d18f5e1e643f58df51a5223e4b8a83e1196a034428440af8f5e1ec406687990fd61ecc77282c5015e01747048c6d1bea34a447c97150ea60f846c38cb501a3079c3d787b318da10842598cf505ee51a2057cee505a238c405787af0f6203343cc87eb0f661d446da89d52cba37f469987570eb223e46c783eb016a3922066c7b1003103063cd809901361d1452440af9d5a0b1477240a99e1238c40229739254213cc77c40a589ee3bd2051ce2101233b7c2768eda810b502cbb5407f8262098a03bc131082d01b60c888da80bb36ac00c8dad0ea6260c6b14051860e253c45183c5245a2632026c2c11dc1012e3a883ce803b000c1e0401980da01fc07c818700ee022c054850f003202fc00e876d2632146c0229193216a1f6c6a78237129e36ac6e5890b0ca24ba200ec07700fe03e4054850f003202fc00e80970a7e01b40c3808b0006424402587d9078a353c4a7895711ee242c48f804d01a216dc35187a90d761714a6d8489213e5574a7485ef014a32740588aa6809b000c036807f00ee02a429f801901f2143c05f804b2ebe0132025c18721221f540ce87e32e6e012c50a91c306e617144a7894d027a04d44a188ab04ba4734545846b00a10136036807f030e03e40549091000601dc045850f003202fc326801d0fb20f144a788f701a216dcaf28b15091217bc09880af00d607bc55282350eea05c200cc4e30152193400e807700fe03e403680191136106c44d876f0d6a19344ff8097015e32e42de843b15d6158a00cc4e300ba01fc07c8077003a025c054864d00da022c00587d5009a0214048801908e24f8c6cd8166812302bc32689ff0e52025c048802f07262aa4b2d840f2ffe10e4051876506de05c43f582dd05b61e9c04481ab03622d42057c64d0156570c0f840a38c9a054439d80e4812319344ff847319a61dd40484097872257ba048c64d13fe11cc03580a30b7a059a042c4e300ba01fc07c87d500ee0074054864d00da27fc394808b0016520c25592412ede11dc66c882714c2290405182b10b7a0dbc4d889b505ba0b6c552927480bb02a4326807f003a01dc045800304d248bc149401d803a02a2025c18721221f6a00ec085003a006c03b81c9039a074403f806d011603e400587d5009a025c025804f093e12fc022805d015e1e5c21c8090815f007424f84bf00b2013c058864d228602bc3b78ad9298a0fdc6888b72815f006c1588729026d017607c800b0faa1dd43b6914302f1012e07c80970162193400d81c900161f5402e963d195e012c1fb80cd015e1dd43b680c0819b4e6c21c925701830c1465440af81f219342b08527039207340e8880f101219ec3f580910f2e1cf479c83050c1e1852048c0910e81025e058864d039207340e8809700b60d0c79a85612b861b740a88797087205c4048c7a930a1021603b81c9039a07440e0809700fe01b40c3808b0faa03e4026800308e6021413c80a919a61db40a880ab012209ac28d89a309c603ec05f8489078a470ca5e8c96815301fc03b808b090d021603b807f0116121c005800300da01fc0c38077011603e404b81cd08e607243ea804d19a61dd43b9876d02a202ac04880a304ae2c3c042914305720af441f8ee502621f8c9d19736810b02ac29f808505823b3471e86931d3d021605486ad010a2a940d340a98e1a3c3a051c0ab05560ac44d8920f0b5e0414b3440918c9a073404b8a9f05fa101c0488032811703e4041c2f701160c9c9728369051a020c6e2809b0719020e17b808b064e0a349728369012e020a045c095015202bc1c68083839a07244cb4077821a01fc036818701061904051807701f242d4848815b207d01de03f80f90106028cb3d86411276022c03681870016000c02687db129e228c03b85350182495c0668775024209e41938177015202bc4a48151169212b401987f7002250cc15e82bb070d04860c3836a819b59ec407874115321e9c58e87f7276d0306b3d86410e760bc417a880f1976110410b821127c501de07c86411276002c00186372d02072c3d392990e7e1d140a882e503d201dc094950a8147022c036807f030e000c04186410c9e19bc85a87db129e255c451891f2c521a0c11180c1019a) (q (ReplayFast.packedGroup 6 0x3c01f879b0f32137c37e920f155e4d1a024c049010a0b4476f4085809200ac042800f008a02547158efb09de3c241698ede80930c2401580850092025400780451dc20b4c3454095801e011426093e105a6296a024c00f007e1fbc024809522a613042ad409585a23b6c16882d5001e01142758ee4810b003c022803f0fde1ec472280851c821294140855f1c8611dc27684ab009e3842042c00f008a13c42798e4905aa3842015c02b013a0c240078045007e1fbc3d88085018202540518281094a02cc06380a51c49031e27a84f11c5502ce3d8800f0fde00fc04e830900560214060809501460a04252804505a202ca051c0450fde1ec477d84f109ee3bcc0638e26812b1c1c00780450f361e643d780df01463bcc27a80951c4d0306042809d01aa037c77f80c10912038206fc33b002e003c01f87ef01bd0386085833b002e003c3f787af05a60dbc3948aaf19d9037e1408b13127d0356787808505a60b5406a8e21001e011401f879b0f321faca2191531b5e1cfcacd8031257e201a06ac09d001e00fc3f787b1094a0a0476d4085801e0114258808509de13a42768f0701830cec00b800f0fde1fac08580c105a60dbcba48ad701a34d1c11f89888183028c77c40858182021471882d11dc9033e02287ef0f623c2471884e5018e3be2060c09d001e01143f787b109ce13ac0608ef51c56031e2528cd92ede013c68e40c1801e01142738ef70147042c19d8017001e1e6c3cc879f0f621294bb7854f2d9e0c0439f80c115ae483c8438ab8812b0aec380870c80573b241878ea8802f003c3d887ef0b96107401f80d5001e00ac26c87b10fde172c4f780c7008a502c2dc82c9058e5ce2007c00f13de028c00b81212815005e051800f01321e6c04d87450f3e427c04a801700521ecc1498ec51c7a3a7c1878b4f0e922772051c00f01321e6c04d87450f3e427c4f7809509c61ebc15c82d105a60b1475f8e311d963924756940b05ce0c3c54389db0762376a007c10d001d008e0518022810b0b4c16a8e20801f3b841688e2d010a3a4c00780851dc2033c01f87ef032e066406881ef024a392a068c00f010a3b840678197007e39f43f787b10f66049463440cf9e1e1ebcb8a8133253e0d9c2f740a39c423a2c3f787eb0f621ecc0518199042a31a446040239d161fbc3f58e210146066401188c0810b1e6c3cc8107019e3b9405080d1010a1b542688edb0e02555c15982bb0b02161c74f8e211dbe2ba476e4085820e033c00787af01423b94042801301a2138c6ce80df211a0aec710803f0fde1fac3d787b301b6005484988c103ca07640d08e3d1d0639cc10081171b3e20cc43681c3238e278206fc6db0db23b6c2c58ee681a3041407140a18f321fac06f863a810b1e6cb6887af001e033c7728107007e1fbc3cc87eb01c6160c04280c1002a3b8c76f88c103ca07640d08e3d1d0639cc08b80a110a63b72067c107001e1ebc15c845507ee034421980ce81a3041c3cc879f2fde52ac1ee821107a5033e3d780cd28d1030606f80cf01c21e6c1d740858f365c5a007c03f001e037c3cc87eb010a03048cc8ad7100d03063cc87eb09a2132427040858afe604a007c7b10032021497a800f0fd61ebc0608c47047a131428440c18f321fac97d92d9101102be06681e6810b1ec400c8085188e0342042c79f010a0f845794085801e021c0c884e3007e0d3c3f787af0f621ecc3ce808505720b140608413144a087c10b8635015e006421d80bf01da346462e8ce3088e125c46340ed8f621ecc21d87ef0ca222a4ae797a1190e04c48e340af843e138c74a8e2f1e263af475592050072096441a883b10fa24cc06680ae818306443d880190f321e7c3f5863b101608748438219018203b470d8e6d1d0a554474c40ed81da385470b86591c3903b601f803900f620cc8f680ed1cfe39bc19a82591e4a4bdc14f80e51cf21b5436792a31ced03b601c807b106647b4bcb8e871d7e3a0407691e50d9a03963d78cf5082a34a2060ce231de23a3475a8ea1240a00e412c8835107621f449980af8d9a0a0c3aa8720810b1e643f5863b010e00fc2fa803f1a5600b63cc87eb1015003e04283f1010e064434c80df06da0d9c1b2803f0f321fac057802d001e2b5c5008806805b1e642ac400f9c42138c76f8bab107a23cc41980f101be3b9476d8513018200b493c818f0a7e39cc3be800f1dce163477140c18f6627d410740af81be13443bb9556810b0fc41b687991ce900fe01f87990f3e02140579455007e113c77040af810a0ab405740a3818239ca042c03f015e0d941b680a305720af477289ef0109028e07e803f06ca02bc3cd8799069a011407280d501be135c094870105a6028a072c03f165e04d407e80af0f361c1caec804501ca610478384f71c5903f61688ee081673b7c2788ed8810b1e643f58148807f043404281bb2ed602bc36a85ff0f3604bc09b836f020603f405984d32bb20ae41598edf1c4238f474f8edb007e4c42059c085015e5dac0dd8137228604bc059974d1e1e1ebc3d88045027204f40c381e6827b1ebc3d880191c1104e63d787170e36516209bc79b0f32038442c412f83765dac3cd879902162b5cb5d836e810b02bc04287eb016646cc097821f04361e643ce8616825f26b46234085825e0d8405980af0f361e643ce82d30572) (ReplayFast.packedGroup 6 0x141c2808ef70132013475d40998072003c769885d1066236477e8467106e03bc03087990f3a0cb425a829706920ec4788810f100a3c3430985752f1a0ccc963816f1cf902163cc87eb100d019671680111d521ebc0088f0f0e521b5403286f10dd6008c2be8061001e3b4c7888ebb01de0cc44c28863110a488472388e901fe3c8426085b91e063bdc29f8f2b0ae63b2419981f7145d01967878045001e1ec40328ea880f738c4029c2c11c41008e011801100f6014c3928eac80a7008c029807b09c61b540078f0f1c5a3b4c77e8507007203bc77b807908ce20cc46c91ed098615dc78886ed1d760964a12407b80a6008c36a8011001e1ec40228ea91e1e38b4032ced31dfa13a477b84a50aae391c770886305823aea029c0231e1e1e643f586eb1011008e3cc87eb0046202a023ce111bd238e2015c00f05b9008e3cd87990fd6008c04c809b01a61d1468140239e1e0044011802d0f5e1ca42718501005600f4017404184fe30f201ecea91c5a3bbc77e8e9301de0cbc0fe807906fa20ec2bb856f113e3c44781907d20823b22017c00f1da500ae0078ed30f5e1ca42808efd0022008c015802d818238940238e1a8057004475484c70d1e35d429f87af0e52138c011802b1c8e25247168ef71e0603bc03c8737106617fc4678fdd0c3e4dea015c7af0e52138c3468843106e367c71640238f5e3c3c28387288023004402d802b1dc20b3415a87af0f321e6c38080cd1b3a008c01686db1df900b677082b51d75008e77082cd1e1d00463d88019010a027438385150afa008c77083e107e200bc0168413002204c44f787ef0f3e1fac3d7803d1b3a01041ec840b03921e643f5880910162ad447781b680831ebcc23870901ca32d201ec4130f361e6437e87ef0f321fac3bc880b15b22a9407f80b903dd00be15a8ee0805b3b8415a80110046064404e89ef0e0e02142718ee1005a06a428a8e2d00820f84777802f099618440bd8ca71e1a3a4c75d81ff001e3b4c077803700ca01ec419832d007a15c472380531e0500be28c802f2f1901060c8879b0f32576437e83e11dde138c3d9978d2512356407f8309128900b675d8eef002204c4011809d13de1c1c3cd8799005a321437e402d8022008c04e8085026227bc383879b0f5e14540db857d0212071451b87410026367436c8f108023008c0c8809d13de1c1c04284e31dc2003c15a8011021206bc0d485151c2639547288e4b0afa03bca2b9057106639648f681c5146e39a4bd58e5280233b8404e804100461c1c04284e3014200b428a80110c2217fc2658eef056a06dc02b819113de050c06f80331c3a385412b817480231c1c28a87af056a1ecc0c884e3001e1464008802f1bf60c2405981a52d0a459406a80df1c3e387470c800d1c29037e00780df1ce23a24aa88eb081bf03bca2b883910ee21e473590571d0d035677485451dd502cea1a821d261d00b601680a1813a010404280a1100a02cc383879b0a2a004439f80130f5e51a2059c041013a021427188050c9e1ebc84987b301b609e43cd87eb0f620e8400c9753114202fc48492e90c0651a2050c0231dc201043cc879d0142185c0d28e628143008c770809d07c20fc43838085001e1fbc3cd87990f3e1fac3d9879d0a2a146434d857d002237ec21a96851aea16ec1c480ff1b724b940a24041801e3b4c71680231dc20214271809d0142133415a80410daa06440779457106620ec8f6889f01660c2406a8ec9063e251206ac309065621d2059c0570f660a4c12b96531d7501063cd87990e0e1bf436a8191001e1ecc7098e551cb6394498d832d106620d48f6884123ea0a7c72982570166032c9988e5f055e0102059c00f1caa0c2418f8f6d07d6010429f859f1cbd028638380a08047027401193fd0109029636d8d9c813f397436d8e50804702740428ee1001e1ebc3d88e2d1da63bdc077803b263620d441d8841113e008c73182b5277e01d475d811d06120cb473e8357013e110c72383f703ca0ec44458e928047003c769931b106a215c01d806109c61ebc3d980150daa134c0118e7d032a0444b8a8517028204cc05b85e507ca2daa011c00f1da61fbc15a814d1d760ec4011409d810a02742808f0e813b021404e851481431e6c3cc95ea813b0b3477040859dc20b34022808501a238c2042cef7008a012627a8e2c807f1ec423b854f095900ae3d884fb2481008e19682a110b9005e3cc87eb02a9003e00780fd1c59003e00b800f007e454c3f7802305021304b428017001e00fc8a987ef00460a04260855b013a02ca011c00f0f62129401182d31db2003c022801700464ad416984f31dbd008e3d8800f094a0344022401780920b4c76d804905a6003c02284ed1dbe003c02284e900920b4c038802b002e5d2456b8b130a7e008c1f58ed90aae38f2011c017007e0644050802280933c3c007804509de3bf2015c00f008a00fc3cd87990f621ecc184802b1bf60b1caaf82c90566564426e80a480570c240158049010a38b4059c00f007e02cc78f8045021a034677b84f51e1d030601d80391d4502ce0428017001e01143f787eb01660b4cba48ad701a2483a059c09524a602961f480a3814641e471340a389ce13bc71240959c92390c2778e10810b0b5415d82d1010a1e643cd8701001e1ebc3868ee4810b0b4415d82d5002e)))) (q (q (ReplayFast.packedGroup 6 0x1e4bd684e32e723d9477c403f80560b0400b800f0046001c3d787b10f6600fc8908df707c20f0c02380cd0082197c2918329009a1e240248d331c9e3a8422281e51d0901360078e551ce207940cb8e8880931ebc3c486cd1c11011e00780112e56018476a8ead1de239fc01c832f040e0d6c78a904101523c14271856706f900fe01582c1002e003c00880232e56001c19080411daa3ab4765803f09c65ce4054937f1e2a4c1c782403f80560b040078007002e0c840208ed51d960cac0118ead00720044b9587990fd64c0c6f488330e56288c4478781007e3c541548df71fb501063d780cd184100fe00787990fd63b547568ecb274e013412d872b1e2a0fe41a5899d0c0900ae0078017000e008c008972b05c603343d7802b0e5100f63d787b3007d00ae74f800f1d9a138c01e802a807f0104694403d801e1e1c766402ba60620f447980390f5e1ecc4ea8e0904fe288c06187570b41005e01180070022003c15a80171d9a0ad415b8ee5019a207c132800f2e561e2401f8309005600f418f8ed71c7a0cbc300403f8f5e38243f787b10f6627d48f08ed90ac6124a01ec2e50f661ebc06d8279082610dc8fe8cfc80570ad415b8ee50f121ebc0668d9d21261ecc06d82a904ca09e4762832b0056104c1e38e730f5e382435283b10fde562467e922d243222840e08201022e24241ea8dd5062e40fc2b3856b25d202fa015cec50f361e643cf87eb0f5e1024b828ed719fa0fec7418d031016075c3188744802f099400380168047008c15a8e208047001c0298e31019a1ebc0078e1f002238ac3c48e0916a61ecc06d80f705c6386c04c965d04fe0ca419092e7224238a46fb83c30ace388c70a832f040e0c32003c00700f6004401186f10091008e0078011004600ac00386d51e12011c78a86f71dfe5ce401f8ee5056a00f2023c79b0f321d7402d86fa804700ac0038011008e008c37886f71e123c5402dc05b1d5a0ad4772405b8f020cc43d8804d09c613cc77c84a5098214fc4418e48809b00e43c08331062a288a011c00f0022011cb9582a70056001c36a87b300923c2477f95572e7200fc2b489f524de3ab401c885d106620d446c887d17e23c1497380231d963e3c6f4874b0505012639282c101220112023c00700f500feb9c8384807b0ca475692e700722174782926924a900ae0038011001e3b547688e1f0de23b3c27687250089001e015800f000e0ad4766402b8056003c0038e1f00223b4427b87070daa3a749ab883b055a0b8c499803e8057003c00380110f063b42011c73b15c1001e36a80111c5a001c3bf87891e161bdc00887071df613bc0228513001e5cac016803926064c7441a8f0110824b9c9418e44800f38b436a8011055a008c271802b066200f415a803f001e5cac36a892f122e236441e80792606001c0168eaf127a1bdc752403d80560cc436a8e2d0022008c2718edf008e3b9c49789170dee236441e8edb2f0e001c49e402b8daa38b4008802309c61ebc15382ad0f662754007972b0e0e00ac016803d05c6011c4908917113a20f41ac97871b3e0c2401b80ca808f138c36a87b100321c7a01ec4e3001e5cac3d7803d007f1c7c38e87eb0f621ecc0c38531016d00f64908917113a20f41ae9457088606441fb402d9d4e0ad476f402b80722174511883b04fe419a011c7b1008a031c27784f71df63bd492086f7094a130402d8f0b0a7e3914753833111050046716800f1da601242718011007a00b4077802300f220ec499889f0e0e14547548ef70d9e00fc781802b008e01343bf8f11252e41043958de91d9101363d78e09160604cc8908ec8808f138c36a82ff0e3a1dfc788403f80223aa4011803d1dee1b3c02484e3005a03bc03c883511a611a42a28494807b0124271802313de004400784fb005601347548e2d1da63bf401c885d1066236401f8f0308da168c02393a50daa131c7888805007900fe973854f007d011e02484e31c5a003c76980111d5200e442e883311b213ec77e802b004611b42d193a50daa011c788403f8fde1ec423b803f1a8e520c36e81f4809b1c1c3cd879906961bec026404980461c1c008800f0f361ebc022870d05ba026c0c880a30a7e012477b854f0aae028439f86f7012a027471640a380461c1c008800f0f5e0b7438680450f361fac3d884a522ae15f437b85b901fe028439f847d12f2454a050c00f06521ebc0098ae10141026e01187af0e1a0044007870705ba0a9c15682e3008a1ec494f809b0b6a12948ab857d0dee02cc2dc409b8022003c01187070f5e0b7438682ad05c64a7c02283a90f321fac3d887b30f3a02e42c086f701463364be6855718fa026c194848b1e62206ca6240b980461ebc38680450e0e0044007879b0f321bec05e80b9065238b426080d0817b1c1c3cd80131c5a1cfc2a780d08173011401187070022003c3d78c271d5238b4769831301a2155c72340b3801e1e6c3d780ff295a352c3a080650026309a050c065184d027600784ef07d63b3c1898ea4813739742778e128133386c3678e2480cb003c0958e3b1c6a0c2c71c40478696160401187070022003c3cd87990fd61ebc3d8877b05c61cac00c880b077e448415883210e8a006c61080bd025638ec0238e34809b0a8c15480168057008c38380110055008e716806509c6008c0088f0f1d52) (q (ReplayFast.packedGroup 6 0x303c6008c1b000e1c6c073400d8f76002c001800f003200448cf87db12b223344a788b3114606440108045005a0fe420a85ed001a41d402f402d861203d42f1802d000e00d65778381090d00b61848755078a372c7f091c304fa12e4089960e80230c242f7800b0faa0fdc18480190c960084008802d26ce4a449478889219206ecb47402d80021f2c2e7864b26ce509c52689df0c2e052c23a80732ebe1eb4b60837704e6495a008c7bb00161f5400787db12b223341fb80112cc23704b188dca80232a4c036400f80024f3a006c71b2ba1001e003945d001a003c37c400d801a003e001800f18be0044007c00f28b6001a007c001000e20443e18209173a035c1cf805d11f2375a003c00729ca003c003c02d04a2000c0168c61000e347cbe98de3006a0c1c4ca894f19ce228c1ba839b04f2006c3ab8d78806b5f4c0168de3004a5f12016c751005900be65b8b4706fd00b60168003000e346c62f802f19ca08cc00d97c2805f020c117402dafa600b438d80be805b09e411097d324261d446528307129e228c9168ce5132a08ba015c38b02c2102420582fb0392038a00dc07f0631005e2cb8044802b1244022401180062f82006c00d1a35003e3a8828e801b5174003c00b2fa500168e88d268003001c006800500021e6c3cc87af0f62003c787808703463b8473182bf0dfa0052007c00500021e6c3cc87af001d003600280010f361e643d7800d000e003e787870d0dfa0afc770400d800e39f40078ed3000a3c4400087990f5e1e74787877f001a3bf430c95570dae3674043864321d9003600880171d26084c00081010f5e1ecc0028f11001e3b4c787877f13aa27bc03884ff0b12140c071801b010e00542918ee1033e0b2c433886b001a2aac502401b800a1e6c3cc9722802f0014788800f1da63c3c3bf84e31cfa018c198800103f6005c27f85031dee3c1c2b683970a9a0eac72340179e1e001478887af1dfa555c36b80cd1b390046042800580023b841658004801b003c3d78ed300223aa2002c005019a3b84000800f0f5e001c15f8ed31d523c3c006850309fe00467838ef70f121b3c704400d9d763c3c3cd87990f5e3bf438080a4800f3b8416b8000800b00447708001002e003c00283f107c20afc1908309036206ac0c880071d263b4c73e8ebb001a3bbc9ce9002802f0b2c000400580023b8402280cd0f5e0b5c0028c271e1d001600380011dc200440d887ef03de0fc41f080cd1d5200f40078ed3000a0c2c9ce8ec88023001c00087ef0f621ecc0de4007808a0334770800100e2003c3f7879b0f5e1ec43d9810103660b2c0d68089115a508c00d804f05ae0ca4003866300ca20a41a383010e760834114856106062ab430e870d019e3bca003c00f06521fbc3f587af142e393c72a8e5b1eda1b3c1898c1c800b003c7778ed3088a3a4a000c0111e0e00bc3c3800f002238b4b958017008a00bc0038001000a0b6417082790e4a4234015800f30b23a2c01a87b30f5e27543d88d332b0e2df4696813b0f6e541a002c0010f5e1ecc4ea800f002238b4b958017005e001c3f587b11d760cb4016844307b60fc4230835d00de104c44e8373106e48849818079000a00dc01d965329c61efc45088ab076e49347428e4d1d1e53bc03a815928dd00b60178011000e005c71680011d760cb43d787b313aa1ec4016929f076212d401c80351a66561c5be8307027652fa01cc7ef0fd61ec43d98e85059a3a5c09993051c9a53bc03a8309011a446ca378e8e806b1ec400c87af0fde1facb8a822d0d4237f2016c00f002238b4b95802f000e005c75d802b865a064403e883b113e00b41ac4001801e0044716972b002e00bc00387af0f6600d4015844307b60fc4228806f00020c2401f8eb5065e0d7444e88371b3e01e401b8038807f1ecc196835d113a20dc91093031b3e01e40028037007e393c72c8d5907664a1c7254001801e5cac03087ef0fd60d7c44e8899106e48849818d9f00f2001401b8039065a000401f8e4f1cc2396416683b30732285c7258e65013e18445bb403f9112079471994b71c7d00e671b81e51ca100b60668038805700ac0038eba805700d400780111c5a5cac00b802f065a00ac1ac889d106e488403e8205032200b201cc7af01d500d63d7800f002238b4b958017005e001c3d882d9211a0cb401a819100fa20ec44f8359003203aa01ac7af0f6627543f787eb0f6200d44608037214e1d646978ba6806b1ec43d9805702c635640f28309006a38f2016c3b1253d008e00c8db4802f38b40088f0709c600bc00387b109e613b427b80171d7e3adc75c84a5098249cc27e853f1c6e3a6476083310f02220a00bc4ed09e6005c40f82cd1db21ec49398eda802f00bc2718007001e1ebc16e87291d521b5427684f309c6599c44288411dee1ec4252853f0d1a3bf42608e46800f001c008800f0f5e1ecc00b8ed100723c2406d80cd007e00b4011827f06163824763835322420f6c6944023801e0044011972b000e1ebc00b80391e121c34271803f005a4c0c41d889f056a3b443d887b300820ca419091211bee0f8432f8eed1cc2212c0f28e90807f004400b8ede80730b0476f4017802e00ae18487af015d005e01582c1002e003c00880232e56001c3f5803f08860f6c890832100823b547568ecb00720cacb88889d106e) (ReplayFast.packedGroup 6 0x253c00388f700a60114b158065009501c6a4d806580ca00bc146802512e6014c0228133060e253c00e827928da124424487030262228c91680710ea2336c53d877080e300944ca802e80df04c47b54065803200bc259940b05ea2d72029c009003100be005802e80a318cc003402f8eb22f6c0178c22806b1ee43b3402f806a006437987d500ca00bc243805100de2f340298bd080df006437980d9000e0dd43a886551766213a028c7d500ca000c0178019090e1bcc5db8053177500d6032898d00a2001cac180350031014669c801903f20c1c4a788a30266000c032875100a2560c2438bc713ca2bec3638b3500120dd4098804500de307c11d87b7109e46f42e08c030cba1a7c69e8b5f297608b4c0b406f966a279400c8ac90b9e0dfa032c751001e1d6460980650bde01bc003800f03f20c1c4ac88cd12ae247c434813307620fe45ed8b4514a2575c11680f7065e51d4bed820b0ca60c8a037c00f03f204cc0328947163e36cc6d18d412f0101b65c88c952cc235ba032c06d00ca142a036c15703f2054cac1933d2b62174cac486770946121a032c5e30031018e32580090372051c22b854a80c30024243405b91da048a027c48d00890136026804f19e9013602d804c80a71bcc32380091b7e0114394870d2c190136026800318da0fe4030404d8a120134029804f809e51a2029ccf5000e014c0018c6d1a52079c031801b1b59018e05a815308a5014e40a80290a11013602980651c120134a344053800631b43208b411b9a03640318cf503ce51a4030850911761dcc3ba8053023101960f385090c82283ca34406383ce51a42df850880c31424a3481e719ea0dd45d480b500c248cc45388fd123e018c0348dad282e5554680800680c71424a3481e71c1237d45a08dcd11020024022859b16ba1a0435e82f50ca241cc0034061816a2ea4098813b08a636b202dc8130052260202bc9c1000d014e098815302da36b2027c08317010136694800318da11740f397e100d2001c6d6801b010633d200dc01b04f248b445088a7121223f411840118e9238146d580271b960124022804d1be6360c0088e010d5212ec02980070ca246f42e3947d10622414704891d07be013cb094053804e372c02480450022380425d86a91b0619246df87cf1c121ca438688f10eba1cb4a69958b0c624412008cd8325a201344088010809f349c6f98223045a4e540a98ba6802337cc0138dcb1c120044003960f0382562a008c38b0ba200449c184a3086e2b32026c0311b0501260048d82808f260c208804728d20064013838b2b1610dc1de40478ede28ec97280ad02c101062f8895e807f20642888044807b48b49198279011d00060008aec80770004bf6403980022ec201bc00108f100c6000980c805b00047aa402b80024a2a014c00122650086000895a802300049d4400d80021fc2004d61907a2192424e85fd005600840148031093a192400482f506aa12ca004c1e70022057c098800d259200240c0402b801a03e49c2849d004200c41d68c2480431274324970b16b900469c280110042000424e80fb0c925c2c89985fb11ce1e9c2ea802b1e3200b405a958315521fec669402dae1620fca818aa905fa23aa015c649093a17ec3d588e701f655fc09380b12c7a169ca8181f3039239ec12a82fb084d0086324849d2e164e145ae800102ba1274324970b00620084a8182fd153e025a010c0b503be025cac14011893a33fcbdd85ad1ffe052c0b381df012d00360069385000d00360068649093a5c2c30f9583075a0204018854a801b192424e970b2c4a00344b980812d0a3c640a582aa801b00442d385af0c921274b85802b00061274324970b12de003400885ad0b1e0c1c4ab891f129e228cc2d811b01762d145ed40118c921274b8580fb0866000c9648649093a5c2c2ce855b0a4e03ec0158011001a0c1c4a788a3129a00844548d450e165e848dc972f0d4a3ea2010c00d093a167400192c90c925c2c2ad852701f600ac0089173000e146c09989eb07921edc010898d219a28a2010cbb70eb23162008c0010c92000c24e970b0e4a1f44156855b2f221ad42958527001a03ec015859d024e11bc13b827900a10036006849d10461924b858b5d12e6079a006c82328d1001600c800507a207e2002c00b003200340028d1500d22f6a002c00b001a31fc3dd80450022348400187db12aa239400c8021005a2de40a98005000e060c3fe8489006e348c38984f91a4d00de35a86870f921a5a002c651000900b62ff87d503220fdc39940118016003463f800318720dcc00c8021008a004406c86f302ae001c68a8b7902d600b46918a35089500b62e387bb0e26074c91440118032002c0068c7f0c961f54034837b1a2a05341fb966116f10036001800d185a01141128cb301161c6c63c83f30ea63242006c00b0faa008439580450f76003400884150fb629d441794f7129e25344ac82e500c607ec45988ab119a2bfcb948447022e0cb412f931f01e6495c4498895244647ec43889e104da06440b980c5096e3f5a008c00d001e002c00c8045002201a48cf8c0f1836358457e4011801a003c3dd800b0faa000c00c80450fb6253c45180110262052c0a9919b03160fdc62c96610a2d00463dd87db12b223344a788a300222f3c6798c350dc65ae2008c08b0306))) (q (ReplayFast.packedGroup 6 0xcc004800b006e001c019800b000a0024394870d002619246df910c80171f240028033001219240098031016a0a04020800b13f61ad43b681b51eba0af42574007808a01aa002c033001a000402380030092008c0188005002a006400e806f00220dd401e9555118e04c49ca82230482001a006c00d00332054014400d808e00043a58031001a01b4008400d808e000c00e8049004600c4002800d005605b40989395007a088c12088c7000f001c47d844c801b00c400c8047001a008c01a80010e96002c00180490042001436591930b8a007401b95dd1142231437140198006012401a805b000b006401c801f00de00cc000801b06ea001403594170043010c012401f8096000200cc0390002012ca09801900371d44008401980021d440188169001a2654002401380c6004c13883f500264d9c3f686852c2e1c8c00c40138f8a004c00d945b149a58cc40891391ec9006e00f8060803352449b587c51122004e00c87ed0fce004a00cd36700264bbc02c945d004e173c00c87e710460f8ca3290bd25c2344cbb8801b2b06052c02c87d3004e173c69e8473004200b200dc7c708e6560a00cd1f70027009c018400780de004400189d5005e0014178801300d229940338023003a01c4019801b000d004e007801300560144026864b0c9a194401180190a82468c2a291d480a300bc037801100062754007801305ca0014178802b00a201cc011816d026207cc05a803280a3070499988b7121e48ec026805501c6014c02f87f50f4e0142039c00505ea00cc0178b5c80e31934019406f806200043a5806d8106002a035c7510055012e3a88022800f001c025406593ae2db2025c04b00a1018e0348030808b12ec02240078a5a001a02fc533000d01560e5800680a719cc003404d8c82001a025c5d7000d00861dd802080932754023c751000100ee01d84da808719bc003403d914622cc01e40418e960006000804c80730004b8a40378002367201ac0012ec900ce0008508806300040f3402f80022d62015c0011ba900760008d32803300046c74013800237f2008c00119f900360008cbc801700045a54005a8d2000600e874f001a00d40028307129e22cc451800b0006004c0088001187200f45ec4001802200640009582803300d400e800d00320014099800307e61d2402f40118002560c00e8001002652bc00c8035000a178c0098010803b002c0098001001a006400e849b094600d40028133000634946398b33005630641f98cf115460a14038402b8026071c000c001006a1f340024001800200c40064001803200ac01a80050f56003400e84a30f4e5d7c2ea8001054a126c02080190b9e00d42e885d5000a04cc325800b0faa0dfc394875f15822844310402b801a006401a8005001600e401893eb16b9007600c800d0d4e00740068019006a192c015802f006600342ae8019006a0014a13957713e60a943d587a70f46560c00691c90032192c2b1855d006a001402287d500d60dfc1458cdf24ce508a019c02b003a003400c864b2e1600d401794270f4e00cc05585bd0126560a019c019284e192c00685d30ba21584a81857b001a006401a80050c966104a6280e9194219dcac4402f816a3522015c01d001a0064325957f005602d4257859d2e160d842d48a1b083201ca015c02b006a003400280a72b0500ae00989db0eaa2cea00ec00d0032192cb85801d06aa174ca13401d84f2003400c8035000a0c1c4a788a3006601bc1d0400d8032192c0158019006a00143e68d83060e253c451800b0006121c017801d27d6509c578800d0cf200dc1b88b3d073a04c4471400d806a00646c18487003a509c578800b27d600144b9864b001a1fdc0218af70ce61fe46238cbb051a05da021c5a50a66257402a403580320f4400c80091b06000c0098019006a010c00f80090c9600740238049216a1f6c4a788a3167a46c4a854049803200d404089730336002400593eb0706192c006801d003e1fdc3fc8ca31976052c1c78d34808f002c00c803527d6018a021c0350106012400c403580c20062019c003078900be4ca8004804b5f7c003401d8ba2174c3d380dd0371004e3ab8751002600740058d0c802700641e88013003a33540fc801d005e26546c14013805e00940c683750886004c00e801900d2178c0078acf15aa35bc6be81f90f7244ac8e2941d129a2564021827904f623341bf8d890d4a213c01a85c9022a001c19c817710aa0d3caeb81408027007400c87d5005e01a44f78013026600140fc838307ee43f403640259b06007600c804b005e00940998075003a126c029874b00ca009c02287d50ea2011c6e984dd0e525834705401d805e012c0128307071601944ac88cd069e007418e939700ee102200ec02f009600942088133060e253c00e8075091251b413c84a309360c9c179803300f2192419382f30822331203cc34f00960094183806512b2233408f9535285e01de20984470b6501d6324802f009601940128075009600740128307129e00bc2578ff504f20bbc03b870280eb01cc18e958880e73204a8a856280e312cc1798b5c809701943a8804b0e9633ea025c025060e253c451801d246604c402593790031012e00e8025060e253c451894d000e01c4916804b0d8e00d2025c04b0ea20194012802f004e1ac2025c025060e) (q (ReplayFast.packedGroup 4 0x43ea011c00f008a003402e802303aa231c48d8753004a01046bd402380461e2c0208033808a000425285b500ca43ea011c001001e2e7a009c001001e2e82006c00d001e22a2006c045003a000428b80050032006c011822d001a004c3a882c318de315c61b86a50f7e00541bc88b1059e27144b481c118b6171402b40138036000428b8019004630b461a8c6b082a004a006c045003619f400e8037006631ac014878b094a16d400690fa80670074021802f178e22fc639400d808a0032016c7570059005e019801680974b9417b951b14410026004804a804b575c3c38b44804700940114035806a00c409d88f92aaa0dcc65640258ea20092026c03511f1012e5f5878b17dd0126b668da6806f00dc00b404785ae005a022c035073d010e1668016805f0b4c00b402b805e0054027802a8003516c0004007800e52aa020c983000100f689c80008073001cb4540378fc2000201ac811000100ce3ef800080631f0c000402f800e561a016c0071a1900ae0038d08804f001c6904025800e30ea011c007187100860038d22803f001c696401da4a20002005d5cf1152002caaa401bac32000200cc8cb0001005e904800080271e2c06440118e4e0002006c2611881002e09688a88013165400b8c12800f517400040058e46000600080050026) (ReplayFast.packedGroup 3 0x1b000600f40038009000a001c0068031001e00040058ba3009a37ba005c019001e001c0068015006a1d445d64009808a0122002c0090ea2001c00e8005003d0026003803d0041001e00e8019006e008c0038cb30eae00a464a4007806e00a4022800d06e6004c0118011000e36ac6c2813b009e5552003c023005a00343ac8373001e011400884a5004655e40098047005e005c00c80010daa002c2da822d21f600fc829874b0eae002400380391b1a012c01d40138046010c017801100022e9c00987590cfa2d7c25785990065008e0088751008a008c00780270f16010425285b50056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37772 : (runProg 6 (evenMask 217) (s37772,get4 s37772 0) p37772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h94 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),Z4274,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5279 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2200,(R (R Z5854 u114 114) u120 120),Z2200,Z2200⟩⟩,⟨⟨(R u84 Z183 84),Z3495,(R (R Z7562 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R Z885 u20 20),Z4422,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z5439,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6242,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3716,(R (R Z7813 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1072,Z4623,Z1072,Z1072⟩,⟨Z1850,(R Z5592 u114 114),Z1850,Z1850⟩,⟨Z2663,Z6654,Z2663,Z2663⟩⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,⟨(R u57 Z1254 57),Z4839,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2013 71),(R Z5738 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6931,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z7314,(R u65 Z25 65)⟩,⟨Z754,Z4306,Z754,Z754⟩,⟨(R Z1577 u63 63),Z5305,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z5990 u28 28),Z2310,Z2310⟩⟩,⟨⟨(R Z269 u14 14),Z3563,Z7634,(R Z269 u14 14)⟩,⟨(R Z942 u20 20),Z4464,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1753,(R Z5478 u120 120),Z1753,Z1753⟩,⟨(R Z2506 u108 108),Z6366,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u65 Z421 65),Z3763,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4662 u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1894,(R Z5632 u114 114),Z1894,Z1894⟩,⟨(R Z2692 u20 20),Z6751,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z573,Z4030,Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4886 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2053,(R Z5768 u114 114),Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z6980,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R (R Z7440 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u78 Z795 78),Z4342,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1600,Z5353,Z1600,Z1600⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6070,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3612,(R (R Z7728 u44 44) u108 108),(R u7 Z314 7)⟩,⟨(R u84 Z1005 84),Z4518,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1787,Z5517,Z1787,Z1787⟩,⟨(R u54 Z2561 54),Z6446,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z462 u14 14),Z3833,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1165 71),(R Z4688 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1927 54),Z5673,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6835 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z599,Z4214,Z599,Z599⟩,⟨Z1373,Z5211,Z1373,Z1373⟩,⟨Z2083,(R Z5796 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R (R Z7027 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,Z7501,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),Z4382,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1656 u94 94),(R Z5394 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2428,Z6150,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z332 71),Z3649,(R Z7757 u28 28),(R u71 Z332 71)⟩,⟨(R u84 Z1021 84),Z4562,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1817,(R Z5556 u120 120),Z1817,Z1817⟩,⟨Z2632,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨(R u84 Z1209 84),Z4782,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1975 u118 118),(R Z5705 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2831,(R (R Z6874 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z685 78),(R Z4242 u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1428 84),(R Z5252 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2131,(R Z5824 u114 114),Z2131,Z2131⟩,⟨Z3115,(R (R Z7167 u44 44) u108 108),Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7268 u44 44) u108 108),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4279,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5286 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2210 u44 44),(R (R Z5860 u114 114) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z189,Z3503,(R Z7590 u28 28),Z189⟩,⟨Z895,Z4435,Z895,Z895⟩,⟨Z1712,Z5454,Z1712,Z1712⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6306,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3733,Z7825,(R u71 Z369 71)⟩,⟨Z1076,Z4630,Z1076,Z1076⟩,⟨Z1857,(R Z5602 u114 114),Z1857,Z1857⟩,⟨Z2667,Z6682,Z2667,Z2667⟩⟩,⟨⟨Z541,Z3996,Z541,Z541⟩,⟨(R u121 Z1271 121),Z4849,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2021 71),(R Z5744 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,(R Z6949 u28 28),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7334,(R u65 Z29 65)⟩,⟨Z768,Z4316,Z768,Z768⟩,⟨Z1582,Z5316,Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),Z6006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u78 Z287 78),Z3570,Z7642,(R u78 Z287 78)⟩,⟨(R u84 Z948 84),Z4482,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1761 u114 114),Z5484,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2518 57),(R (R Z6386 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4675 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1902,(R Z5641 u114 114),Z1902,Z1902⟩,⟨(R (R Z2713 u114 114) u120 120),Z6767,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z578,Z4191,Z578,Z578⟩,⟨(R Z1337 u94 94),(R Z4892 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2058,(R Z5775 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z6990,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u78 Z799 78),(R Z4348 u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5363,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z6094,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3616,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z1009 84),(R Z4530 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1792,Z5530,Z1792,Z1792⟩,⟨Z2570,(R (R Z6478 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u78 Z472 78),Z3841,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1172 71),Z4702,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1934 54),(R Z5681 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u78 Z628 78),Z4219,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨(R u57 Z2097 57),(R Z5803 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7049 u44 44) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,Z7506,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),Z4387,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5404 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2435 127),Z6166,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3663,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1038,Z4570,Z1038,Z1038⟩,⟨Z1822,(R Z5566 u114 114),Z1822,Z1822⟩,⟨Z2642,Z6570,Z2642,Z2642⟩⟩,⟨⟨Z499,Z3919,Z499,Z499⟩,⟨(R u84 Z1220 84),Z4802,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u63 63),(R (R Z6880 u44 44) u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z693 78),Z4248,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1432,Z5260,Z1432,Z1432⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5829 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3121 u108 108),(R (R Z7198 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R u126 Z3291 126) 127),(R (R Z7283 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R Z4290 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5293,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3519,(R Z7595 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z907,Z4443,Z907,Z907⟩,⟨Z1726,(R Z5458 u114 114),Z1726,Z1726⟩,⟨Z2490,Z6330,Z2490,Z2490⟩⟩,⟨⟨(R u1 Z389 1),Z3741,(R (R Z7833 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R u54 Z1083 54),(R Z4640 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1866 u108 108),Z5613,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2672,(R (R Z6698 u44 44) u108 108),Z2672,Z2672⟩⟩,⟨⟨Z546,Z4007,Z546,Z546⟩,⟨(R u121 Z1279 121),(R Z4856 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,(R Z5755 u114 114),Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z6958,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z779 u14 14),Z4326,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u127 Z1589 127),(R Z5324 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2336,Z6022,Z2336,Z2336⟩⟩,⟨⟨(R u78 Z291 78),Z3589,(R (R Z7674 u44 44) u108 108),(R u78 Z291 78)⟩,⟨Z969,(R Z4491 u114 114),Z969,Z969⟩,⟨Z1765,(R Z5495 u114 114),Z1765,Z1765⟩,⟨(R u57 Z2525 57),Z6406,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z440,Z3795,Z440,Z440⟩,⟨(R u7 Z1139 7),(R Z4679 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,(R Z5647 u120 120),Z1909,Z1909⟩,⟨(R u54 Z2726 54),(R (R Z6789 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z586,Z4196,Z586,Z586⟩,⟨Z1341,(R Z4898 u120 120),Z1341,Z1341⟩,⟨Z2071,Z5781,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,(R (R Z7457 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z803,(R Z4360 u120 120),Z803,Z803⟩,⟨Z1638,Z5368,Z1638,Z1638⟩,⟨Z2402,Z6118,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z324 71),Z3632,(R Z7743 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),(R Z4542 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1797,Z5537,Z1797,Z1797⟩,⟨(R u54 Z2579 54),Z6514,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u78 Z478 78),Z3860,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1191,Z4716,Z1191,Z1191⟩,⟨Z1954,(R Z5693 u114 114),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6858,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u78 Z635 78),Z4227,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1392,Z5230,Z1392,Z1392⟩,⟨(R u121 Z2115 121),Z5809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R (R Z7103 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨Z141,Z3446,Z7513,Z141⟩,⟨(R u65 Z853 65),(R Z4399 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1675 1),Z5410,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2440,Z6190,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z341 7),Z3691,(R (R Z7778 u44 44) u108 108),(R u7 Z341 7)⟩,⟨Z1053,Z4590,Z1053,Z1053⟩,⟨Z1830,(R Z5573 u114 114),Z1830,Z1830⟩,⟨Z2649,Z6594,Z2649,Z2649⟩⟩,⟨⟨Z514,Z3939,Z514,Z514⟩,⟨Z1235,(R Z4820 u114 114),Z1235,Z1235⟩,⟨(R u7 Z1992 7),Z5725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R (R Z6913 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4259,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u84 Z1437 84),Z5266,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2171,(R Z5839 u114 114),Z2171,Z2171⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R Z7223 u44 44) u108 108),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3303 126),Z7295,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4300,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,(R Z5299 u114 114),Z1558,Z1558⟩,⟨(R Z2239 u108 108),Z5970,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3545,(R (R Z7623 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z932,Z4456,Z932,Z932⟩,⟨Z1740,Z5469,Z1740,Z1740⟩,⟨(R Z2502 u108 108),Z6350,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u1 Z401 1),Z3758,(R (R Z7844 u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R u54 Z1095 54),(R Z4651 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1870 u108 108),Z5623,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,(R (R Z6727 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,⟨Z1296,(R Z4873 u120 120),Z1296,Z1296⟩,⟨Z2044,(R Z5762 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2949 121),(R Z6972 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R Z7401 u28 28),(R u1 Z38 1)⟩,⟨(R u78 Z788 78),Z4331,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u127 Z1594 127),(R Z5346 u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2346 u125 125),Z6054,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3596,(R (R Z7708 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R u84 Z1001 84),(R Z4502 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,Z5501,Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6422,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u7 Z1149 7),(R (R Z4683 u114 114) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,Z5658,Z1920,Z1920⟩,⟨Z2758,(R Z6808 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R Z595 u108 108),Z4206,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1365 u28 28),(R Z5202 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2079 u120 120),Z5791,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),(R (R Z7018 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R (R Z7483 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u1 Z814 1),Z4371,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1651,(R Z5384 u114 114),Z1651,Z1651⟩,⟨Z2412,Z6134,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z328 71),Z3642,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),Z4548,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1813,Z5547,Z1813,Z1813⟩,⟨Z2620,(R Z6538 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z482,Z3864,Z482,Z482⟩,⟨(R Z1205 u20 20),(R Z4724 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1965,(R Z5699 u120 120),Z1965,Z1965⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6865 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4231 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1423,(R Z5241 u114 114),Z1423,Z1423⟩,⟨(R u121 Z2123 121),Z5818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7141 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3475,(R (R Z7542 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z864,(R Z4411 u120 120),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5425 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2446 127),Z6206,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3710,Z7801,(R u71 Z361 71)⟩,⟨Z1062,Z4602,Z1062,Z1062⟩,⟨(R Z1839 u44 44),Z5579,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2659,Z6622,Z2659,Z2659⟩⟩,⟨⟨Z522,(R Z3963 u120 120),Z522,Z522⟩,⟨(R u57 Z1248 57),(R Z4832 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),(R Z5729 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2869 127),Z6921,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4266,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R Z2186 u108 108),Z5845,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3245 127),(R Z7248 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3256 127),(R Z7254 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z5282 u120 120),Z1485,Z1485⟩,⟨Z2202,(R Z5855 u114 114),Z2202,Z2202⟩⟩,⟨⟨(R u84 Z184 84),Z3498,Z7567,(R u84 Z184 84)⟩,⟨(R Z887 u20 20),Z4430,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5448 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6254 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3718,(R (R Z7819 u44 44) u108 108),(R u71 Z366 71)⟩,⟨Z1073,(R Z4626 u114 114),Z1073,Z1073⟩,⟨Z1851,(R Z5595 u120 120),Z1851,Z1851⟩,⟨Z2664,(R (R Z6658 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z535,Z3986,Z535,Z535⟩,⟨(R u121 Z1265 121),Z4842,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R Z5739 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2890 54),(R Z6936 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,Z7320,(R u65 Z26 65)⟩,⟨Z758,Z4308,Z758,Z758⟩,⟨(R Z1579 u63 63),(R Z5307 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5994,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z270,Z3564,Z7636,Z270⟩,⟨(R u84 Z944 84),Z4470,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1756,Z5479,Z1756,Z1756⟩,⟨Z2507,Z6370,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z422 65),Z3764,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R Z4663 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1898,(R Z5638 u114 114),Z1898,Z1898⟩,⟨(R u84 Z2701 84),Z6753,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z574,(R Z4038 u120 120),Z574,Z574⟩,⟨Z1317,(R Z4889 u114 114),Z1317,Z1317⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6981,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R Z7446 u28 28),(R u1 Z43 1)⟩,⟨(R u78 Z796 78),Z4343,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1606,(R Z5357 u114 114),Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6074,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3613,(R (R Z7729 u44 44) u108 108),(R u7 Z316 7)⟩,⟨(R u84 Z1006 84),Z4520,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1788,Z5523,Z1788,Z1788⟩,⟨Z2564,Z6450,Z2564,Z2564⟩⟩,⟨⟨(R u78 Z467 78),Z3835,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1167 71),(R Z4698 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,(R Z5674 u114 114),Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6840 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z620 u14 14),Z4215,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1375,(R Z5216 u114 114),Z1375,Z1375⟩,⟨(R u57 Z2086 57),Z5797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7031 u44 44) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3428,(R Z7502 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),Z4383,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1658 u94 94),(R Z5397 u114 114),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u127 Z2430 127),(R (R Z6154 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3651,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R u84 Z1022 84),(R Z4566 u114 114),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨Z2633,(R Z6558 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z490,Z3895,Z490,Z490⟩,⟨Z1210,Z4788,Z1210,Z1210⟩,⟨(R Z1976 u118 118),(R Z5711 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2832,Z6876,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z687 78),(R Z4243 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1429 84),(R Z5255 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2136,(R (R Z5825 u114 114) u120 120),Z2136,Z2136⟩,⟨(R Z3118 u108 108),(R (R Z7168 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7274 u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),Z4282,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5289 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2212 u44 44),(R Z5863 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z194,Z3505,(R Z7592 u28 28),Z194⟩,⟨(R u84 Z901 84),Z4438,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1714,Z5455,Z1714,Z1714⟩,⟨Z2482,(R Z6310 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z370 71),Z3735,(R (R Z7827 u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1077,Z4632,Z1077,Z1077⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨Z2668,Z6686,Z2668,Z2668⟩⟩,⟨⟨Z543,Z3998,Z543,Z543⟩,⟨(R u121 Z1274 121),Z4850,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6950,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,Z7338,(R u65 Z30 65)⟩,⟨Z775,Z4318,Z775,Z775⟩,⟨(R u127 Z1583 127),Z5318,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2321 u61 61),Z6010,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u78 Z288 78),Z3572,(R Z7646 u28 28),(R u78 Z288 78)⟩,⟨(R u84 Z950 84),Z4486,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1762 u114 114),(R Z5488 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2521 57),Z6390,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3784,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z4676 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1903,Z5643,Z1903,Z1903⟩,⟨Z2719,(R (R Z6775 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z580,Z4192,Z580,Z580⟩,⟨Z1338,Z4894,Z1338,Z1338⟩,⟨Z2061,(R (R Z5776 u114 114) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R Z7450 u28 28),(R u65 Z63 65)⟩,⟨(R u78 Z800 78),Z4350,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5364,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6102,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3618,(R Z7739 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R Z4532 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1793,Z5532,Z1793,Z1793⟩,⟨(R u54 Z2572 54),Z6486,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u78 Z473 78),Z3854,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1174 71),(R Z4710 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1936 54),(R Z5684 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6845 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u78 Z629 78),Z4222,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1389,Z5224,Z1389,Z1389⟩,⟨(R u57 Z2099 57),(R (R Z5804 u114 114) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7062,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,Z7510,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),Z4390,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1669 1),(R (R Z5405 u114 114) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 Z2437 127),Z6174,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3665,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1044,(R Z4578 u120 120),Z1044,Z1044⟩,⟨Z1824,Z5568,Z1824,Z1824⟩,⟨Z2645,Z6578,Z2645,Z2645⟩⟩,⟨⟨Z503,Z3927,Z503,Z503⟩,⟨Z1222,(R Z4807 u114 114),Z1222,Z1222⟩,⟨(R u7 Z1986 7),Z5718,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),Z6882,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z696 78),Z4254,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1434 84),Z5261,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5832 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3200 126),Z7203,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3293 126) 127),(R (R Z7287 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R Z4291 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,(R Z5295 u120 120),Z1553,Z1553⟩,⟨(R Z2236 u108 108),Z5958,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3521,(R (R Z7608 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z915 u114 114),(R Z4446 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨Z2495,(R (R Z6334 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z392 1),Z3754,(R (R Z7837 u44 44) u108 108),(R u1 Z392 1)⟩,⟨Z1088,Z4642,Z1088,Z1088⟩,⟨Z1867,(R Z5614 u120 120),Z1867,Z1867⟩,⟨Z2674,Z6702,Z2674,Z2674⟩⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,⟨(R u121 Z1280 121),(R Z4862 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5757,Z2038,Z2038⟩,⟨(R u57 Z2946 57),Z6959,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R Z7360 u28 28),(R u65 Z34 65)⟩,⟨(R Z780 u14 14),Z4327,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1590,Z5329,Z1590,Z1590⟩,⟨(R Z2342 u125 125),Z6034,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z292,Z3591,(R (R Z7683 u44 44) u108 108),Z292⟩,⟨(R u84 Z997 84),(R Z4492 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,(R (R Z5496 u114 114) u120 120),Z1767,Z1767⟩,⟨Z2530,(R Z6410 u28 28),Z2530,Z2530⟩⟩,⟨⟨Z443,Z3799,Z443,Z443⟩,⟨(R u7 Z1141 7),(R Z4680 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,(R Z5650 u120 120),Z1911,Z1911⟩,⟨Z2735,Z6794,Z2735,Z2735⟩⟩,⟨⟨Z589,Z4199,Z589,Z589⟩,⟨Z1358,(R Z4901 u120 120),Z1358,Z1358⟩,⟨Z2074,(R Z5783 u120 120),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R (R Z7464 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z804,Z4362,Z804,Z804⟩,⟨Z1640,(R Z5370 u120 120),Z1640,Z1640⟩,⟨Z2403,Z6122,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z325 71),Z3633,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u84 Z1014 84),(R Z4543 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R Z2584 u58 58),(R (R Z6518 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z479 78),Z3861,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1197,(R Z4721 u120 120),Z1197,Z1197⟩,⟨Z1957,(R Z5694 u114 114),Z1957,Z1957⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z6859 u44 44) u108 108),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z641,Z4228,Z641,Z641⟩,⟨Z1393,(R Z5232 u120 120),Z1393,Z1393⟩,⟨(R u121 Z2117 121),(R Z5811 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z156,Z3449,Z7520,Z156⟩,⟨(R u65 Z854 65),Z4402,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1678 1),(R Z5412 u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u127 Z2441 127),(R Z6194 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z342 7),Z3696,(R (R Z7787 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1054,Z4594,Z1054,Z1054⟩,⟨Z1831,(R (R Z5574 u114 114) u120 120),Z1831,Z1831⟩,⟨Z2651,Z6602,Z2651,Z2651⟩⟩,⟨⟨Z515,Z3943,Z515,Z515⟩,⟨(R u57 Z1239 57),Z4822,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),(R Z5726 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2865 127),Z6918,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4260,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u84 Z1438 84),Z5268,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2180,(R (R Z5840 u114 114) u120 120),Z2180,Z2180⟩,⟨(R u127 Z3242 127),Z7225,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3306 126),Z7308,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R Z4302 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,(R (R Z5300 u114 114) u120 120),Z1559,Z1559⟩,⟨(R Z2240 u108 108),Z5974,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3546,(R (R Z7627 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z935,(R Z4458 u120 120),Z935,Z935⟩,⟨Z1743,(R Z5470 u120 120),Z1743,Z1743⟩,⟨(R Z2503 u108 108),Z6354,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z402 1),Z3759,(R (R Z7845 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1103,(R Z4652 u114 114),Z1103,Z1103⟩,⟨Z1871,(R Z5626 u114 114),Z1871,Z1871⟩,⟨Z2683,(R Z6738 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4022,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4877 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2047,Z5764,Z2047,Z2047⟩,⟨(R u121 Z2951 121),Z6973,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R (R Z7407 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z790,Z4334,Z790,Z790⟩,⟨(R u127 Z1595 127),(R Z5349 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2377 126),Z6058,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3609,(R (R Z7714 u44 44) u108 108),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z4504 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,(R Z5503 u120 120),Z1773,Z1773⟩,⟨(R u121 Z2550 121),(R (R Z6434 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,⟨(R u71 Z1158 71),(R (R Z4684 u114 114) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1921,(R Z5660 u120 120),Z1921,Z1921⟩,⟨Z2761,(R (R Z6814 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R Z596 u108 108),Z4209,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨(R Z2080 u120 120),Z5792,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3022 57),(R (R Z7023 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R (R Z7484 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u1 Z817 1),Z4374,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1652,(R Z5387 u120 120),Z1652,Z1652⟩,⟨(R Z2425 u63 63),Z6138,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z3644,(R Z7751 u28 28),(R u71 Z329 71)⟩,⟨(R u84 Z1018 84),Z4554,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1814,(R Z5548 u120 120),Z1814,Z1814⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z483 78),Z3866,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1206,Z4773,Z1206,Z1206⟩,⟨(R Z1971 u118 118),Z5700,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6866,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4232 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1425 84),(R Z5244 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2125 121),Z5819,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7148 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3488,(R (R Z7548 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z873,(R Z4412 u120 120),Z873,Z873⟩,⟨(R u65 Z1695 65),(R Z5428 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,Z6210,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z362 71),Z3712,(R (R Z7808 u44 44) u108 108),(R u71 Z362 71)⟩,⟨Z1064,(R Z4610 u120 120),Z1064,Z1064⟩,⟨Z1845,(R Z5581 u120 120),Z1845,Z1845⟩,⟨Z2660,Z6634,Z2660,Z2660⟩⟩,⟨⟨Z523,Z3967,Z523,Z523⟩,⟨(R u57 Z1250 57),Z4834,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2007 71),(R Z5732 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u120 120),(R Z6922 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z710 7),Z4270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R Z5274 u120 120),Z1461,Z1461⟩,⟨Z2187,(R Z5847 u120 120),Z2187,Z2187⟩,⟨(R u127 Z3246 127),(R Z7249 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3257 127),(R Z7255 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4276,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5283,Z1487,Z1487⟩,⟨Z2204,(R (R Z5857 u114 114) u120 120),Z2204,Z2204⟩⟩,⟨⟨(R u84 Z186 84),Z3500,Z7585,(R u84 Z186 84)⟩,⟨(R u84 Z891 84),Z4431,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R Z5451 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6294,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z3719,Z7821,(R u71 Z367 71)⟩,⟨Z1074,(R Z4627 u114 114),Z1074,Z1074⟩,⟨Z1854,Z5596,Z1854,Z1854⟩,⟨Z2665,Z6666,Z2665,Z2665⟩⟩,⟨⟨Z538,Z3990,Z538,Z538⟩,⟨(R u121 Z1268 121),(R Z4843 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2018 71),(R (R Z5740 u114 114) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u54 Z2891 54),(R (R Z6942 u44 44) u108 108),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3322,Z7332,(R u65 Z27 65)⟩,⟨Z764,Z4314,Z764,Z764⟩,⟨Z1580,Z5308,Z1580,Z1580⟩,⟨(R (R Z2318 u46 46) u61 61),Z5998,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z272 u14 14),Z3566,Z7637,(R Z272 u14 14)⟩,⟨(R u84 Z945 84),Z4474,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1759 u114 114),(R Z5482 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2509 57),Z6374,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3773,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4666,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1899,(R Z5639 u114 114),Z1899,Z1899⟩,⟨(R u84 Z2702 84),(R Z6754 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,⟨Z1328,(R Z4890 u114 114),Z1328,Z1328⟩,⟨Z2055,(R Z5771 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R Z7447 u28 28),(R u1 Z44 1)⟩,⟨(R u78 Z797 78),(R Z4346 u114 114),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1614,(R Z5360 u120 120),Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z6082,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3614,(R Z7734 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),Z4523,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1790,(R Z5526 u114 114),Z1790,Z1790⟩,⟨(R u54 Z2566 54),(R Z6454 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,⟨(R u71 Z1169 71),(R Z4699 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1930 54),(R Z5677 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6841 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),Z4216,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1379,Z5218,Z1379,Z1379⟩,⟨(R u57 Z2089 57),(R Z5799 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R (R Z7032 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3430,Z7503,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z4384,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5400 u120 120),Z1659,Z1659⟩,⟨(R u127 Z2433 127),Z6158,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3656,(R Z7761 u28 28),(R u7 Z335 7)⟩,⟨Z1023,(R Z4567 u114 114),Z1023,Z1023⟩,⟨Z1819,(R Z5560 u114 114),Z1819,Z1819⟩,⟨Z2634,(R Z6562 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z493,Z3911,Z493,Z493⟩,⟨(R u84 Z1213 84),(R Z4793 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨Z2838,(R (R Z6878 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z689 78),(R Z4244 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1430,Z5258,Z1430,Z1430⟩,⟨Z2145,(R Z5826 u114 114),Z2145,Z2145⟩,⟨Z3119,Z7176,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3261 u125 125) 127),Z7275,(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4283,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5290,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2213 u44 44),(R Z5866 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3506,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),Z4439,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,Z5456,Z1723,Z1723⟩,⟨Z2488,Z6314,Z2488,Z2488⟩⟩,⟨⟨Z386,Z3737,(R (R Z7828 u44 44) u108 108),Z386⟩,⟨Z1079,Z4634,Z1079,Z1079⟩,⟨Z1863,(R Z5605 u120 120),Z1863,Z1863⟩,⟨Z2669,(R (R Z6690 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨Z544,Z4002,Z544,Z544⟩,⟨(R u121 Z1276 121),Z4852,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),(R Z5747 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6953,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R (R Z7339 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z777,Z4319,Z777,Z777⟩,⟨(R u127 Z1586 127),(R Z5321 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2332,(R (R Z6014 u44 44) u108 108),Z2332,Z2332⟩⟩,⟨⟨Z289,Z3574,(R (R (R Z7648 u28 28) u44 44) u108 108),Z289⟩,⟨(R u84 Z952 84),(R Z4489 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1763 u114 114),Z5489,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2522 57),Z6394,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z4677 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1905,(R Z5644 u120 120),Z1905,Z1905⟩,⟨(R u54 Z2722 54),Z6780,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z583,Z4194,Z583,Z583⟩,⟨(R Z1339 u94 94),(R Z4895 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2067,(R Z5777 u114 114),Z2067,Z2067⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6995 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,(R Z7451 u28 28),(R u65 Z64 65)⟩,⟨Z801,Z4354,Z801,Z801⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5365,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6110,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3619,(R Z7740 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1011 84),Z4534,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1794,Z5533,Z1794,Z1794⟩,⟨(R u54 Z2573 54),(R Z6494 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z476,Z3858,Z476,Z476⟩,⟨(R u71 Z1175 71),(R Z4711 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1937,(R Z5687 u114 114),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6852 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4223,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1390,Z5226,Z1390,Z1390⟩,⟨(R u57 Z2102 57),(R Z5805 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7072 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,Z7511,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z4391,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5406 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,Z6178,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z339 7),Z3670,(R Z7766 u28 28),(R u7 Z339 7)⟩,⟨Z1046,Z4582,Z1046,Z1046⟩,⟨Z1825,(R Z5569 u120 120),Z1825,Z1825⟩,⟨Z2646,Z6582,Z2646,Z2646⟩⟩,⟨⟨Z509,Z3931,Z509,Z509⟩,⟨(R u84 Z1225 84),Z4809,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1987 7),(R Z5719 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2862 127),(R (R Z6897 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4255,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u84 Z1435 84),(R Z5262 u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5835 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),(R Z7205 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7288 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z4292 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5296,Z1554,Z1554⟩,⟨(R Z2237 u108 108),Z5962,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3522,(R (R Z7614 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R Z4447 u114 114),Z917,Z917⟩,⟨Z1735,(R Z5461 u120 120),Z1735,Z1735⟩,⟨Z2500,Z6338,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z396 1),Z3756,(R (R Z7838 u44 44) u108 108),(R u1 Z396 1)⟩,⟨(R u54 Z1089 54),Z4644,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1868 u108 108),(R Z5619 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2677,Z6710,Z2677,Z2677⟩⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,⟨Z1282,(R Z4865 u120 120),Z1282,Z1282⟩,⟨Z2041,(R Z5758 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7379 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u78 Z785 78),Z4328,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1591,(R Z5334 u114 114),Z1591,Z1591⟩,⟨(R Z2344 u125 125),Z6046,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z3593,(R Z7692 u28 28),(R u78 Z293 78)⟩,⟨(R u84 Z998 84),Z4494,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,(R Z5497 u114 114),Z1768,Z1768⟩,⟨(R u121 Z2544 121),Z6414,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z450,Z3800,Z450,Z450⟩,⟨(R u7 Z1146 7),(R (R Z4681 u114 114) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5654,Z1914,Z1914⟩,⟨Z2738,(R Z6796 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z593,Z4200,Z593,Z593⟩,⟨(R Z1363 u28 28),Z5197,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u120 120),(R Z5786 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3018,(R (R Z7012 u44 44) u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R (R Z7470 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z809,Z4364,Z809,Z809⟩,⟨Z1649,(R Z5376 u114 114),Z1649,Z1649⟩,⟨Z2406,Z6126,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z326 71),Z3635,(R Z7746 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1015 84),(R Z4544 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1805,(R Z5539 u120 120),Z1805,Z1805⟩,⟨Z2613,Z6526,Z2613,Z2613⟩⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,⟨Z1202,(R Z4722 u120 120),Z1202,Z1202⟩,⟨Z1961,(R (R Z5695 u114 114) u120 120),Z1961,Z1961⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6861,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z644,(R Z4229 u114 114),Z644,Z644⟩,⟨Z1421,Z5233,Z1421,Z1421⟩,⟨(R u121 Z2119 121),(R Z5814 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7132 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3471,(R Z7522 u28 28),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),Z4408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5415 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),Z6198,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3707,Z7798,(R u7 Z343 7)⟩,⟨Z1056,Z4595,Z1056,Z1056⟩,⟨Z1834,(R Z5575 u114 114),Z1834,Z1834⟩,⟨Z2655,Z6610,Z2655,Z2655⟩⟩,⟨⟨Z518,Z3947,Z518,Z518⟩,⟨(R u57 Z1242 57),(R Z4823 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),Z5727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2866 127),Z6919,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4262,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u84 Z1440 84),Z5269,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2183 u108 108),(R Z5841 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3243 127),Z7227,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7309,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z4303 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,(R Z5301 u114 114),Z1564,Z1564⟩,⟨Z2241,Z5978,Z2241,Z2241⟩⟩,⟨⟨Z247,Z3547,(R (R Z7628 u44 44) u108 108),Z247⟩,⟨(R Z938 u20 20),(R Z4459 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1749,(R Z5475 u114 114),Z1749,Z1749⟩,⟨Z2504,Z6358,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z415 65),Z3760,(R (R Z7849 u44 44) u108 108),(R u65 Z415 65)⟩,⟨Z1105,Z4654,Z1105,Z1105⟩,⟨Z1879,Z5628,Z1879,Z1879⟩,⟨(R Z2689 u20 20),(R (R Z6744 u44 44) u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4026 u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4880 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2048,(R Z5765 u120 120),Z2048,Z2048⟩,⟨(R u121 Z2952 121),Z6975,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨Z791,Z4338,Z791,Z791⟩,⟨(R u127 Z1597 127),Z5350,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2380 126),(R Z6062 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3610,(R (R Z7723 u44 44) u108 108),(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),Z4506,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1779,(R Z5506 u120 120),Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z6438,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z460,Z3825,Z460,Z460⟩,⟨(R u71 Z1161 71),(R Z4686 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1923,(R Z5666 u114 114),Z1923,Z1923⟩,⟨Z2764,Z6815,Z2764,Z2764⟩⟩,⟨⟨(R Z597 u108 108),Z4211,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1370,(R Z5205 u120 120),Z1370,Z1370⟩,⟨(R Z2081 u120 120),(R Z5793 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3032 57),Z7025,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z87,Z3424,Z7489,Z87⟩,⟨(R u1 Z821 1),Z4379,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1654 u94 94),Z5388,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2426 u63 63),Z6142,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z3645,(R Z7752 u28 28),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z4558,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1815,(R Z5553 u114 114),Z1815,Z1815⟩,⟨Z2625,(R Z6546 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u78 Z484 78),Z3868,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1207 u20 20),(R Z4778 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5702 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2825,Z6867,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z682 78),Z4240,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1426,Z5245,Z1426,Z1426⟩,⟨(R u121 Z2126 121),(R Z5820 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7154 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3489,(R (R Z7557 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z881,Z4414,Z881,Z881⟩,⟨(R u65 Z1698 65),Z5431,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R (R Z6218 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z363 71),Z3713,Z7810,(R u71 Z363 71)⟩,⟨Z1067,(R Z4612 u120 120),Z1067,Z1067⟩,⟨Z1847,(R Z5584 u120 120),Z1847,Z1847⟩,⟨Z2661,(R (R Z6638 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,⟨(R u57 Z1251 57),(R Z4835 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2010 71),(R Z5735 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,Z6925,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z713 7),Z4271,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5275,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2188 u108 108),(R Z5850 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3247 127),(R Z7250 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3258 u125 125) 127),(R Z7256 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4278,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z5285,Z1490,Z1490⟩,⟨Z2207,(R Z5858 u114 114),Z2207,Z2207⟩⟩,⟨⟨(R u84 Z187 84),Z3501,Z7587,(R u84 Z187 84)⟩,⟨(R u84 Z892 84),Z4434,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z5452,Z1706,Z1706⟩,⟨(R (R Z2479 u44 44) u64 64),Z6298,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z3722,(R (R Z7823 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1075,(R Z4628 u114 114),Z1075,Z1075⟩,⟨Z1856,Z5599,Z1856,Z1856⟩,⟨Z2666,(R (R Z6674 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z540,Z3994,Z540,Z540⟩,⟨(R u121 Z1270 121),(R Z4846 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),(R Z5741 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u54 Z2894 54),Z6947,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7333 u28 28),(R u65 Z28 65)⟩,⟨Z765,Z4315,Z765,Z765⟩,⟨Z1581,(R Z5310 u120 120),Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),Z6002,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z285,Z3569,Z7641,Z285⟩,⟨(R u84 Z947 84),Z4478,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,Z5483,Z1760,Z1760⟩,⟨(R u57 Z2512 57),Z6382,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4674 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1900,(R (R Z5640 u114 114) u120 120),Z1900,Z1900⟩,⟨(R u84 Z2712 84),(R (R Z6760 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,⟨(R Z1336 u94 94),(R (R Z4891 u114 114) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2057,(R Z5774 u114 114),Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z6983,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R Z7448 u28 28),(R u1 Z45 1)⟩,⟨(R u78 Z798 78),(R Z4347 u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6086 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3615,(R Z7735 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z4529 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z5529 u120 120),Z1791,Z1791⟩,⟨(R u54 Z2567 54),Z6474,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z470,Z3840,Z470,Z470⟩,⟨(R u71 Z1171 71),(R Z4700 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨(R Z2771 u125 125),(R Z6843 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u78 Z626 78),Z4218,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1384,(R Z5219 u120 120),Z1384,Z1384⟩,⟨(R u57 Z2095 57),(R Z5802 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7043 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3433,Z7505,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),Z4386,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5403 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6162,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z336 7),Z3661,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1032,(R Z4568 u114 114),Z1032,Z1032⟩,⟨Z1821,(R Z5563 u120 120),Z1821,Z1821⟩,⟨Z2635,(R Z6566 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,⟨(R u84 Z1219 84),(R Z4796 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1981 7),(R Z5714 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R (R Z6879 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z691 78),Z4246,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1431 84),Z5259,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5828,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3120 u108 108),(R Z7192 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R Z3263 u125 125) 127),(R (R Z7279 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4284,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5292 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2226,(R Z5869 u120 120),Z2226,Z2226⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3517,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z4442,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨Z2489,Z6318,Z2489,Z2489⟩⟩,⟨⟨Z387,Z3739,(R (R Z7829 u44 44) u108 108),Z387⟩,⟨Z1082,Z4636,Z1082,Z1082⟩,⟨(R Z1865 u108 108),(R Z5611 u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,(R (R Z6694 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z545,Z4006,Z545,Z545⟩,⟨(R u121 Z1277 121),(R Z4853 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R Z5750 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6957,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7340,(R u65 Z32 65)⟩,⟨Z778,Z4322,Z778,Z778⟩,⟨(R u127 Z1588 127),Z5322,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2334,Z6018,Z2334,Z2334⟩⟩,⟨⟨(R u78 Z290 78),Z3579,(R Z7650 u28 28),(R u78 Z290 78)⟩,⟨Z958,(R Z4490 u114 114),Z958,Z958⟩,⟨(R Z1764 u114 114),(R Z5494 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u57 Z2524 57),Z6398,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z436,Z3793,Z436,Z436⟩,⟨(R u7 Z1137 7),(R Z4678 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,Z5645,Z1908,Z1908⟩,⟨(R u54 Z2725 54),(R Z6783 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z584,Z4195,Z584,Z584⟩,⟨(R Z1340 u94 94),Z4896,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2069,(R Z5780 u120 120),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3386,(R Z7452 u28 28),(R u65 Z65 65)⟩,⟨Z802,(R Z4358 u120 120),Z802,Z802⟩,⟨Z1637,(R Z5367 u114 114),Z1637,Z1637⟩,⟨Z2401,Z6114,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z322 71),Z3620,(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1012 84),(R Z4541 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1796,(R Z5536 u114 114),Z1796,Z1796⟩,⟨Z2576,Z6506,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z477 78),Z3859,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1182,(R Z4712 u120 120),Z1182,Z1182⟩,⟨Z1951,(R Z5690 u120 120),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6856,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4224,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1391,(R Z5229 u114 114),Z1391,Z1391⟩,⟨(R u121 Z2112 121),(R Z5808 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R (R Z7078 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R Z7512 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),Z4392,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),(R Z5409 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2439 127),Z6182,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R Z7768 u28 28),(R u7 Z340 7)⟩,⟨Z1051,Z4584,Z1051,Z1051⟩,⟨Z1828,(R Z5572 u114 114),Z1828,Z1828⟩,⟨Z2647,(R (R Z6586 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,⟨(R Z1232 u120 120),(R Z4810 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1990 7),(R Z5722 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6905,Z2863,Z2863⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4258,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1436,(R Z5265 u120 120),Z1436,Z1436⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5838 u114 114),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R (R Z7211 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3302 126),(R (R Z7289 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z4294,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,(R Z5298 u114 114),Z1555,Z1555⟩,⟨(R Z2238 u108 108),Z5966,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3524,(R (R Z7619 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,Z4455,Z928,Z928⟩,⟨Z1739,(R Z5467 u114 114),Z1739,Z1739⟩,⟨(R Z2501 u108 108),Z6342,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),Z3757,(R (R Z7843 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R u54 Z1092 54),(R Z4650 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1869 u108 108),Z5621,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2678,Z6719,Z2678,Z2678⟩⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,⟨Z1288,(R Z4870 u114 114),Z1288,Z1288⟩,⟨Z2042,Z5759,Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6971,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R (R Z7384 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u78 Z787 78),Z4330,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u127 Z1592 127),(R Z5337 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2345 u125 125),Z6050,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z296,Z3595,(R (R (R Z7693 u28 28) u44 44) u108 108),Z296⟩,⟨(R u84 Z1000 84),Z4498,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1770,(R Z5500 u120 120),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z6418,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z454,Z3821,Z454,Z454⟩,⟨(R u7 Z1148 7),(R (R Z4682 u114 114) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,(R Z5657 u114 114),Z1919,Z1919⟩,⟨Z2757,(R (R Z6802 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R Z594 u108 108),Z4203,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1364 u28 28),Z5199,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,(R Z5790 u114 114),Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z7016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R (R Z7479 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z811,Z4370,Z811,Z811⟩,⟨Z1650,(R Z5379 u120 120),Z1650,Z1650⟩,⟨Z2408,(R Z6130 u28 28),Z2408,Z2408⟩⟩,⟨⟨(R u71 Z327 71),Z3639,(R Z7749 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1016 84),Z4546,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1808,(R Z5545 u114 114),Z1808,Z1808⟩,⟨Z2619,(R Z6534 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,⟨(R Z1203 u20 20),(R Z4723 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1963,(R Z5696 u114 114),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6864,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z651,(R Z4230 u114 114),Z651,Z651⟩,⟨(R u84 Z1422 84),Z5236,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2121 121),(R Z5817 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3472,(R (R (R Z7527 u28 28) u44 44) u108 108),Z163⟩,⟨Z859,(R Z4410 u120 120),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5420,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2444 127),Z6202,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3708,(R (R Z7799 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1058,(R Z4598 u114 114),Z1058,Z1058⟩,⟨Z1837,(R Z5578 u120 120),Z1837,Z1837⟩,⟨Z2658,(R (R Z6614 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,⟨(R u57 Z1244 57),Z4826,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1996 7),Z5728,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2868 127),Z6920,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z705,Z4263,Z705,Z705⟩,⟨Z1443,(R Z5271 u114 114),Z1443,Z1443⟩,⟨(R Z2185 u108 108),(R Z5844 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3244 127),(R (R Z7244 u44 44) u108 108),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R Z7310 u28 28),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),(R Z4304 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,(R Z5304 u120 120),Z1574,Z1574⟩,⟨Z2295,Z5986,Z2295,Z2295⟩⟩,⟨⟨(R Z268 u14 14),Z3550,(R Z7633 u28 28),(R Z268 u14 14)⟩,⟨(R Z940 u20 20),Z4462,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z5476,Z1751,Z1751⟩,⟨(R Z2505 u108 108),(R Z6362 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z4658,Z1108,Z1108⟩,⟨Z1893,(R Z5629 u120 120),Z1893,Z1893⟩,⟨(R Z2691 u20 20),Z6750,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4027 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4883 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2050,Z5766,Z2050,Z2050⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R (R Z7419 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z794,Z4339,Z794,Z794⟩,⟨(R u127 Z1598 127),Z5352,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2382 126),Z6066,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3611,(R (R Z7727 u44 44) u108 108),(R u7 Z310 7)⟩,⟨(R u84 Z1004 84),Z4515,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1782,(R Z5515 u114 114),Z1782,Z1782⟩,⟨(R Z2556 u114 114),Z6442,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R Z461 u14 14),Z3830,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1163 71),(R Z4687 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,(R Z5669 u120 120),Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),Z6818,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z598 u108 108),Z4212,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨(R Z2082 u120 120),Z5794,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3033 57),Z7026,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z88,Z3425,(R Z7491 u28 28),Z88⟩,⟨(R u1 Z823 1),Z4380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u94 94),(R Z5391 u114 114),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2427 u63 63),Z6146,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z3647,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u84 Z1020 84),Z4559,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1816,Z5555,Z1816,Z1816⟩,⟨Z2629,(R Z6550 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u78 Z485 78),Z3875,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1208 u20 20),(R Z4781 u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z1974 u118 118),Z5703,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2826,(R (R Z6870 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u78 Z683 78),(R Z4241 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1427,Z5247,Z1427,Z1427⟩,⟨(R u121 Z2128 121),(R Z5823 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,(R (R Z7163 u44 44) u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3491,(R (R Z7561 u44 44) u108 108),(R u84 Z181 84)⟩,⟨Z882,Z4416,Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5437 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6226,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z364 71),Z3715,(R (R Z7812 u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1070,Z4614,Z1070,Z1070⟩,⟨Z1848,Z5589,Z1848,Z1848⟩,⟨Z2662,Z6646,Z2662,Z2662⟩⟩,⟨⟨Z526,Z3983,Z526,Z526⟩,⟨(R u57 Z1253 57),Z4838,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2012 71),Z5736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,Z6926,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z714 7),Z4272,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5277,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,(R Z5853 u114 114),Z2189,Z2189⟩,⟨(R u127 Z3254 127),(R Z7252 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37772 ok37772)
