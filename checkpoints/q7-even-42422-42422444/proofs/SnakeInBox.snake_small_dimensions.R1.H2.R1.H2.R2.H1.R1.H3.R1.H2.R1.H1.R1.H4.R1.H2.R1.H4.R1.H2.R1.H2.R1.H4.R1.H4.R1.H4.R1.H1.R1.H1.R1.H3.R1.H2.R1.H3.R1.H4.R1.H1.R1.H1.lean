import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s43101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 891809487940616224) (lf 57349)) (node (lf 2886000675) (lf 7822284272944942678060) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 1008922871206674504) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 1103503965503078436) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740205143286557491204) (lf 100064886849590) (lf 891820490707484740) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 1008905279020531764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 1008922872817385556) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 981902375571374166) (lf 14026940553) (lf 14026940553)) (node (lf 12953460881) (lf 918834386655871030) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1103464381204840456) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 936823494652723208) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 7822284261949826400280) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629418) (lf 119853881704506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1130534358286712852) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408193) (lf 675621313871790100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204357) (lf 3539327) (lf 7305703376888051138596) (lf 1204357)) (node (lf 10773132750418740527108) (lf 918828890037256236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 119855223881800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 137999850078246) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270329483274) (lf 119855827861562) (lf 7674737355146901635140) (lf 9887797121270329483274)) (node (lf 95119232770189) (lf 963869283149594676) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 981902374564741206) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 1130517868967493702) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 123154362843232) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 100062672486454) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1103489669972656136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 891813890416492552) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 918817893578801176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638576148527) (lf 963875879145504832) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 134700241453078) (lf 1843421) (lf 1843421)) (node (lf 3424585) (lf 7231889370199221420052) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 83571944226840) (lf 101166210547750) (lf 1409359877)) (node (lf 12282290339) (lf 981879285223211052) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 954875279242330188) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 1130507971886301232) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 954868683447631936) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 98964100399156) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1008926170412744794) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438225983) (lf 138003608223832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408773) (lf 9060728938) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 105561169854522) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951430) (lf 137998104789004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211559) (lf 891787498916200456) (lf 3211559) (lf 3211559))) (node (node (lf 120958896734348) (lf 981868290106933272) (lf 120958896734348) (lf 120958896734348)) (node (lf 175926223028272) (lf 954868680964603968) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 1130525562596212762) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424597) (lf 693636811892932630) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 94566053412875) (lf 7305766430581369323562) (lf 13221666949)) (node (lf 12416491657) (lf 98960878813236) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 112158642569292) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 138001998348358) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 123151745351687) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 8043645207327418089526) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 123153758863456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3350935) (lf 7674512142180183867400) (lf 3350935) (lf 3350935))) (node (node (lf 118209782210711) (lf 810731502521712664) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 112157031759930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1130485979774369812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391797) (lf 909804095509102604) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 810742498040643628) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 105560230625344) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 138003608223776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408225) (lf 7305793441184017317910) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 12348751904) (lf 548869)) (node (lf 11208532131) (lf 864785693569187884) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 116556688949320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181459523) (lf 1130500274633703462) (lf 7181459523) (lf 7181459523))) (node (node (lf 106507) (lf 1008906381149601846) (lf 936857586492899398) (lf 106507)) (node (lf 94569476931722) (lf 98964502806580) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301381) (lf 116556286427220) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 1103492972534120516) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 117654589980683) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 137997836353544) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260687) (lf 738665111585325064) (lf 3260687) (lf 3260687))) (node (node (lf 101715094446217) (lf 864774698452910104) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 123153758814266) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 1130494776001740822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 891794094777696276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 112159246352395) (lf 891802892078989348) (lf 1204359)) (node (lf 12148121765) (lf 954857687056285740) (lf 12148121765) (lf 12148121765)) (node (lf 113263053914246) (lf 123153356161096) (lf 113263053914246) (lf 113263053914246)) (node (lf 58830516477995) (lf 134702523826218) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11610988677) (lf 6711361547) (lf 999906875724726340) (lf 11610988677)) (node (lf 846773498580123788) (lf 8265123228703135580212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 1008923971389489238) (lf 7449731143) (lf 7449731143)) (node (lf 25233924184) (lf 1130525565549002822) (lf 25233924184) (lf 25233924184))) (node (node (lf 46732801122323) (lf 123154631475296) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856916) (lf 100064014680118) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 1103492968507588616) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 1071957875511640072) (lf 3244315) (lf 3244315))) (node (node (lf 14698111123) (lf 954846690597830680) (lf 14698111123) (lf 14698111123)) (node (lf 96111964126363120197550110) (lf 105561169920064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 137999044313114) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 101165002588180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 882796792335859750) (lf 2483134469)) (node (lf 12416508069) (lf 94564845912108) (lf 12416508069) (lf 12416508069)) (node (lf 12101460473106039078920) (lf 963882477289128012) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13503584176538449985582) (lf 1130514568956166192) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302673) (lf 105560230330375) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 864791188308705334) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 119854821310554) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105569) (lf 5534653800828964536328) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 774702703623634968) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 117653516124218) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553853078) (lf 1130500272888872972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162411) (lf 8191291192222633558024) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 1008889887871205400) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 963875880085143616) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 138000118136864) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359063) (lf 7305649325995941199894) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 918833289358835764) (lf 882802289893998640) (lf 188423)) (node (lf 1515697) (lf 98962892079156) (lf 1515697) (lf 1515697)) (node (lf 981897982156300426) (lf 8043744303011894837332) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1666396739890462770) (lf 16443179096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 9060565064) (lf 3288473613) (lf 3288473613)) (node (lf 1369129474381430800) (lf 864791192469504054) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704933443) (lf 8053899364) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 6493929528659879837704) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551489900678) (lf 819738699897421848) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 1008922871206674490) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 1130494775867523092) (lf 48933972287513) (lf 48933972287513)) (node (lf 3359031) (lf 747674509863337996) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 819749695013699628) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 105561170198592) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 1103478676735262756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391845) (lf 8191246163922941165590) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 909835981346619424) (lf 286731)) (node (lf 11476983971) (lf 981879282807144492) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366468) (lf 117654589980744) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029808365639) (lf 1130507971215212582) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155211) (lf 100064887128118) (lf 114361558040656) (lf 1155211)) (node (lf 26941055131661) (lf 918833287144243252) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769868) (lf 116556689096788) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 134703328460868) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 119853613269003) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 963870382929657910) (lf 3557187603) (lf 3557187603)) (node (lf 12544182333624451366932) (lf 1130494775062216712) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 981868287690866712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 8456536122) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029609626) (lf 138001058545686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342661) (lf 7305649324896429572116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 774702707851493400) (lf 828759099599880230) (lf 1335435)) (node (lf 810742502000967812) (lf 963864885103083564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8456536136) (lf 44535120453701) (lf 44535120453701)) (node (lf 827469) (lf 1130512369530224682) (lf 827469) (lf 827469))) (node (node (lf 139271) (lf 9329000506) (lf 999907975236354118) (lf 139271)) (node (lf 3288719403) (lf 1008905279289163828) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 117655798054998) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 138002265997386) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 8053882891) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 105557948629050) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 134699301928968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211553) (lf 8191210127429340741640) (lf 3211553) (lf 3211553))) (node (node (lf 12684845197) (lf 8043744270026546003992) (lf 12684845197) (lf 12684845197)) (node (lf 864796144030826654) (lf 8265060184905422045248) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034719) (lf 1130500273828397082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178833) (lf 8781532965983954173972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 8781541983078813581350) (lf 9463472261)) (node (lf 11879637129) (lf 94565114363948) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 981896877006602316) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958097) (lf 138000521166896) (lf 1958097) (lf 1958097))) (node (node (lf 1433739) (lf 105562445381696) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 119854821359706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 8264916047727113371672) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 6845694010) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 1130511268005314572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 83571340247064) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151792) (lf 981890278594658368) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008928926708973774) (lf 138001460477984) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277145) (lf 765694405930991638) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 98962757812235) (lf 909823887658270768) (lf 1237127)) (node (lf 1400875) (lf 8043645206227906461748) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 963886876543598676) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 138004682702958) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 112159515148364) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 1008906378532159542) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 8456700004) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 7674521149379438624776) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 83567716024344) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1008923970718318650) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 1130507970007253012) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522871) (lf 101164465717260) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808763408) (lf 864785690750566444) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 981896874993221704) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 1130507971080994852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457383) (lf 101165405241370) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 828753601907441700) (lf 548899)) (node (lf 8338730055520019054755) (lf 94566053642284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1008926169741606984) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427854647335) (lf 1130512369261789222) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 105557411708939) (lf 882809986475393086) (lf 1155085)) (node (lf 26941055082509) (lf 954862085102796852) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8265123247394833252438) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1103512763743715396) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 119855828156506) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1008906378800791606) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 134702523547656) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 7674638242969750470664) (lf 3162391) (lf 3162391))) (node (node (lf 50029859659795) (lf 83569997840408) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738356244527) (lf 8053932090) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853197) (lf 1103490770423824406) (lf 14832853197) (lf 14832853197)) (node (lf 3260743) (lf 7231871355800711905300) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 963853892201398296) (lf 882806693175001126) (lf 1597603)) (node (lf 10846928735012479320070) (lf 981879283478380588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 8456585288) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 9060728890) (lf 999913472794493008) (lf 385035)) (node (lf 3154468903) (lf 98962892423220) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 117655798104150) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 138002668650576) (lf 2007261) (lf 2007261))) (node (node (lf 12147957909) (lf 9060679782) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 1008911876090232890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 1103512759717183496) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195173) (lf 8191237149027105013768) (lf 3195173) (lf 3195173))) (node (node (lf 120956615032972) (lf 963853891194765336) (lf 120956615032972) (lf 120956615032972)) (node (lf 864796144030826654) (lf 918839885556187200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451415) (lf 1130512368456482842) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293521) (lf 8781559987581718446100) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 94567060553772) (lf 1071947978161979430) (lf 10000375941)) (node (lf 1368201) (lf 94566456688684) (lf 1368201) (lf 1368201)) (node (lf 99740291179273090748661770) (lf 1008918474770874444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1712305) (lf 134702926594110) (lf 1712305) (lf 1712305))) (node (node (lf 1695879) (lf 117653516124167) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 100063611666486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 123152416669792) (lf 15101206733) (lf 15101206733)) (node (lf 3252619) (lf 666607513789169672) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 774702707247513624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 954875276826345530) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 134699570364428) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 83570937643032) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1008911876358930496) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 138002265882656) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162463) (lf 936849887629803542) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852209157) (lf 98964099989515) (lf 909831590682116158) (lf 40133852209157)) (node (lf 58827831894059) (lf 864790092957876276) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996941) (lf 981901275053113428) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 1130514569895690302) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1008922871206674443) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 100064014434358) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 1103458883646619656) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 101164196823048) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 83569997725720) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 117656200593466) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232909905947) (lf 1130514567077117972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244351) (lf 6272568606372032331796) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 94564711350316) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 112158239719496) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 1130514568150859812) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309935) (lf 936839987327189024) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 96762929217568) (lf 90117)) (node (lf 3422871587) (lf 7896071249239915102252) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 116554944118856) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740205143287027277830) (lf 918834388870463542) (lf 936856486981271620) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 98962757976116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 1008922873220038740) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 1581233) (lf 918834387998048310) (lf 1581233) (lf 1581233)) (node (lf 8043744303020015894674) (lf 1130485978969063432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162383) (lf 74772696530952) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 8043645190834743672856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 119855223881786) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1130488178931875862) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440961) (lf 8781325800401094754324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335429) (lf 83571943604235) (lf 792723700276658212) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8265096202707324796972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 123152013983816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181459499) (lf 1130525563401519142) (lf 7181459499) (lf 7181459499))) (node (node (lf 11611021453) (lf 119856096297018) (lf 891820484265033796) (lf 11611021453)) (node (lf 97318390243469) (lf 963869283418030132) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 981902374967394390) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 134703462678598) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 123154362876000) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 100063612010550) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 1130511267736879112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326231) (lf 909828288926007304) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426501148682) (lf 918817894920978456) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823216705591) (lf 981890277923422272) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 137998776336406) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 7231916391796985692180) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 83571944243224) (lf 999900283486847014) (lf 2483101701)) (node (lf 12282355879) (lf 1008900881242652716) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 954875279644983372) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 1103489672657010736) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 981890277923356679) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 98964100431924) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1008926171352268890) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 134706147213400) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14295670933) (lf 9329164394) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 105561572507706) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1130493675819008012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227943) (lf 8191246156226359771144) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1008889886126374936) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 954868681233039424) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424664121374) (lf 1130534358689366042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473749) (lf 101165136347158) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 94567329103916) (lf 882806693846089776) (lf 13221798021)) (node (lf 1515685) (lf 981883680853540916) (lf 1515685) (lf 1515685)) (node (lf 981897982156300482) (lf 112157300408396) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 811091) (lf 138002266783818) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 123154362794056) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430828) (lf 864791190724673590) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 123153356243040) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 666607517547266056) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 810731502924365848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 112157300195386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 137998641659924) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 76971719786508) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 810742499382820908) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 105561170149440) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 138004682096672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440993) (lf 882787996242837526) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3473785) (lf 891820483057057824) (lf 155655)) (node (lf 11476967587) (lf 864785694911365164) (lf 11476967587) (lf 11476967587)) (node (lf 112163408068740) (lf 981902372551442504) (lf 112163408068740) (lf 112163408068740)) (node (lf 15235301538) (lf 134702523793446) (lf 15235301538) (lf 15235301538))) (node (node (lf 221195) (lf 1008906381418037302) (lf 108863999901766) (lf 221195)) (node (lf 95668988559498) (lf 7822338320538517733428) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724033677) (lf 116556689080404) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 1130514570298343492) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 117656804851798) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 954863184614424630) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1103472077786349576) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 864774699795087384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 6845923386) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1130496975025029142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 909808493555613716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 117656804573195) (lf 936838888352776228) (lf 1335431)) (node (lf 11611185285) (lf 8043744281021662281772) (lf 11611185285) (lf 11611185285)) (node (lf 117661100425350) (lf 123153758814280) (lf 117661100425350) (lf 117661100425350)) (node (lf 876645) (lf 138001058709546) (lf 876645) (lf 876645))) (node (node (lf 13758472325) (lf 9060532282) (lf 1071964470836396100) (lf 13758472325)) (node (lf 846771849111306380) (lf 981883681524891700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 1008923972329013334) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 1130534361642156102) (lf 2056411) (lf 2056411))) (node (node (lf 46732801155093) (lf 6845923339) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 100063612059702) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 1130514566271811592) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 7305766411889671651336) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 954846690732048408) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608856825886) (lf 105561572573248) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260747) (lf 7305793440084505690132) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 7453376409769309945894) (lf 4630618117)) (node (lf 11208532105) (lf 94565114347564) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 963882477557563468) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 1103496269726875696) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 105560230330379) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 100060390441014) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 119855223963738) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105537) (lf 630578716770140168) (lf 2105537) (lf 2105537))) (node (node (lf 30238247673875) (lf 7822194189957278826520) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957911) (lf 119852807815226) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 134702523580428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 999873890375893000) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 83569729634328) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118384) (lf 963875880219361344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025162911) (lf 138000520839200) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490135) (lf 738672808166719510) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 7453376415266868084784) (lf 319495)) (node (lf 1450121) (lf 98963160514612) (lf 1450121) (lf 1450121)) (node (lf 981896882577490058) (lf 8265105231896812109908) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023669) (lf 16845832280) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 112156897542151) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381414416) (lf 954863182198407222) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933395) (lf 8456552548) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 828744803935240200) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 7822239225953552613400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 116554944118842) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 1130496974890811412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408183) (lf 7305703363693911605260) (lf 3408183) (lf 3408183))) (node (node (lf 53328528744465) (lf 819749696892747820) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235342531) (lf 105561572851776) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738332016672) (lf 1130500274499485732) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457381) (lf 936831191771381782) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 936857579513495584) (lf 548875)) (node (lf 15235080355) (lf 1008900880974020652) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 117654858416200) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 1103489671985922086) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 100064618807350) (lf 122058139484248) (lf 1269899)) (node (lf 3288703019) (lf 8265096207105371308084) (lf 3288703019) (lf 3288703019)) (node (lf 990904631520952460) (lf 116556286476372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 138001863344196) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 119853881704455) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 963870384271835190) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130496974085505032) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 747672310840082440) (lf 3227925) (lf 3227925))) (node (node (lf 101165338640520) (lf 1008889885857742872) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548461) (lf 7114375226) (lf 1548461) (lf 1548461)) (node (lf 9224362949183415074970) (lf 1130507970141470742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 6272640663966070390804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 864774700399067160) (lf 7305703377987562766374) (lf 1597579)) (node (lf 1368103) (lf 963864885371519020) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7114375240) (lf 48933166964805) (lf 48933166964805)) (node (lf 827437) (lf 1130514568553513002) (lf 827437) (lf 827437))) (node (node (lf 253969) (lf 9060679738) (lf 1071965570348023878) (lf 253969)) (node (lf 3288719399) (lf 1008905279691817012) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 117656200708182) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 1130525565817438282) (lf 2105589) (lf 2105589))) (node (node (lf 12147925139) (lf 9329115236) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 918839882200645690) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 137997836812296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 12684796045) (lf 8265105198911463276568) (lf 12684796045) (lf 12684796045)) (node (lf 105565935550638) (lf 918839883811356736) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701911) (lf 138001058578458) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211601) (lf 7674737328758622568468) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 1008900883591462956) (lf 909818390100131878) (lf 10000343173)) (node (lf 1450151) (lf 94566456541228) (lf 1450151) (lf 1450151)) (node (lf 58829979639883) (lf 981896877409255500) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958065) (lf 1103503966308384816) (lf 1958065) (lf 1958065))) (node (node (lf 1695883) (lf 105562176995392) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 100062269489206) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632368042000) (lf 119855224012890) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 774702705502683160) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7114129466) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1130512367516958732) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326251) (lf 6272559594774731063308) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 83569998086168) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 981890278728876096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8265145767599913156766) (lf 134703328296992) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342681) (lf 7305703369191469744150) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 98965107064884) (lf 936845485422542896) (lf 1368199)) (node (lf 32438747504683) (lf 864790091213045812) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448843) (lf 963886876946251860) (lf 5436448843) (lf 5436448843)) (node (lf 2056439) (lf 1103489673596534846) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 963886877550231636) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 100062269603894) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 8053932134) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 675614716802023432) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 981868287690752024) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 117654455763002) (lf 12953526453) (lf 12953526453)) (node (lf 66526426767385) (lf 1103489670777962516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3359035) (lf 7305766414088694906892) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884619280) (lf 94562832302124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734143692867) (lf 1008918473160097864) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564942032) (lf 1103489671851704356) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162479) (lf 891802890870751264) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7305658340891777351716) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 94566456295468) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 119853479051336) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 1130514568285077542) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887652990688889487364) (lf 105562444922938) (lf 7674737351848366751806) (lf 9887652990688889487364)) (node (lf 3288703013) (lf 8043744285419708792884) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 981902373222563926) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 1130534361507938372) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 119856096591962) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1008906379203444790) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 138001058430984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211543) (lf 792708307113869320) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 83570937364504) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8456585274) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810651) (lf 1130512368188047382) (lf 1810651) (lf 1810651)) (node (lf 3293511) (lf 7453232284685629177876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 981868290710913048) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 981879283612598316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 8456699976) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647175) (lf 9329164346) (lf 647175) (lf 647175)) (node (lf 4228243499) (lf 98963160858676) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 117656200872022) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 1130525566220091472) (lf 2007229) (lf 2007229))) (node (node (lf 14295441557) (lf 9060728934) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424645268) (lf 105559827677242) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1130534357481406472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227941) (lf 8781532959386884407304) (lf 3227941) (lf 3227941))) (node (node (lf 120958896783508) (lf 963853891597418520) (lf 120958896783508) (lf 120958896783508)) (node (lf 105015575691422) (lf 7896161332227578953792) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825364451407) (lf 1130514567479771162) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342673) (lf 936830092259754004) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 94565113888779) (lf 855785095679164458) (lf 11074117765)) (node (lf 12416589989) (lf 819754093060210740) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385855918090) (lf 112157031956556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140753461969072) (lf 138001461477438) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433759) (lf 117656804573256) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 100064014319670) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 123153356193888) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 828743704423596040) (lf 3285391) (lf 3285391))) (node (node (lf 118208171548823) (lf 810731500642664472) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 981896874993221690) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 1103503963892465676) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260721) (lf 7305586270103599759372) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 83571340296216) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1008911876761583680) (lf 5033730115) (lf 5033730115)) (node (lf 1004422578034032798) (lf 138002668584992) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211615) (lf 101165136805910) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9739988966106397196292) (lf 98965375615028) (lf 936853188446388286) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 954862082686779444) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 981901275455766612) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 116554944118791) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7896125297933001785398) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1130480481410842632) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 882780298318970888) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 83571339903000) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115755) (lf 1008926169741606970) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 1130517865612050452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 828744804740546580) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 94564845568044) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 112158642372680) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668560) (lf 1103496268921569316) (lf 140752589668560) (lf 140752589668560)) (node (lf 3482023) (lf 91265370996768) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 108863999754272) (lf 155653)) (node (lf 6644097059) (lf 8043645201829859950636) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 116555346772040) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 1130534359360454692) (lf 7181492323) (lf 7181492323))) (node (node (lf 10268844169) (lf 954863185889493046) (lf 107764488273988) (lf 10268844169)) (node (lf 783720904639398026) (lf 98963160629300) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849541) (lf 116555078467668) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 1103490773510832196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1008923970718318603) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 8265096208204882935862) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 7305649318299359805448) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462613) (lf 864774698050256920) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414164371814563866) (lf 123152013983802) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350219) (lf 137998775877654) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506497) (lf 765693303332274196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 101166076330020) (lf 1597573)) (node (lf 11611185315) (lf 954857685714108460) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 123152148201544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 1130534359494672422) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758505101) (lf 123154362794042) (lf 8191246189211708604484) (lf 13758505101)) (node (lf 103915460010125) (lf 963869284357554228) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 1008923970986836054) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 138001997561926) (lf 25233924214) (lf 25233924214))) (node (node (lf 1220629) (lf 123154362990688) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 100064014663734) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1103490769484300296) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 936849886690279432) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 7896161310237346398232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 1008911876090298432) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 1130525562327777302) (lf 1810645) (lf 1810645)) (node (lf 3490121) (lf 7453277320681902964756) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 83571944390680) (lf 1071957877524906022) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008900881645305900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460473106039095364) (lf 8043744298613848326220) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291503) (lf 1103490772168654896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 1008911878976176192) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 98964503085108) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 1008926171754922074) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640382) (lf 138004682096728) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136283269) (lf 9060728952) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 112155286896698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 1130494775330652172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260711) (lf 909801897425715208) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 1008889886529028120) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 954868682172563520) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424395685918) (lf 137999715434528) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490133) (lf 891795194289324054) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 94566456066055) (lf 101166881636400) (lf 1105927)) (node (lf 1351817) (lf 1008905279020417076) (lf 1351817) (lf 1351817)) (node (lf 8043708269824413548682) (lf 112158239965260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 134704134553680) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 9060515912) (lf 1140957193) (lf 1140957193)) (node (lf 1369121227842879504) (lf 864791191127326774) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 123153759010912) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 675614713043927048) (lf 3514795) (lf 3514795))) (node (node (lf 7895918115861830975622) (lf 810731503863889944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 112158642372666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1103472078591655956) (lf 53332287332377) (lf 53332287332377)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485))) (node (node (lf 999903581552459926) (lf 819749694074175532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235326147) (lf 105561572802624) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1130494776941264932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 7674737329858134196246) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286727) (lf 3506553) (lf 936856480001851424) (lf 286727)) (node (lf 12013838499) (lf 954857684640268332) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 1008923970718318664) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778560549) (lf 138001058676774) (lf 6778560549) (lf 6778560549))) (node (node (lf 352267) (lf 100064887078966) (lf 1071965575314260038) (lf 352267)) (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 116555346919508) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523817079) (lf 1103496271069052996) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 1008926172627337306) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 8043744286519220420662) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 1130493675550572552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 7231871349203642138632) (lf 3326223) (lf 3326223))) (node (node (lf 84122707067016) (lf 954846689523990552) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581245) (lf 7114358842) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227973) (lf 81369766297620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 999889283538681892) (lf 1597575)) (node (lf 12148056197) (lf 8265105209906579554348) (lf 12148056197) (lf 12148056197)) (node (lf 117661570228358) (lf 7114358856) (lf 117661570228358) (lf 117661570228358)) (node (lf 876621) (lf 1130507971483648042) (lf 876621) (lf 876621))) (node (node (lf 13758734477) (lf 7114014727) (lf 936857580050448454) (lf 13758734477)) (node (lf 846773498580074636) (lf 981883681927544884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 117654590095446) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 1130517869235929162) (lf 2105595) (lf 2105595))) (node (node (lf 46732801122309) (lf 8053882887) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347742228) (lf 100064014712886) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 1103496267042521096) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 7674701293364533772296) (lf 3293467) (lf 3293467))) (node (node (lf 10403094669) (lf 954846691000483864) (lf 10403094669) (lf 10403094669)) (node (lf 96114251527134608588390430) (lf 7822338327135587500096) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 1130494776270176282) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293515) (lf 7453367392674450538516) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 963864887317676076) (lf 7674737338654227218470) (lf 2483200005)) (node (lf 1368229) (lf 94566053871660) (lf 1368229) (lf 1368229)) (node (lf 50033081294923) (lf 981896875664425036) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040706222) (lf 1130517867491098672) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695889) (lf 105562445267008) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 918834384642457654) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 119853881802842) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248821441) (lf 828739306377019400) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 7895981166252251250712) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 123151745351738) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 138001058463756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244331) (lf 1071931485487562760) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 83569998069784) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 963875880487796800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 122610245099727) (lf 16845832224) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178841) (lf 828753600967917590) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 1008905281637974068) (lf 7674737344151785357360) (lf 581639)) (node (lf 1515657) (lf 864790089333997620) (lf 1515657) (lf 1515657)) (node (lf 981897982089117834) (lf 963886875201421396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056437) (lf 138003608961118) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 112157300195335) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 963870381587365942) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 8053932132) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 7231799291609604079624) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 819738701776470040) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 116556688949306) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 1130500273425743892) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 792710506137124876) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 819749697295401004) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 105561572966464) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 134702523777060) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359079) (lf 7305649328194964455450) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 108857557303328) (lf 286739)) (node (lf 12013887651) (lf 94564711465004) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 117655797940296) (lf 47833655337027) (lf 47833655337027)) (node (lf 65428391780423) (lf 1130511269750145062) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 100064887242806) (lf 130854232637528) (lf 1400971)) (node (lf 24741897609229) (lf 954862083760619572) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 116556689129556) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 1103503967650562116) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 119856096428122) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 981884781439172662) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257522401300) (lf 1103478674856214536) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 7231916385199915925512) (lf 3277077) (lf 3277077))) (node (node (lf 101165338624136) (lf 83569595187224) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564735) (lf 8053899322) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1103489670912180246) (lf 15101305051) (lf 15101305051)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 83571943997464) (lf 792724799788285990) (lf 1335443)) (node (lf 30239724199971) (lf 963864886311043116) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 8456552520) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 1130517867088445482) (lf 630829) (lf 630829))) (node (node (lf 385041) (lf 8053538827) (lf 999910174259609674) (lf 385041)) (node (lf 4228259887) (lf 1008905280631341108) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 117654858547286) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 1130534361910591562) (lf 2105565) (lf 2105565))) (node (node (lf 14295408787) (lf 7114375175) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 954868679756480570) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 1103503963624030216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277089) (lf 7674728314962298044424) (lf 3277089) (lf 3277089))) (node (node (lf 14832279693) (lf 963853889852588056) (lf 14832279693) (lf 14832279693)) (node (lf 105565935550622) (lf 918839883945574464) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701903) (lf 1130507970409906202) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244369) (lf 891794095985967124) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 94564711235591) (lf 936839987864404006) (lf 11074084997)) (node (lf 12416508041) (lf 94566053920812) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 1008918473428697164) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040730801) (lf 1130525564072607792) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302663) (lf 105561572507659) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 100062403706934) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 119855224127578) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 630578720528236552) (lf 3219847) (lf 3219847))) (node (node (lf 84023517438318590189256710) (lf 774702705905336344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 8053653562) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1130514566540247052) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178801) (lf 7231790286609372577804) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 83570937610264) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620096901296) (lf 981890278997311552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008928926708973726) (lf 138001863180320) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359067) (lf 792716003695263766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 98965375500340) (lf 999895880608448560) (lf 1630343)) (node (lf 58827026571307) (lf 864790091347263540) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 8265123246295321624660) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1130511271360757822) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 1008922871206674439) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 100062672257078) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 8456700006) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 8191029983444245594120) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 1008889885857628184) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 117654589980730) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1103490770289606676) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3391803) (lf 855760900920426508) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225552) (lf 981879282807029804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 112156897542216) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 1130511269615927332) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244399) (lf 101166210138144) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 747687704002871332) (lf 1106053)) (node (lf 55528894275619) (lf 918828888695078956) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 119853881704520) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 1130517866820010022) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887797105876965343236) (lf 116557561364538) (lf 891817185730150462) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 981902373356781654) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1130514570432561222) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 123154362826848) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 1008906380142968886) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 1103486371437723656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227927) (lf 855785093397463048) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 83571340017688) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 8456699962) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 8781397857995132813332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1008889888475185176) (lf 909828290939273254) (lf 1089541)) (node (lf 10847144912193109417990) (lf 981879283881033772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 954875277900152908) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 134702523875376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 105557948628999) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 98964100382772) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1008926170010091610) (lf 16040714439) (lf 16040714439)) (node (lf 1810621) (lf 1130534362313244752) (lf 1810621) (lf 1810621))) (node (node (lf 117110136316053) (lf 8456552459) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 105559961894970) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130485979237498892) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309861) (lf 7453376393276635529224) (lf 3309861) (lf 3309861))) (node (node (lf 120958896783500) (lf 8265123213309972791320) (lf 120958896783500) (lf 120958896783500)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 69825364418639) (lf 1130517866014703642) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375445) (lf 999880487445659668) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 94567328989228) (lf 882806693443436586) (lf 13221601413)) (node (lf 11879620745) (lf 819754094939258932) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 112157300392012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 134703329247300) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 117653516124171) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 864791188845625398) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 123153758847072) (lf 14027432081) (lf 14027432081)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 7822230218754297856024) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 1008918473160097850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 1130525561656688652) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309873) (lf 675616915825278988) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 83571340410904) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1008911877701107776) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 16442392608) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 7305766419586253045782) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886734902) (lf 104465953390654) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 963869282075738164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448781) (lf 1008922871475208276) (lf 5436448781) (lf 5436448781)) (node (lf 2056371) (lf 134702925807678) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 116557293224020) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 8043699250522946633782) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 1103463281693196296) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 891787497707929608) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233365) (lf 864774696171208728) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 119853479051322) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 134700107235348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 94565114003500) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 963886874261880904) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 1130517866685792292) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359091) (lf 93464394285088) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 114361557975072) (lf 286725)) (node (lf 3422904355) (lf 864785693166534700) (lf 3422904355) (lf 3422904355)) (node (lf 116561924366530) (lf 116556286296136) (lf 116561924366530) (lf 116561924366530)) (node (lf 6913024035) (lf 1130496976098770982) (lf 6913024035) (lf 6913024035))) (node (node (lf 684626317392527492) (lf 981884783653765174) (lf 1071964475802632260) (lf 684626317392527492)) (node (lf 95669055742090) (lf 98964100153396) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713566560397) (lf 116555346903124) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1130512371275055172) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 117656804704342) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 954863183272247350) (lf 12953460881) (lf 12953460881)) (node (lf 48933972369429) (lf 134699301470216) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244303) (lf 7674584199774221926408) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 864774698184474648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414162721943142426) (lf 123153356161082) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 1130493676490096662) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522881) (lf 101165002129428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 105562176487435) (lf 7674737337554715590692) (lf 1138823)) (node (lf 12148056227) (lf 954857686116761644) (lf 12148056227) (lf 12148056227)) (node (lf 963883583311200390) (lf 123152416637000) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076604459) (lf 1130500274902138922) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 123154631229498) (lf 936856480538820676) (lf 112711552868493)) (node (lf 846773498580123812) (lf 963869284760207412) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 1008923971121053782) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 1103503967784779846) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29138736029715) (lf 123154363039840) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 100062672502838) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775721031) (lf 1130512367248523272) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 101164197281800) (lf 3195163) (lf 3195163))) (node (node (lf 14698143899) (lf 8265096191712208519192) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672799) (lf 105559827742784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 1130534358420930582) (lf 1810637) (lf 1810637)) (node (lf 3162443) (lf 8781442893991406600212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 83571944439832) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 11879637157) (lf 1008900882584829996) (lf 11879637157) (lf 11879637157)) (node (lf 12101460469257547055112) (lf 963882477154910284) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503516619794991923246) (lf 1130512369932877872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 105562445217856) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 98964503199796) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 119853881786458) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563509310) (lf 1130534363252768862) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822230218758660702340) (lf 774702702684110872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 116553870278714) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 1130496974353940492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309863) (lf 936823495189987336) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1008889887468552216) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 954868682575216704) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658223678075989245982) (lf 137999849668640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3539285) (lf 82469277925398) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 98965375107124) (lf 7305793455477668479024) (lf 73735)) (node (lf 12416589961) (lf 98962757861428) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 112158642618444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 138002669437008) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 7114129415) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 864791192066850870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 7114375268) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 6051207670890045292552) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 810731504266543128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 981901273039798330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1130493676355878932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522869) (lf 7305658327697637818380) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293663) (lf 7084369473998944649260) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 105560230641728) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 1130496975964553252) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 891795195497594902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 107758045659168) (lf 155659)) (node (lf 15235063971) (lf 963864884029227052) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 117654455763016) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 1103486373450989606) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 100064618659894) (lf 111063023157322) (lf 614411)) (node (lf 26941055131685) (lf 918833286741590068) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 116556286443604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 1130517868833275972) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 119855827959898) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 963870382527004726) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522515988) (lf 1103473177297993736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178773) (lf 7305658325498614562824) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640532) (lf 963853888912949272) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 8053882938) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 134702523662358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260741) (lf 1071938082556870676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 9060679691) (lf 828755801064947750) (lf 1204363)) (node (lf 99517413499013) (lf 963864884968865836) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583311200390) (lf 8053882952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 876589) (lf 1130511270018580522) (lf 876589) (lf 876589))) (node (node (lf 7527046280383705464964) (lf 7114014731) (lf 8191291226307494019142) (lf 7527046280383705464964)) (node (lf 1433647) (lf 981883683269722164) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 117654858530902) (lf 14027448519) (lf 14027448519)) (node (lf 2056413) (lf 134703731114058) (lf 2056413) (lf 2056413))) (node (node (lf 10182836929063844724740) (lf 9060679780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 100064014827574) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1130517864806744072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178785) (lf 855758701897170952) (lf 3178785) (lf 3178785))) (node (node (lf 12684845205) (lf 954846691940007960) (lf 12684845205) (lf 12684845205)) (node (lf 96114251522628260181950494) (lf 7896125303430559924288) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342667) (lf 882786896731209748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 981879282806915079) (lf 891803991590617126) (lf 4630683653)) (node (lf 12416589991) (lf 94566456524844) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 981896876067078220) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105583) (lf 134701986283568) (lf 2105583) (lf 2105583))) (node (node (lf 1302667) (lf 105562176946240) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 963870381587251254) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 119855223980122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 8043555118842196099096) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 6711476282) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1130507969470382092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260715) (lf 8781650052977196253192) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 83570937593880) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151800) (lf 8265123235300205346880) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 122610245099679) (lf 134702925594656) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227993) (lf 747680007421476886) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 98962757812231) (lf 891809489148756016) (lf 1122439)) (node (lf 828759099600830600) (lf 7822284277342989189172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 963886875604074580) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 134706147819630) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 112158239719435) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 981884780365283382) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 8456585316) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 819738702179123224) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 981902372551442490) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473719) (lf 855785093665898508) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293649) (lf 819749698637578284) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 954875276826345544) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 138001058660388) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408231) (lf 828753601236353050) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 114355115524128) (lf 548883)) (node (lf 15235113123) (lf 94565114118188) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 117656200593480) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 1103490771497566246) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 105557411708935) (lf 7305793463174249873470) (lf 1663115)) (node (lf 3020251173) (lf 954862084163272756) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 116556689244244) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 1130525565414785092) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 119856096542810) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 981884782781349942) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1130500272620437512) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326229) (lf 7305703361494888349704) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 83569729404952) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8456552506) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1130511268676403222) (lf 14832853205) (lf 14832853205)) (node (lf 3227975) (lf 828753600833699860) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 954846692946640920) (lf 855785095410728998) (lf 1597587)) (node (lf 56628540137507) (lf 963864886713696300) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852103) (lf 8053932104) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 138000118513706) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 9329115194) (lf 1071967769371279434) (lf 647185)) (node (lf 7449485359) (lf 1008905281033994292) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 117656200724566) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 134704133767248) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283283) (lf 7114375179) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 981890277923356730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 1130525561388253192) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326241) (lf 882780299661443080) (lf 3326241) (lf 3326241))) (node (node (lf 103364428988556) (lf 963853890255241240) (lf 103364428988556) (lf 103364428988556)) (node (lf 105565935485086) (lf 918839884214009920) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825498701855) (lf 1130511268944838682) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260753) (lf 8191246162823429537812) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 94565113888775) (lf 999890383050309670) (lf 13221568645)) (node (lf 1515687) (lf 94566456573996) (lf 1515687) (lf 1515687)) (node (lf 99739700883462732043010058) (lf 1008918473831350348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105553) (lf 1130534360165761072) (lf 2105553) (lf 2105553))) (node (node (lf 1433735) (lf 116553870278663) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 100062672142390) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 123152148234336) (lf 15101206735) (lf 15101206735)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279848181766) (lf 774702706844860440) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 8456306746) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1130517865075179532) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 83571340263448) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 981890280339488832) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 138001997414432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 98965107179572) (lf 1071953475720118320) (lf 1122313)) (node (lf 58827831877675) (lf 864790091615698996) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 981901274113589332) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1130512370872401982) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 100063611781174) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 8456700010) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 693629115311538184) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233367) (lf 83569595072536) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 117654858416186) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1130512368053829652) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 999876089399148556) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972919787536) (lf 1008900880973905964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505183301) (lf 112157300195400) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668572) (lf 1130512369127571492) (lf 140752589668572) (lf 140752589668572)) (node (lf 3285391) (lf 891803990382395424) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 7305676355290286866468) (lf 1138821)) (node (lf 55528894341157) (lf 918828889097732140) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 119854821228616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 134701315194918) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 117657073008698) (lf 936853182003937342) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 963869283015376948) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 981902373625217110) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 1103496271203270726) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 123154631262304) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 100062404050998) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 1130507969201946632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 882806691161735176) (lf 3277079) (lf 3277079))) (node (node (lf 10404224882845061103626) (lf 7822338305145354944536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 954868679756546112) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 3408201) (lf 6494019607249497178132) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 83569594793991) (lf 936849888703545382) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 981879284820557868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 954875278302806092) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 138001058758704) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 105562444988480) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 98964503035956) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1008926170144309338) (lf 16040845519) (lf 16040845519)) (node (lf 1153058959936684220) (lf 134705073340504) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12147925125) (lf 9329115242) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 105560230330426) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 1130488178260787212) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162407) (lf 7674737322161552801800) (lf 3162407) (lf 3162407))) (node (node (lf 990895282450497676) (lf 981868288764755992) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738356162593) (lf 954868680830386240) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 137999044771866) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391829) (lf 7305604289999667413014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 94567060668460) (lf 101166478983210) (lf 11074183301)) (node (lf 1450149) (lf 819754095341912116) (lf 1450149) (lf 1450149)) (node (lf 120410416455883) (lf 112158239916108) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 134703463465030) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 119852807815179) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 7896071254737473241142) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 123153356210272) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 7305577260705321746440) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 8264952076524132401176) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 112156897542202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1130534357749841932) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375413) (lf 891789696731185164) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 810742497637990444) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 105559962189888) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 16845045792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 855766398478565398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 1071961177267748926) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 981883680853655604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1008922871609426004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 138001460691006) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 116557561659476) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 918834386253217846) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 909801896485847048) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 7527136356769936703512) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 119853613269050) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 1130525562193559572) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375425) (lf 7453160227091591118868) (lf 3375425) (lf 3375425))) (node (node (lf 6644080675) (lf 94566456180780) (lf 6644080675) (lf 6644080675)) (node (lf 97926681079912863791333380) (lf 981901273039798344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 134701180977188) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 101166881308704) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p43101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c439a86db0eb60ba2864d1811c760c041648e57051e38141698e2504020abc19e834f1b4e098469d8de3147f01ac11c873f0da21bac0779191147e05d4002807a947f01ac0ba8153146f08e4515c71f0fee1d124acc15300f6253e38c886590221baa428c7310f57204c388430186021eac43283b322ca1aac1808a410f5621941db82d30766464c8c08e3b0cfa19cc1ca8da706c645bc1b88697147e253c36290cd21911eae3558851109e464c8c08e3b0cf619cc06481e303be076c7638da71b86042c3d58eb522122562432c6b10d5a21941dd836d13c70c0c1ea49599d56152c2968a2a90cb0ef48c08e3b0d560c044fa8a3d04f2213c8c9808d13c50c068c991811c760234180886513fe295c13c8a3712b20ef48cd89e381be46924acc3b322ca460471d8301146e0edc16983b314ae27fc8c991630cfa19cc6d3836322de0da41b884ed14b2278c4ac869121920c34868880310321ff251bc6ab0cf619cc0f181df03b63b1c6d38dc30af63ad48848a371d55466e8c08e3b0602466c8cec3c91ce1466e1de91811c7627fc52b827910ca464c0468e572336078c7638de322f603cc8c3519b8d621ab48cbc3bb232b0db41ea4a378a9614b451b5181812a4652180d197077a46748cd9193011a468c763830101be0abc16982c91c4a395c03591808603023403883bb067a0d3c1ac8e2500d6080415c82390e861b6438391a923260c046f191ad01c2125c25880c301ea3af28d6c6b10d5e46ae04880930379468e0469197077a4674038919b232645ec8d183bb067a0d64712806b04020ae411c87430db21c1c06180e31bc6039c07a8d5f1d7a02448c480e11b8612b42bd8eb4a3531ac435683d4a34745ec35580d101be0abc16982c92312389472b8dc300d6461c2bd918301d2468c75a51a7890611a28cbd1972339468e2348ebd0906357a8ced19b23261aac6d3919d1d8e469c1db80df059e176c71d852522df468c082810b22dd469e6d380692336464c1de91a701be0abc16482cf1cae38ec0469180a34f466c8d450f5812e43d28cecda700d2466c8c986ab0b724674047857b1b86024c0d59195020a38ec8d183bd234e46a61dd836d1ce1469e8c980df055e46961648e57230346046f151a380d20ecc1db833d055e0b4c0ac8e2523431c841008239233f1b7c3a3519d8b7216a48b186ab0cf619cc75a91090a9618ac519519b8d621abc35686ab0cf619cc06780dd03c6077c0ed8ec71b8616e42d7857b1d6a4424234854b145a06f424185f8a3331d1c06186df0e15465e8b283b2a3131aac8c45195859e0a1a8c9cde32323070c35581c5038e370c6d3918f812646228c6c2010471462e8b28da6a31304740d5518785c2030c3aa918590221c0a8c1c6ab01ee0b843aa86d10e06030c24c849b22f1460635580f305c21d543ad86d10db61c0c39a80c322f63b1c8bfc5d722fb17740fa47ab9b86378c8bd808b0d621abc355857b147a27d413c81a1037a06ec393872b00b202bc36a86db08de1c143d5845701860f6c07a8e9b09163af28bdc6ab094e128c8bcceab22123ad28bbc0d501ae0eea8bac0c901960eea8b9c3d5076d45c634691530d8945be6e1916d8d5645ae04981aaa19f1a3486751698cf619cc214842b097615128b1c395149e293434686c5102e1ba44019162a2cf0d347385165869e39c28b1ca4f076b1a3435243b3876a036c1d9477185ae193406e83b68dcf1b9c3b8512fa25e1dca88cc38d0b4e4462372c50f0f8a1a9c372880ca2c344f48a9d153102d457e0ae8362a2bb029424a515b8d1a1b1a891d1230ee545661949157900a455640a87608dc7201c37187830781454e37488030d4d454636887b10999453e34d841d0a5d4536261865aa297078c1db80df0bb145260928328a28f199c19451458d1a1a9a8a1d0f90075450634381250a3944fe374877e8f0b1f943728785078544f634c86c6a27707b41e151398dd21dfc1e1513787860d1c3bf876990321da289ac13b037544ce34384f30b4a04ec28e47638ec60f0c3718782a263205c897c8190ebd44b62d286bea2570c2c19451298b321afa893c14f068d1f0640487c0a24b1ef43eac8190fa9448e40c8802a243137c2fe511f8dc61db41a347c990321f2288ec8090ec50bd618382f501c1446e01a80370c15446605281bc8a63053c2985117871a1afa88ac2cd0509444e35191118bce443e40388090fc5443634c839f0689442e2a784e50a1915261f38548a213025c25a83e708d9441e344837307120cca882c2e522071cfc4088754a20312ec0f0853d0ba543fe03a8428a1fb1fdc38f50fb81a6036401d50f9841a083c34250f780ea12d421350f5896e11b2879c4bf01c143c633a867f0a8943be24c84ce8fb320443ec50ed8b3e1252875c41f09961e4c874c8110f61152604b84b508c9150e2a486770a85439e35686af0bf943962f885ef0d7d438e695857b1a6d436e04b83e121b5438625785d580ea0f7c21445d18baa03742e850df8962175a86ec06f0202021a86dc47f095a119286cc4af084d435e2d383930d7d43562d386be8fd320543f450d38b3e1afa868c6030cd1433e35286c5219b200c865c819102d4326348855f0d4d431e34986a6a18b13dc27c803aa1870c4c1cb8380a18308441668244a17f13b42be50bd8aaa131c85dc41d0889) (ReplayFast.packedGroup 6 0x46dc8c08e2704020b04035833d04721d0c36c87071a9202248fe8d4d2403030c8ffc0e71b9547f635584a5095247ee72491091c8d35366a691c71b6207146e551c7812646226a6cd8d038e372a006c2d3001a070c8dc40b18d5a196a006c2a3238e02c416986b10d5a00341ea83b3076e0d640f18e3f057a02346a6829101d239b46c884ab00d202ee06187030da21d54172400d857a02348db918105a609241a6825507660eec1de81e303be02ec180800d1a8234f46a191c919f50c066e58deb1a2e47246c6400d811a0a44074800c81771aac05d84a5095612a418091f9a2123aa28e3c0b1236e460416982a31c560d348e383baa3ef1c740a951f5820a042c8b18daea3e701ec0028152a3e3026c17091ef8df247b64098756a3d7025c25680e0a3d3478c06151dfa3be030a8f3c8010e3947962968d90a3c71c748f0c8010e0d477e38491dda1fa054a058c24d01611d7636f875ca3b747646e081d51b0547660e681d11b49475e0048420801b0adc35582e1230e1d54006806900da1b446c58d9b0e92442413f91d58c4e36728e9c08b011a36ba8e8c0f701de34ba058c2d30d621ab405883b707760d341ea51cf9bde0a3c71551cd90221c62058c2d30122470c15181c303c6077c0ed91c7011a0af40588deb1b0e36ac6e28e0301e612ac8b781751bde095468640b185460b4c04891c3238e0af404681df03c6070c0588dcb1b1a395425591c9239a345a8b7c06922dd473612a8e3ea39301a402180ed02ea470603d9185818628f68c286ea81630a8c1698091238647048e381fd03b6077c0f181c301ba1ac41538073051e02c41a682448163472404886ab016203cc07b8a3d1bb6469c6ec51cb8a5a05628e4c2bd011a47243aa86d10e06364473680690956030a8e4c2bd05c9471e0ed81df03c6070c7138daf1b1638e46e482b7011601a425580f301861c0c36887551c560adc1a691c587660ef4174472b8fee1caa51ec2bd011a1aac2528627147a09fc3a586d50e0a030c0798da90af637828e0c6b10d5a09041d9825707a9464635886ad019245ca6facdf51a1a10d46fb4301857a02347248df91bb23acc14780f30956461a151c6b10602464404882a3014e0b4c8e082a72387084414551c1814e467473851bda3621cba8cec3c923270d341d940a7a326029a868c33d077a440a053c2a31c0a38940fd806b23220244053830121a2395c164829f1c76023415c91bd233a0eec1db833d079208e43a188010db61c1c0708497018546761809191053e38ec15c808d00d6078c763917b01861c1c36c8743231a0cf48ce51bd8602434472b8de301da34ec8de81df238246768ce83b2a38319f4339826706c546f6164918b85ee0eda868c2a31c0a38940fd919101220c0414686b105b60a9c167828b006a458c6e1808b21a228fc0798de2a1a30b3c8c88091051600ac053849722f603840f18ec6947f0acc03580c3230e1c1c1de86d907661d0c19e823885474644180828d05420a8c71d8e57011a0ac451f81c303c6077c7638da71bc645ec03480f301861c1c36c874321a238948c39167a31a0ef419e83b2a1a328fc0e1919106020a8471d808d0546395c15881e31d8e45ec0ef8da700d2378c07980c30e061b443aa828d05c20ef48b383b290cb219439f4a3f9bc628fc8e08d3a947f464418082a11c7646f41698e2501ae0a8c72b82b1147e0ecc1de90d0947f464418082a31cae0a8471d820105620cf451f918aa3830984738510385c2440c11c51bf90221cfa8ded19106020a8c8dcc6b10d5a46561dd9195076d46468c880cf237946466af8301236e378c07380890d6246e471d82ab237a078c0ef81db1d8e369c6e1919102ea46fa8c8c06922f646448b280c30572091c71251bd860246dc16491bca37f097469d51bda33a0eda8ddc8130e4d46e66af8301236e378c07391910592022414686ab053a0a2c7028035007201248b18dc301361bdc368872523720edc06e81e303be11b47638da71d6a042c2bd81a0a3730c048ce91b78d620aa41568095059e46ca053c3010d62031406480cb076e0bec05382a9236b0ab48d9c20b0515029e18080c901960edc17d8e57077a45d406680c5051a1ac435686ab014e03f407c84691d7a378c1ea8d3b1d6a46441a68067011e38941599182a1d711bc3559109090e120c7558e9b1d7a01b424d83d9086246bc76384b70bae176c2ee852521d546c64088792a35f126c03681d101861c0c38386d10db21ec43cb84cb0b56107a8d6c7272353204c3824301860239c28d2c6d123471cbc0f95165821601a48b2519b876e03841de849703e2030c8bbd1850e5d1b6e33e867300e201cc1b191768603460471d830100de035406b8d3b076e0f246f186db1cad0c068c08e3b1bc60c0472b83c907660cf41a7834d1b4e389403482010572096c13382391c0a34ec39f804301da05d4864c6d10dd601ea180d1811c760c041478e052192378c1308d3b0db7019c07991910562023436d81e303be076c7638da71b8645ec0ba916f8216030c8b2c7030e0a1c1c36886d50db21cbc393871d03e606842d581548db70ac41dd83b7069e0ef46d381750db5458e0ed916ca1930c048c08e3b01b60abc1648e57051e381486483b3077a378c86882611a75434636d816d02f605d46c08da7022a058a36dc0f32322)) (q (ReplayFast.packedGroup 6 0x386c30b8e9c84f7077c8e382a306020adc00686ad0d56474c91286e104f6386c04b82e30cb6462425690db1a8a11a470a8291009611bc172923fa3de027a673c8130df10b8e07b80e91c3a46246a2427b854600340ef91c704f61b84489922523a60c0435582e32212339c4fdc28f1bf2098c73142e38546185c100806b06020adc74e89fb05c62906151861706021aac31d8639016246248db8d53148227fc074819b147d27ee151861706021ab414889fb1aa531de19e918c92271aac6d68dbb0c2e44246dc46e1a44a077c8e391d304f60c0400682a30d5a129431389131b5a01ac30b8db918ee0a3414782911b5634fc132805b1a0a03bc32d809100e203f425790e1085202bc6db83d708de01146df845908821ebc03f86e10de931de100806b247d244e15192250c4e12940ef91c723a60c0415b800d2482244c7118a51242238641ee829318ee0b943aa86d10f4e491422e4c7781e6371a489c4a5056e1abc35686ab0cf619b40e8857b0cb6331c60e89131c32438470a83f918ed244e355891307ba11743d486d50e0a030c07180ef24623442922c7030e9209fc14081fd03363794061826501de3442920c2a3244a077c8e391d306020a4c92046e98dd2205c36352439d42294475d5241840201ac313923f856e0b8e13f87490e961b4436a87550e82463419e83b3077a0b8a63bc51b18ed48960ef91c723a609ec1518301056e00343558e071b5e01ac30b8e31221229449208e331c7212940e8857b01861c0c38287070da21b5436c87550e4e1d0c9128239238b0cf48e24935856e02ea13dc1df238e0a8c18082b7001a1aac13d910914a224d48b98e071c7236bc71984ab247d49060798dc8a47f077c5288e390af60744047806b238e48fc06180e301de48c4689523f811e01ac38287070daa1b6439387430476489600a81a0a2e702541678287244a077c35886ad04ca09b415382cf22e548ae046806b0402482c909c27f0e824786409874a926b0a8c006830104f6077c49a4ce7811a077c52886ab2212471c6dd8e1b1d66074410084ab248528ee8f08742926b29448e382b71476129431386470fea1b643a189351c46318e035920a926b1aac49a8ccd241615ec6d64a3b811a29443559109238e0adc6dd8e1b1d6601ac90584ab03a21d0c36c8707018603dc51d8eac94a312ec9094a3b8d5644248e38dbb056e12bc9098eb30956074492080c284f70c04915829304f527ee8c4865a84f71ab432d922b04f648fc006921105460c048c486b104e20a9c15b826513f6189c67380ad0c62318a4fdce1b1a56482c077910484f748fc915808d001a077c8e3830105461ab43558a3b13f62944529827b0c4e18fc32d91891c3636ec0cd9243947e49060798dd8a47f077c8e392358d621abc0de522b801a48441518301056e48d49128e071c62344c25480ef2456351c91b922ea47b0714061809d24731c0c40886f6a45748e491a800d244a344c7188091245610e421a8e351c5e03f4245923b80ba02ba91cd235001a48946898e31236e48ac91bc43b1c6d489604a82cf050e48948db523583be471c0588101246148ce074829905c948c603886b10d5e48c40438183037548c635886af00a2014c0df522f807e1b7c03f823b0dd600643688793084146262569188a45b12942548e9ca3af1e7406186e10e191b7e39f87470da21b7c375879b23ad48ae0069225012248441518301056e381c7188d13095203bc05880fd2456037c8c48e3307ba10843c9879b0da21b7c375874700fe001c11d522b83be471c6d791d300e20eec070833d096208f471c874303a248a636c92278e0e030a912c09103be0b3c14383bb05420d3c137522381861c0c38386d10db21bac3cb91d7a3ae01fa910c0c308421c1c90fc8010f2d48761678e2aa4370a8414352198e8e1f7c3cd52178eba0b92908c06b00da3862907c1f90515482e100823aa40f03d46e552038a4e39428ffc4b123fa01ac35591891c92176c9098525234f391c30b83dd0849462604886ab234d0c0618091891a2e03b46e5518984da38fa6a6c6b10d5a19f4339836307aa0eca180c2a323fa003470482c11a9a070c0ef81db1b62022c1804d4d9a9a02440068e090546482c9078e272422035c06f918923fe480a8c4c20123fa0b0403586ab238e36c48c4823b0c2e391c88492071c92030c31387050daa1ea49098e550af6117490ac3d70851484e3559204a31347f4160806b0e861b643839189018548460068e09054635349078e270402024490591fd058201ac355867d0ce60edc1dd836d067a1b6c8c88363047203848e387431b621b6438380c303a2395425d84b71c8e392430b86271726066c666520f8d621ab41679194a41b185c210520b811602346d88e2722da0b3c904c0350515480e8fe82c1060338fc131826d060148060358239231a07e471382cf051547fe04891889a9b0a8c8fe800d1c120b0403591b71a9246040448e271a9a47fc901920101860eec06891899b9607140e38db123123632903c6ab238e36c40e88e55240b14f42ed520384020224160806b0d561c1438386d50db21d2c3a1823b0c2e391c8848e490c4e09fc14a8deb04c638fa8ffd1ff1a9135360068e09236e460471382011a920a8c8fe82c100d60cf411c87430db21c1c6a692018112070c9004d4d9c12) (q (ReplayFast.packedGroup 6 0x36d46e891c71b2603b40ba8710a38f07648e34711a546019c03d86eb0dda2044409873f0e22463470892a51a9e0a541488df1048e3902952c1ad025e35c2951c03f0082353c0d68d70a4ef019c046929d253e4a8c1db80dd0386077c0f18d831b8236a4076817502a61c6438f88110fee1bac38480c3094e128c24e92771b754a8e6d992a186da0dcc52f529fa53a0c060ed919506020eda94ec2d7232f0b2413d43018606076c35886ad06020b5c8cb519583b61ac435682db04f60b5c8ca529b86260e8c1c1529982ea05c46b148179032205c8ad52978e22204c37652899b5e189c6dd50e3a1c634128fad28923e94a5625e864ca52712cc070529185620acc70351f585b609ec35886ad07aa1dc28e5c0691c7238c48fa81d523954a3e1ee801aa2e7129c2519172a51b077c1a783baa517045c8b14d679ace05bc6c35289a5060b5c6a8928781ba193293fc07103be49fa942c64d092e461a941c2db04f54a066ec81c71b3949fe1a78162a4a30c34928524fa49e360c0e28d84a4fb070c6e481c5038e36bc8e38d8aa3bb477493dc06b0e121d140618643047d49e613f80c323521d2a931c8110e91491693192451a8d49de355910922ce366c01f927582ea01ea939c6ab1c6644247184a3f812a0b3c143828b051a07e451f52718d5611a48b3846f007e0272937c2010c2e08fa936c06b231a08f430b8e30a4d7030c51dca3b231949a64008742a4cf362c6b58d1324cb05c40a9526385320a446f352618e66497e40086eea48301ac920525d8c4e386a912c17503e1474635584a5095245ce70d91091c31353603480c323c605623fac10502161fd236ac6ab0a4a14b42ed8e2284f71b5400692251c360a8c180827b1a9a4744703808d0d56442470c84a91b120adc8b98dc6a4a7030c38186d18da21d5417446d584f600346a682630da94946193912f0705487640c8772a3a3025c35582cf051600e423680dd1aa30edc36cc36d07751b56912827b05460c0415b86ab04da1b548848d9d1bf234ac07780431aa20b9403587590db21bbc03d91c582ea37626a8c28d051e460471946d584da48941518301056e1ab436a8df91bee474425486170cb634346fb806b0d56462486d8d431bea48ba36ac2a30602489403582b7001a07ec36a8d2b05c648b474e80ef04761b7c520c43b1d611b560fd82a3060209ec91291c5001a1b5435686ab012e354430b865b098612b48b3846d01120a6401b8a4122c6244a6a8c30123a207ec03582a3056e08ec39f86d10dd63544693804300f605e475251d181de03a48e8918919f5354615184a90e7e1b4437b809706021aac6a880b1231212b486d8cfb08d2348c0448299009648726a8c73f0da21bdc37580430dbe01ec21c843502ea376c04b86ab231212b486d8d5108d2022414c921d88de027a8e2c06b056e1aac6ce8d871a06366c0fd80ef0952185c11d86df087210d46cf90db1b2d1fd68b18dac8dab00343398301244a47141d9867d04f60d8c36a82a3243a1fd47198e1b012a0b3c143828b076e0a340fc8dd90386078c0ed80f31d6636ec255808b147d1fd603483b3067a0a8c15b86ab221249441678e071c6212a430b823d0e861b643fa8646a4a31aac88480970cf619cc1db80dd03c611b42a580390516494c703521d8d5636746c58097059e0a2c1db803901ba11b28e2d22504f6003435591c5243a36746c5809724b948768e2922504f60c0400682a30d56494404b921d1c0e4976167828b00723534236836d24b703741dd521d8cfa19cc92e8363243a496a92ec6ab2212025c03482b724b20db492d80df059e11b47188dc9006e0f5c254861701e6071c8b18b2713a6053c212879723a648a292dc6ab2212025c33d8673077603740f1846d0a9600e414592539c6238e430b852d196949467198e1b012a0b3c143828b051a00d40fc8d4d1bb2458c1b680f3038e36ec1dd808b03c628fc2558eb2a38b003413d86d51a99459e3558097221211a46a984831d411b56046922504f60a8c18082b7001a1aac36a8e1b1b12371c88491730952386236ac30104da491c131808d244a09ec15182b70d561b541478d871bf2459c88481c71bee12a48e2524781e603bc68452258602491c9289224a49b0a4c13f52258546494c313924d248e4894252808f06020adc8e281c70daa0a3c8b3c2631b891b56100806b04fe1d243a586d10daa1d543a0916705c149661bb83710765471603582b701861c0c38386d10db21d543a191c52319495e1939255a2ae1a92929d24d248e0a8c252808f06020adc92991811b9249541368d12a4ab071c8e482631bcd47b68f686f8a4a74934923922500d60a8c252808f06020adc358828d24a60a9c1308d1301de02ec0e38dc8a4a746dc048828d249a491c91282a3094a023c18082cf051600d40fc9163249e28fc928c0f301de09b4684524f838e07346d4524da48e489415184a5011e09ec180924d1b160254167828705160a3401a81f91b0a458c0798d83038a28fa926c08f056e189c100826d04c6340c6c380ef051e492e13f92498e9647b68f682e4a48f003413d8d4ca48b0a3c6a15225801a48947065241808201ea912c00d244a371a8acd1590d494896151800d060209ec6c484a5011e0adc8b9c1c704da098c68891c91bc91b8607980ba84f700348b9827a85c7) (ReplayFast.packedGroup 6 0x25404882a910b91c463888da8a32b01ac8c68239241e36ba388c2f11b5a01ac16e8db11b6a0ad413981c9077e03cc59f88cb17d60b848c383a30eb2125c4008743047a19343218dc285e30b7417891f51b6119b612482a685bb09cc16e929d0cda09cc16e8711076644fe1e48db28e230c0c13982dd1b524a7433e8673076e077c6c1871106c649641338d0502ea0be44aa4711a53a0edc0f18dc103be360c0e180cf1b52091c1288771238636ac68282a31b5e474c25582bd23910b7617c87111b6a0b7452b839b06062822883ca57074627b24edc9db072e0e8c5f549db965a0e6c572471184d21c424bcd13f0ee51c468e382dd0cfa19cc1b0871105ee295c4bc89ec8e2319f4339836105ba1c445728beb12f30e8c72d47118cfa19cc1b082dd1cb60e6c1cb8b2c85bb0be44fe427385ba1c4494e82730cdb076c2dd42738e220b741398db31b524a7492c8267251a19b44bc471185ba09cc38892be8eaf0e7c56b4711973619f433991c70e220d8456b830313b62cfa388d1c705b62e6c33e8673049e0d9c56b871106062cfa388c28d2542471c1cf83c11b2638b4708878105720cfc8aa910685bb09cc5cd867d0ce61c443ab91c7232a0b7472092a924ee2cfa954c6b10d5a0f4216ec6b10d5a0b74953c3d1167d4a7e8ab832685bb46548e38b9b0cfa19cc16e9277873e4a7c56b42dd85be0b7414692a1238e22bc4568d931c5a4aa414782911c2237c46a7820104c206b41418d1f1ae21d34951817110021bbc03d5195a38e2e6c358867d0ce61ab41e68361167e2b5c4edc39f1cb51d5e6d98db104e61c446da88b117360a3435589db0196036c06f87571b560a3c14c8daf1a7e0a2416880231b8602bc3608dc10bae1ab46a8c4d90cb51d5e13987111b6222c4146824904c2341407792771b5a36d46d882b5115e22b45cd87571b5d276e15a8273115e22c44568b9b051a0a1c6d7828f254e36ac682824901de36b43abc20105061d343a5880110261d0c3ab918d073e0ba2388c28d23024a741788daf1b66496494692a712f236a4336cd8302ea3412180c1df06c50bc694e81db232a354471f427385e24a7418082728b770c0c1db427384e636ca1bdc6970b661b1a139c2f1253a0a348c0837b0cda1dcc40c875f0d56354492c928d0386076c0f18da91b0636bc8e98dc104e64a9c682817513b625bc4df83690b76258c8e4894285e30bc43888e4104d20bc472d471186f60bc46da91c71b260a349508e2d04e619b43b988190ebe0a3c1488d4f035a35c4083871112870c34193437b85e219b43b988190ebe0a3419e831306f6250c9508e2d04e6441c7088e5b255309241278df1051e3902883c33d12860a349508e2d011a471c6c98e5b220e0a3c14a8e411a9e099c68f92a901ba070c0ee8e811ba2472425184a7093a459c73c52a981f6471c6c980930d5606ac01480371ba2071c8e4849701c211b416592a59cf2129474152a181264a82883ce5b01260a346f8832704c2096c68f8e41220e353c1488e2d24ef082c144510781de4a8c8e38d93035a35c4083817124824a5c9524943a53a25060ed83ba86f70c4c19e82f10cda1dcc40c875f051a36d48c0929d07660eec6d781df1b0636a46d9925906e60f249538db11a0a0a3c0ba832712c50bc614686b10d5a0e541bd82f1067a0e8c1cb894312822fac8838daf05120a1c01a821101b60b146d683cd06820ddc0b18d82a20f250c1ca828d0cfa4acc8838ac524ee4a861448287006a036c8b65277a56a379a178c37b072a19b43b9881910060a34358867d0ce61ab4954839b24ee4a8404991c706c22b941e682f1050e38aa950c28d1b5e4adc04a92a0a5530dec1ca828d12864aa48e38daf256e4a860fc8288a4ef49dc1b68beb076a2fa293bcb2d076a2caa336c67d0ce649dc1ca837b070e0c54189830d256e471c954839b0cda4ac412492a106ce2b92336c67d0ce619b4950910706c2297a336c6b10cda19f453b8ae506d20cca95bc28d0d561ab46d7809505120a1c01180390416084406580df055e0b14168846d1b5636b46d88dc31b760a640358239011e129469f8747015e1f7c23787ad08b20f6c6db848b0cb50dee139837b256e4af41cd92c11b664a9c124825b1a0a36b46d8806701de1b468c686d10e7d4b066d5828f1b624afe1348db2a57b0e5459692bb1b560a3c6d882690cfa19cc129835ea56f0dec1d1839717d64adc95dc2631b654ade33e8dab220e2b1495ac21f19dd0dee1ca837b07460e5c5f592b725694ae618183d0a56f1ac4356826907a14ad635886ad079d4ace35886ad255e1ac435692ab84b60f421bdd1c706f60e54358867d0ce61ab4954839b25564ac4124825b06ce0f4457252b1a38e1ac433e86730d5a4ac2955d1c70d6219f433986ad25564ac61b08ae5255f0c0c1e652ab8cfa4aac1b4910715c94aae8e392a92556297c5728377165625bc34692af043e2c82957c3270ece1e2440786a7255b15cc57a52ab8cfa19cc94f52a98cfa19cc5968361253f095c1b3527787060e1418b8313061a09cc388c71124ee4a7c6828db3254f099c1308db1051e36aa93bcdb51a3e471c6c992771a9e06b46b88dd102de471c6c98dd1038e06b46b8806902a61c6438f88110fee1c3c3a292a5231a0134708824b1be149de14a82911be209747204711a4ee)))) (q (q (ReplayFast.packedGroup 6 0x3b40e18067011a030c38487f70ef621fc6d386c1075a0efc6c8824f1b194b4e2f184d090ff037406d864c817307740ed91c70386036c03380b925a636146c98da501da0afc985887f2622030c38388010e864c5e06d80cf231a08e49078d8a90ff471c0ed92d31b260afc6c280ed017219f4339823306ce019c35886ad07a236341df887f262d4b4e03b932125a64c7e07692471b954b4e05c81dd238e070c06e80cf00ce4c7c15f8959259a05d46b18de1035a350404491f30e8e1f7c96951f381b6033c8c68239241e37224acc06723e61f7c3a38239002a001c4ac5321817207740e180db019e019c98f82bf26524c846f0817523e61f7c3a3918d0472483c71c51f380ce1bcc39091f2a6534c7c15f80b90386036c03380ed01ca35040d692f71ac637240b88107231a28ac0a95321a63e0afc05c81c301ba036c03393210fee1c243a282390022030c993c64d264b12ac8bd5321a63e02e48e381db0cfa19cc1198367032e09cc9909319264a0be456d92a113de09dc6e4532581ba036c36093238c9a378a990d31f0172471c0ed867d0ce608cc1b386ab263a0c0c570531f8172471c0ed867d0ce608cc1b381dd0386019c35592a31ba23a04076817500f61bac37786f1102220043fb87190e664c640ab8b170b6607ca98ec6ab162e0e6c568531b9bb244246eb53198e6a1c7c0e1806702ea055c2d581f2a6271fdc3bd52259b920a746e248998386489205cc0b9113145de061917703ed22660ed91c700ce1ac43568d851b2603b415f931307a24c241df931711320e8c46a5317a38e36140ed8d93077e07746d2930b0386494a989d1c703ba369498581db1b260afc6c280ed032e09cc0e180dd01b6033c03386ab2622030c38188110dee4c4c69e803f013a026c237828d08d24a846ce8d8b08ea189c98acd9f0caa369a864d0c90e054c4e8e381dd1b4a4c2c0ed8d93057e361407681c300ce036c98880c30e06204437581ad1ac201040bd807aa62302340448d8b261f4bdc69e530b8d56128c2538d9d2212366a05cc1db01b6019c1a092a31ba203b40ba807b0dd61bb440888130e061c6437c930b01720acc15c8e411c5a4a8497b828d0136353a985c1db1ba205d407681dd1d02070c03386ab261635c408381550a5a39dc8848e79011e4c3625180c2a617076c6e880ed03ba3a040e180dd019e019c0d68d4f0112030c251849d094e49c473c53099c820d046c6530785922502982c10b039a02341be8341033e4b8c981d1e70e514c063ab8b3ea353006c06191a90da51d463ef8750a36737ac713809523650d3e1a7924aa5ff4bfc6e1429d84160a7297fc37d1c751e36400878ca5fb082c15452fb858a381a97cc11524fd1e763be879ca5ef024414f8286a5eb48e406152f38e0a030a8d6c0c3235a067a874c0c309a243a438152f181da371a977c109020e36b48e38d88a5db389c1be8e40a5d70254166429d812a0a7414452cd82e24b32974d26103e1368e6ef8da2a5cf019c072809b00fa4b9692f86faa5c7042c0a952e186fa09f296fc5ab19b94b760ed82c9076d4b6e046827ca5b30e6c1e052d7858a0a2a96ad1c70cfa19cc0c5928b06c14b4e38586ff0186127425184a724e237623bac8150ee94b4603380ed038e07c40a991e70e654b3e8b68117238e4a646b092cd82f63612965c7bb0efa1c02964c751258f1f7c37f52c5900e1e0a166c211059a0a2a961c75100364b063ef86dca57b36943608da6a56f19cc33d8540947b030c51e807ca56b1fdc3844ddf9bbe36140c08d029bbf05e40bb8d089b47368c6ef81751a654ac6273856b0dc9443e88785e8a4970f241d951c390361f5e40a87d6a273479c3a64773a2721dca403c809100d217638580c28f7f36d48e38d928e23471c6d9466d902a1efa178c16f06510b76186832884e71aac13982dd05e2217438891c70cda39046c980691ba203cc0e3924b01b603740ee8e81256238b414591c30072384423682b31cf2023c25180baa5634ac4959c64d1d054ac625592b4a497471c3368d931ba2071c0348e4110ba1ac435786ab035600d401b811703824acc716924b25623a0c95a8497094a11b473c52b58562023437052b19ba2364c35786730d5a19ec32684b3097e12f473d8e810bf239dc2a585e30a5a32a2925ce411c5a0ac404680f310ba1aac06f846d1cf24ac416a8e110402492a958ce411c5a0ac404680f325623a0a959d1c71b26071c07980690d564a8414580ad01be0abc16884691d0639e404792b1894a02ea883c2491cb5232e1458e2c8cdb471c35886ad0cda441c46552a984c60ab2883c85d0d6219f4339836706c2090c8e1824906da0a9c909466d90ba1ac433e8673077a484c3ab836706c2090c8e1866c8e230bc46da8711220e1d5e1de89db0eae2e6a883c6ad0d620b741788db50e22232e1e892768e231c4406d82dd1b620bc46da82b504e619f4339833d048636b41af836700d60db488382d11b8636a40e483bf01e6232c5f591870d8212a46e08a511b71484e4fe8a5707362822883c06b1b5e474c100921323191c4617882dd04e6441c3888daca20f36d442e86b10d5a470c88392a913fa295c1cd8a0906da0f32954c6b12551441e6da86b1220e4aa615382491b6549de4ed8b3ea20f441c4fe471185ba0bc435886ad04660f44388485d8d62) (q (ReplayFast.packedGroup 6 0x1fdc24e84a3094e1bf49388e628743019c97341e5841205d405c81e5263e0e846da531f8386079498f817501da0afc4ac531f83ca02e410481751b5a0e8608592d084b70df41d441e5829202e40f2820904b6384498f8d45017236b4104817501da070c06d80cf00ce07c4213873507420df43fb8e070eb60a1c97b828d05c2382298fc0b91b5a022c104817501da070c06d80cf00ce07c4213873506fa1fdc70386fd25df0a1c4bdc28d2599109e085808b25de067a12dc0b902ea03b40e180dd01b6035403386b10d5e1ab41a08db51cb6232c045810b037a4c7c0f883d10e661cd497b88010fee38b436b86ef0e3a1c2415c81550186149412d807d003610641eb84271ced096e021825b1be108261de8209263e25ea465c0db019e07e410088caa643110473f531f81720cf41d983411b6a042c0ba80ed0386037406a8067264207cc39988010dde1c7498f81550a4a39fc29584411cee39d41ef8426a6431ac435780b9037a0cf41d983411b6a042c0a481e502ea070c03386ab0bba174429281550e322044375931f1cfe177406e80c90bca39ec22084e1091639d298fc175263303b4978c06701054bbe35587290e4e2004409871d0e6205540f98b6d8a4a17742e8497b877a082419e83b302ea03b405c81c300ce1ac43578dad1c22022c0858397073e25ec0dd819f02761ca43938b6d1c422004409871d0e6205542a681f2a5cf010c03d52cd807e026a93ac17501da0acc4ac48999c760a74702420984120eb635886af017206f4033817503860eb4971871910221bac0ba80ed0386037406d806712b201ec15982b90582010c8d992f7263d0eb60ba80ed0172070c06d895905660ae46d892f71b5d082635886af017206f40ba80ed0292070c06e80cf00ce1aac6d6808b02164b8c38c871f0e3a20443fb88010dd61c24394819f0342082470d910908d246242438e191c3a385421c804500f9082604581c30cfa19cc2bd8e2303c60d9c70887570732114c06140b98386037406d80cf0d5619f433991c703b6077405c83ad041222641b392f11c22388c6e3917324ea381c950828b051a00e42368e1b011e4b341df931d1c124c6497b87f71a8a1bf404d52cd82ea45cc97881f125a21cd497787f71ad21bf40d691f78136351244cc3ad03ba471c06e80db25d62264482932723ed241635786ab0ce61ab433d808d0112023c6e48d471c6649cc88491890a5a152c2fc8e350bc624128fbd2eb04120eb40ed81c300ce4b347168dc901da05d499080c30e0e4b9c400800523ed4c8697580dd01b60b0c98fc64d1c754b9e1d692eb1b9205d407690c8a59b0eb40ed91c70386019c98f92e7259a05d46e68dd126560aec01f80c30e06204437b809b05224cb2973d31f04120eb40ed81c300ce4b9c00292a302a60aec8f4531f80ee03b492380e52642372a973c07725ce4c7c0ed92e72666070c99ac06723814cce15d82b11c814b9e0ed81c301ba036c03392e72642432406192b385760af4959532f8bc614b45b850c980ce4322995cd41035a358a990c19704e603b40788ddb1a8246249958dd8a5cf065c13981c300ce0394973827523814b9e072889904120eb40ed81c301ba0354033809b0df61be440088130e3a1c140ab80c30a4a14b415d842d1ced226697583ad03ba076c0e180671d02378471c80ed011a0aec97380c30e0620443978899077e39b41278e54a5cf4bac0ee8e39011a0eb46f0817501ba033c355932f1d6644242368ea907c2126c2548e971d763b1c02284352312357432a92e705223952104c3ad017207740ed81c301ba036c06a80cf0d560cf41048e231d0237849758e391cda023415d82491c06472499793211d654cbe06e80db094a1934763439d8c4e3aca104c3ad0172076c0e180dd01b6033c03386ab04124bc47088dc702ea37d48b992751c0e4a84145828d007211b470d808f073a204c37c809b1a8a4bdc70483bf056a461a1cec7050e62030c1ce81f0a4eb02e48b98df5075a371c0ba81db1c224bc40e18067011a0aec8e05173807e01046a281ad1ad137d635591728413037406d9327075a076c0338df50f262044375820900864cbc93a8dd0a65f08240218df50f26204437592eb075a019c9978dc924eb03b493a5331858638ea997cdf50f2e200438381c300ce01dc04682bb265e030c0769247265b093c6e5532b8c4e19546f142099bea1e5c400870703b6070c033820904924cb46f88dc5011a0aec99542099bea1e5c400870725d6076c0e18e2b041202349978df084130cf406d80d504114cbe03382bb1b9a4cae07680c2a6530efc1744df5867a0eb406d80d526524cac6fa8209841209126fac0dd019e019c03b86ab1bf244242368df707ae0f842968df5083d4cb69758e2b0492379a995c1db067a4ca499692eb2656095c715532d81ba036c06a80cf0d564c8473c532b811a0eb40e182bb2392095c6e65329a5d60eb40cb827303b6070c04793290c4e38b46e482c31c5609248e48de6a6530cf499480dd01b60354122864d04123812994c08f25d60eb40ed81c301ba036c3268e831bc638ec15d91c8875b02e40cb8273238e36249758d8b075a0cf49948d9d0c4e21fc6d3532981ba036c06a80cf0d564c86236803904894c4621a8420875b471c0ee8da52616076c6c980b91b124bac6c582bb1b0a) (ReplayFast.packedGroup 6 0x386c70486c1263d4c6e1df8bd691974c6c35686b103be0f4406d80cf0d5607e40fd88cb051646cc3608dc91c664c7e1df857b17ad4c6e25581c300ce022c061870710021d0c38188110eaa1ab435881df07a208e419e93390d824c6c98f8dd90af60eb299cc0db019e38b4720828726470a34172531b8d824c7c1df931b07594c7e04584ab0d562f5c991931b8af6392246ac6ad0d6207940ef83d1095602e40e18dad1b6a36a46d886c1077e2354991520d83ca077c91284ab0172070c046920d1b5a36d46d48db1077e4c8a912c4ab0ef202e40e180dd019e019c355922504e636b498d91d31b5e4a240618627221211b438389131b720f5c1f088011b6e1e5c988531b8172070c06e80db01aa033c033828b25ee00e40fc8d3f0112365c30b84291b714896255877903ca077c0e180db01aa033c033808b01861c0c3838709102220043fb86eb0f2e1d0c3ee920d261e4c6c6e38dd11bb2372491286c10af60a2c1d085c7006a47cc0b68525067a059a98dc4ab0ef2070c033808b01861c1c4008797241a4c3c38487f70fba1c0c40886f703ca077c06d80cf263e1b0498d857b1c660a1c97b828d259a355298fc08b01b6033c716828725ee0a349668d4ea637070c2e185e11c6e02e406d86b10d5e4bdc0de530f81ba036c06780670d56112c236803907ae0f841458e2f1c0e4c54939520d89561de40e180670116030c38388010e861c1440987a90e961c0c40886f703ca077c06e80cf0d564c3c234846d08de48341f084c323124c7c98d9270a63f022c70a8d45008a027298dc067262f185c90553158c2e4c42906c0cf01ba1aac0f281df0956070c033808b01861c14409874b0f524c3c23683d722121c1c4008797262a371c6ed8dd70872483298ac3a903ca1ab435785f9019e1aac06e81df0956070c033808b01861c14409874b0f524c3c234846f22121c0c40887b10dee4c54360837d172e2e242f192710c2e387298ace7b1cee178c21c84caa61f022c255930b1c22232c73c857b15c3189c570530b8d820df43108b9a8c771aac31d8dd0a497189c5c0477983ca077c1d480b901b61aac07680ef01ca03c46d48dd11bc2378c6e58d411bb64bdc8c48dc90c7737641be86270af62e020f2c3a903ca02e40e180db019e019c6c18d891b4a022c3bc930b0c76362c145803910fe369c160924b1b2e03bc072930f1b19492e06e80d50ce619ec30b8d9b233315142174d97a33208ea31dc1e501ba036c92581e51b120ae41d48da526161de405c8d830116070c033863b1b3a15ec3138d8501da030c38288130e961ea4570c27f0c6a116a31dc0b91b06022c0e180dd019e019c355910908da366c1eb83e10c2e365c21a84210f2e200438380c301da36121d4c1e503c2078c6c98d85075236441df82691b190ea60f281e11b121de405c8d830116078c6c982bf1b0a03b433e867306ce070c06e80db00ce1aac1d4823b0c7619346c68da70c2e366c8848d9d094a030c38187051022204c37b874b15c2362c1be8627050518ee05c8d830116364c0e186b10d5a0b6c1e8927710fe369c31d93228ef3036c06781f904020a2c6c543a980ce07940f081e31b2602e46c18d891b0a03b41d482bf0e7e20443aa877905d24c223bcc1e103ca361407680b91b06022c6c481e31b260afc0e180670e8e1f7c38580c30e8620043bc874d0dfe037406d8ae11b1608041be83ab050618fc925c64d1b4d2b8605c81e11b06022c6c280ed01b6033c14392f7051a4b3469e43a981160afc0e180dd01b6033c35593170e8e1cfc3a187df1022200438587550ef2030c1d4837d1b160a2c1438039051a11b41708d9d1b1a129424c93148feb1aac25284a9263507960f287f5249602e45708db503ca1fd499e8de1263e4ce49a1887f1d054d0e72d80b91b6a022c0a481c309564c8c1349308a683189c71653238582019c077925295c3079405c8da915c2037406d8dcd07924cdc991533f8516372299bc63704f54c7e0f280b9263e4cf499b8da8a67b078c6e8533781b605240f2931f1bc20ef43fa80cf15c24ce499e82b305724cdc984533d9196042c0a48067267e08ec3a387df0f364d0473c857b26794d0606e80cf0d5644242368e7707ae14b42538424a67f037406d80d50ce619ec3268e830c2e39dc2a2842ca67b022c0e1872d03414cee40a87ff8ffe19a299cc8cb0386019c99c82390e8e1f7c39092e302f239fa99cc0db019e0acc15c8e41266f38b4996c2f9050d2b863fa81e507660cf457082b30572372c6e482f923014c7e3fa81e5249702e49258da8a63b082c15652e781364b1e9638746a4970d0415f8ae18292070c03380771b462b84971516584020df4146827c95c31c7c3fb874523e51fd60f28dc6875b1aac98e8397073e2e0a104c6ab15c22f5c1d18b3683cb08240f283ad22ca1fd419e924b1c191fd610481e5075a1fd4968c17525a145960f280dd01b6193413d43ad83c605d40768067075a4b9c399873510021fdc377871d0eb601ec0ba81c300ce00140aa852501ba03548b28e550a5a10b4723516581da4592973c17501da070c0f8516585660ba21d6c3ad067a078c0ba80ed0172070c033924b1b6639b408591651bde0e8437588110e3205542948e6aa2cb02e46d9808b02ea03b40e180dd019e019c14e8e2b03e2459415c87350186))) (q (ReplayFast.packedGroup 6 0x4e6601680e0a69712cc32651afa47a022c35786ab2696025c25c846908da11bc1eb83e1092a02649cb82af05ae18ec8d79372a72f4d2c9c9c4b90c994d2e91e857b060e067405c937d1cf20b5c1dd83b7067a0ef49688dd8a47b15ec355837d247a00ac013802d01ae0364145934a860f06740cd8071060e464474082d7251f4a34736526b9d76022c24c928f1c720ae4935528f9d7612640458095050e28fc17b8e54a323022c05c86b106fa38e404a82cd05a20a1c9c7828b1c463acc0fc820b057e380c02191911d7612cc9c9519180ce03c424c80c30e0a193440984bd0da64a3c754430780e248f49cb937305ae02e41db928d0af64e5404b84b901c20c1c8c853978ca215ec038923d0d5e1aac9ca8097097211a4236846f07ae0f8424a8099272e0abc16b93690c754e5e2bd9395012e1aac25c84690d5e11b41f0849500e202e405280e0a72b39e416b939489bb13740705395a51a398a91ec57b06fa48f49b882d1271e4d5a9c9c0e10caa4e4607e82aca71f0254168828b00721aac25c846ca6af4a5474e523d86fa066c123c4a70af6022c03386ab26ae130c259938d1c663724227809708d203b401f846f247a0ad4123538d89664e2e168864ca6af129c2bd808b01721abc35581e5012e12e4234846d08de00e41eb83e1092a02649ab9369089e0b441455369811646be0788439235d4d5e15782b501c20a2c07d8e2683cb019c6ec8e331d5a03b404a82cd05a20a2c21c8e1b04160afc6fc81c38186010c9b440b98172070c07780e501e207946d88d3f1b7a462432a9356a6733b1c2968da6a58719ec33984130a961aac7168d8b1c7238ec29686c1194548366ae91891d7537566af91891d7918ee7408e7b1a9e15ec99c444f9c72351c71a857b231238ca123ce270caa38d20f2c1c301de03b40f28dcb048e46746e64247838603b40728d4101e2376c8c48dd903ca4bac6e4920d1bc6189c3558dd1048e0df41ed8b811baa113c2458b62848f070c07680e51a8203c46ed91891bb207949758dc9241a378c31380ef1b9602d405c91d31ba218ec1be8de103c2361408592c3048e3712961c067008607f49618282a41b070c076920ca713369c741810b270f0df40d25385a4464d4a9c1d19d1c554e069758e2a873b1b041ce470d8e1a030a9bfc37d267b189c911933ca6fb36942bd8d9ca6f7369c2528d9ca6f34bac3269374a5674acc9758e2d0c9a4cc29bbc8010dad4dd693984a51c754dbe998936ea2f31aac8bc53738d5639dc74091090af639e29b8d2730af638e29b7ce2d057a3a0a9b6c46d269e0f8473a52bda3a61aac9b68b83034a042c95e536da5fe0df46c58e390d8214b42e343af8d820eba9b5c0c326d31c0c40886eb00fd4d9e2378468a6cb10e40b8807ca6c711bc265536182e205529afc06702ea05520e1c1e504a6070a9aec067007a01fa9adc67b0b5219cc209854b0d562e0c5bc857b26b314b46ce535783ca4bac05c935584e64a246e153538c4e1172998c2bb26614d46061934f8e0620443758067269b011421a807ea69711b471950e98bc643a29a4d19d1cd94d1e92f87b4a68b1934006533d850218d422c522385760df400b8019034a115414141c38386079412b8e3e8387037406d864d0385109e03392228387109c6f1806701720794213800d25d64c446e881c30c4237220e1d1d304e637240e1837d267a1d2c40987050fea030a9a1d1091d654cf61498280a20f14b46a6442783ca4bac35886ad220e21fc00683d12622109c12682a6a64f05d4971522da45a3aac2508eb4884f02e40f292eb23a6070c033842702ea060499e8e3726860a3c993533d9d0207846c9442783ca4bac99e8426a6870efc9879213230e282c31f8dc2a67b019c021807b0dde20043ac82e526520a3c716442783ca4bac05c81c300ce4cf40f093431b0e37c46d58de706fa109a9a1c24d03c94cfe38180c2a64f079499381e1267b380c1248e6ca673462473c532782ea361c1248d90a63f001c03f530f877e0df44f8510781ba036c99380b903ca4bac8e981c300ce21fc006931101864c3c38188110eaa4ca48835311a6660ad4716530f818602ec38188110eaa4ca4716828f1be1079606e80db0c9a079295cd1d31b5e48961008d96a41b03bc0788dcb0caa376a8bdc0db019e07e4100933e91ab10e426848cb86fa2dea1d4c6ab0946129c73c91091ced07960f281df07521de63bc82c1058638423bcce25057e3a0a1d4c77903ca077c1d480b90386037406d80cf00ce1ac435586ad119638946e18de31d063b1c8bd808b01861c1c400874311aa38ec145803903f211b475a857b04720cf41d692b90411235605c8dc30116070c033917b01861c14409872701ba033c355837d033e068c00b80050af63ad4884846908da3aac23783e1247a3a6c6af8435231246bc75e48cb8ef207940ef83a901721aac4658e231d02370446a8e3906fa483425284a923f347e4759520d91aa38e410080b91b82022c0e180dd019e019c35580c30e0a1c1c40988010e961e5c14186271d6644242368ea907ae0f8430b93111d2d235605c8dc10116070c06e80db01aa033c03386ab051600e40fc846d1d6612946cb861708523aa2465c77903ca077c0e180670d621aac35684ab244a0f4490688d50116030c38388010f2e4c3c4658dc71c22) (q (ReplayFast.packedGroup 6 0x389c022843501de4daa745c19d012e1aac12380df08da00e41578e8b058a0a249a793ad81de03c49d5d393231239329a7c28d03321aac0ce9109012e11b41f0932503a2022c03380c30e062044375934d0d8202c426191890116019c061870310221bdc04b86ab08d211bc05092711a8a185c985534d80ce3aac9a68e9a9d17067404b86ab048e037c23683d708d211bc157819926e238ec9b48e8b01ca113a123c19d03324c940e8808b00ce1aac9d2824725d64dc499880c32752436c9a78e2ea7531ab4129865aa74f18b426653a5812e02e407180ef01ca03c4227828b005603842568e4d25ee355a123c199072a1de4355819d2212025c99281d10116019c35680c30e06204437b82471d160a1c145828d007211b423584ad08de4e8632d92f727424e8e01f809ea743355c6a28d5308724e7e30b84269d171b040cc9325011607441ca877900ce030c38587df0ff24dc470386498c2e192a123c097011602e43558e3b050e0a2c1468039041611ac702846f21d6010c04f8d5e833b15ec0ce939f0af619247198199048d19260cc9325011607440ce82af00ce15ec1628e4901de030c38188110dd603441668eb5059e39e4360864926160b8c8708e8b008a01fc2208eb0a617030c38587df0ff2192a5c4c0ed1bb106760cc857b1d6a067471982bd0c924c940e8808b00ce2e2406180ef0cb239225c4c1990af63ad40ce8e33057a19240e880b900ce1c1c400871d0e860eac73c83bb067a4e749d28e1a87571c243fb877b1d6a0af40e8837d0d820eac32c8e49077e37620cec1990af63ad499281d101162e240ce93a0971303bc0728e4925ee3552324c1990af62e243248e3326164e7e94e8e788c934c9404581d11d5a03c403382af01861c2c3ef87f91d6a0b3c1628e791c921b04324862f01752e262bd8ead01e2066475a932503a2022c05c8067273e4e8471982bd01861c14383881310021d2c38e874327462e2473c83bb067a4e961ac937d264e37625c4ceb506fa1b0475686af0d5a17e46ec85e317114e8e15e80b91c364e8c73c83bb067a4e729d1ce1b04020af4045837d27234e4413e53a180ce0254166828b1c3600ac01c81f90582365c21482e2a73f15ec75680f103323ad499281d1011602e403384c10826067471982bd01861c1c400874326164dcc1dd833d273a386c1a68e62a73b019c8c6530b8af6091e9858eb4833b036406981990af63ad499281d1011602e403382cd0516386c01a81f904160b046fc80c300861c0c383881110021bac3a1807b047205b419e816307764df41a08e788333022c05c80670d5606741238199012e442425c938f08da3aa471c83e11d2e011421a939d1d7646246ae80e509ba0abc16582d51caa388c148820104fa01fc92f874c89bb025c25c86ab09b94e76045806701e2126c32682af05ae3a040e7936a833319441238eb30116019c75d80f10932066415782cb05ae0b4472a8e811c72073c14980ba83330664326526b8932019c1ee926aa51f019c935c439084106661238eb31d76034c06684bd1d520f7421c939d1d02066471c926b251e4762935c0b9076e10e41238eb301e20674045806724d60ac472a939b879239b2935c4992735066605c83bb067a0edc75d80f10116019c166828b1c4607e41058e03008601fc37588110d9e006c0cc926aa73b091c25e8ea908720334069849901e206740458067039e4e5c71c82bb2737030c38187051022204c3d8874b099a11bc228847108ea0a0474b8d5d24770a3491d539780ce0b341458e2304160afc0e18e02848f1944123539381de03946a453518af607440458067089e49cc71780e5007e129c9cd4307852609f2123c30705ae0abc06f80d10af61aac12393731cf239ec234846d08de0f5c9b44247860e0b5416582af01be03442bd81d1033a022c03386ab048e4e4c884846908da11bc1eb83e1272e39347508e8f01de129c9a8539b886a4daa9cbc1d10116019c078849d26d2030c7438703087e45429cac435084d4e4e0338ead1c92386c078849d0402030c38187051022204c3aa874b05ca4e463178282848f0c1c16880d70af607441234307a6960c1a9abc6ab26ad0c1e183864ca6b70bd41e486da860f0674183857b0d5e19cc356867b097a12e474e93950a964df49ad852d0b5e17e45b84307a6960c1a9abc09709bb11b401684dca3230254145802b27210c1e9c9830705764d5c2bd81d1033a022c033937d1d5a042c078849d23590c1e2bd81d101161aac1839191012e12e4016846ca6af15ec0ce80b90d6201c49ab84b30caa4e4426e8e331c924e5c07080911aaa0aa4148884aa72f392471983950d621ab407e8dd907a24c3e6aa82a905224c3a26ec6ab012e137423453918d620254143828b01c2082c9c8535780e206748c882bb27261934045857b1d5a03c40e88067093a030c38388010f2e1c1440987270e0620443758071017212f474e8439033e041400b8005263f107c03e923d8a4a05b40b251af80ce4c7a8c8c57b03a2022c183938f048f091c93943079d5a12740f29356833b066c0ce8307235e48f406b82d723223a0291ecda5017248f474083bb076e0cf41de92d11bc148f61be91911c7200ac013828aa35f066c0458067247a46bc2619397055e0b2c16b82d10c7638b41d48e4101ca00fc14892f50135) (ReplayFast.packedGroup 6 0x4e6e2ed810b06824e662928d4ca4370f7490d939588763b1290dc0950172019c355841f00fe149401f80430bb6357c70280df2435226638388010e861c0c40886eb1c7602541668e25072a1de405c806711320b140fd83a1051608e40b6802b006a0cf41a081631b4d3a5e25f8e9726ff0b543264e97817212fc0e7842725ee3a5c9b38a512716381c71b8d8b02f24dce1a08958a6cf4d2474e8e3109324e3475053498942126c719938d1d594bde15a82bf1c113a5e05c84bf039e022c03380c30e0e20043cb8e97241a4e2c718520d8d5612fc2ed8525039e022c528938b1c0e06746c54e978d5602e425f85db0a4a019c32483dd083e10ec32682d11c6d1926719938d03c9109e25f8247859619320cec10b068235320ccc6ab0332067412391091d52109c74b88ab1d0219245cbcec7172e0af4254808b00ce08048cbc6171b2d22ae74b808b039e0df44554e9781ca03c490648ab9d8e0af435591091d5212a404b806701861c0c40886f7115639548a68ebb231212b47388d5c91571aac8848e971d8e3aa425482bd00ce030c38188110dd61c1c40087970e86094c76382bd1d5212a405c80671c46080430b823f11561084211833d068200242928da500fa25ee0b68168884f06640ce8ec70d56091c8848ea90952025c0458e39059a388c1608617232e25ec74081cf084d465e0ce8e39048e03bc9d282c51ca9109e74b86ab2212109c7544e978d564424754843508723a5c86d8eba848f067412380ef1caa03c432c8eba9d17185c5c94b79858a4bda123c19d1d66091c5bc8e80972f388c9a4800c96f306640ce827b01720b249cd83b692f7022c05c8067012a0b341678e2305160eec16081f9067a08e43a387df0e16030c324c1c51bc1091e0cc819d1d8e12940458067039e0b0c061870510261c9c3a587a9048e4bac9bf8e38848f06640ce8ec7094a022c0e780670586030c38288130e96388c1238e390c4e0df41008282848f06740cc8ec7094a022c0e780670586030c1238e550c77025416180bb051a0a24105829b1c05091e04a870310221bdc0ce808b058a4bdc143897b1ab906760cc80b9033a091c3248b79172e03b407280f10c760b4c45c800c972f091c0cc819d0c922de474182bd012e4c940e8808b00ce1aac06187030e0e204440086f70f621e5c5cb800d1c824dcc8cb8e7b1d1618ea738c2911ce12e5e0cc9325048e06743248b79172e3a0a8cbc09700ce465a98ac439012e019c3559314972f02e416392290116074415e8b971cf646747334b97858e019c061870310221cbc355910901722e5c033936381861c0c40887b10e0e20043cb8097232f1aac21c84d1099a16ac237841f07ae11aa5bcc1d101160df45bc82c7275a2de41638271232e1b0405891890d620aa44ff824d04ae491471f4b798172094c5bc80b0a29b1ab48a65315a51e108c1eb85ab26c611aa8cbd3250576019c061870310221bdc3568e57229a025c3558dd51d7a3a2e14884ad1ce34d9c9d14649848e06740cc86491ce23a2c07780e501e218ec16493aa9d1706640ce82470c9239c404b86ab01be11b41f083d7055e4c940e8808b00ce030c38388010f2e465c0cc8e8300ce4dcc70893151ce939c6138839505e60b62324c19d0172192407680ef01e24eac45cd2291bb51926123819911721aac0ce91090c9239c4992808b03a23a0c15e806701861c1c4008743262e09ec7084e7184f639da324c199264a022c0e8824711723a0c15e806701861c1c40087430f2e1c0c40887b10d56067488480b9245239c4745808b03a20af403380c30c924da2745c6ab221202e4745936b9cee0edc1e48e609ce339c475046498e06204439780b90c922e5e5cb85e31bad4da605c93519c224d441db46498e161f7c3fc82bd0c914d5e19e83baa453025c35593689ce30af405c80671c3a39ec100861707760cf411f4b979cee0edc1de81f51bad22e60cc86ab033a442412381d1011602e41be82bb1ce21b045cb8b79117203c491448b98d5a02e45bc865b264a019c061870310221ec445c4b79895a4d5a45cc6c10d5622e404b80b90d5e2de4234846d01c24d5c95bc3e101f612525bcc6c10d5644245cb9325095a4adc30b8b791c394ade1348e6096f310e426885ab256e2de2738ce7101ca03c46ea4e719c4a080415d86ab2212025c992806701861c0c382881110261bac3a5827d1ce2395c9a6829107c2357c243846aa6d312b4081939908d93a2e03384391d1539c61348e709d17025c35585b90b5e107c26583d708de11aa123c0b9048e3a2c9758e2d05a60eec1db833d06b20ef49a7cd8b1b92042c9684e8b8332091c741819d012e4c940e8808b0d563a2c9a780df055e0b3c162846d26e6384472083e10c2e03bc9ca8e74a69f3a2c0cc82471d06067405c93a5269e1de415b82c1076e38249a8c3c91c194d3e3558097051600e4235846f08da12b4143828d22124c940e8808b00ce1ab4061870310221bdc9d052299c3a185c7504e8385463a0a745c2470d5606748848199264a074404580671c76381c71682c1269e4e949148e8aa69f066471d8e0705824dc40ce80970d56037c234846d08de0f5c1f0936926a13a2e38e80b907760cf48e58d8b251a38aa123c19d012e066499281d10116019c355824701be0abc23683e11d164bac16393711c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x125c1ca867d0ce64a9c123922d267a3894528834106ce2b5a953c39501721ac433e86730d5a4eac52883670eae4a9a9d5c3950d621ab47238dd707a24e9e1df8b3ea47f1aac05c84970bae17740e780670826128424d922d14823ab49a58dd91d620b2c0c08e49077e471604188b1a4c207da141c4dd0576073c0cc808b0172019c35580c30e0a1c1c40988010e4e1d2c3d4871d11620a0c46a8e9d14a212ec6ce85db021614948e28154850722c426e82bb0116073c03380c30e0e200438e819901721aac8d785db0a4a43bc9bf91f70506067474e8a511b3943be35580b9235e176c2928067267a042c0aa81791d890a0e3558199017246bc2eb85dd0bb6149426e82bb0116073c03380c30e0e20043a1871d0e0a204c3a5870310221ec41be83950b521ac435691f704020a0c228819d267a48fc877934d09b20f445b28b33073e46329a6d2431b3d48fe165923ea67b3aac5288da6833b073c045819ca47f46bc1ca80b90cfa19cc3268eab00ea29449d283671b4e0d0443e51af897612fc75548b189ba0aec04581cf00ce030c38388010f2e1c1440987a90e961c9c1be819901721aac45888d5235e176c2928a41083e1d2c04580190c420a0a8d7c4dd0576022c0e7806701861c1440987270e961ea445888d50e0620443d886eb06fa06642588ead087246bc9d38282a44b019c75cc00900fd357e171922491ab0df415d81cf01164cf2458c19911aa22c475a89fb897e4dfa458c4dd0576022c0e7806701861c1c40087970e0a204c3a58727033202e435592231162037c16a934d0bb5235646a84dd0576022c0e7806701861c14409874b06fa357c70d8e49040227ec13e4d5f89ba0aec04581cf00ce030c38388010f2e1c14409874b0e4e1c0c40887b106fa09c41ca819901721aac911923f16da486c2ed82d90a4a107c21d86511d71235626e82bb0116073c03380c30e0620443d8819901721aac9d582c711623ad425f934b0bae3ab42ee88d49163137415d808b039e019c061870710021e5c38288130e961c9c38188110f621bac1be819901721aac911921b087225ec20f846f08a211d4292935d11620a042ed828d019a12fc0578d5ea75706649d584271d694eae26e82bb0116073c03380c30e0e20043cb870510261d2c393870310221ec41be819901721aac911923f16da486c2ed82cb269b14949ca841ea47f02e403386ab087225ec20f84510a4a0a0c2ed8201097e389290dc0b900ce1aac5b685db0a4a107c21d864d1d892db625884bf1d7925ee03386ab0872107c5b684ca89bb073c0cc808b0d5625ec2258097221212dc234846d08de00e41f084dd22d24e3c1458289058a0a3490d91791c8e3a1c24f804522ce48fc9d5521b8d564424254849b1d3637549a6804525ca027a8b4c44b032e1ac43579273093638d470ad1890379137635580b9096e176c292809708da0f841eb802d007244241ca806709ba0b349c7828b0ef20b1406187030e0e204440086eb0f2e4d3470a8df71c313856033841f084a10d430b8e1489bb1aac05c84b70bae177404b846d07c20f5c234846f0896019c9398e2f22d210d43c98797102220043d887070996030c71a82af09ba4cc24bdc1cf033202e474b921b12f612a491684a526ea01d45288095059a4dec8e883411bb249d472482c5274925ee90d82c3039e066404580b900ce1aac06187030e0e204440087b10f2e1c744bd92eb1c6648dc7188a510976362c2ed810b0a4a05540bc8e36a46f4bac03386ab07ba45a42588e35087213445b6841ea2d302e403386ab0bb6149491b841e92f7486c16181cf03324e6c6a1897b0332073c161808b00ce030c38388010e3a45a48fbc0b900ce1aac70c8a51097636242ed810b0a4a05540bc8e20a2d30254161806701861c1c400871d0e0620443aa839501721aac8fb80d701be176c2928df714a24ebc8b49323a6460a228b4c03922d14ebe03393091ca236340bc81569bef025438388010e861c0c40887550dd60b0c05c80671c8e4eac1468289006a07e410582391bee0cf41a083a11b3605b40b153ab85860b928fbc09501721abc35586ad050e0a348fb84bb0bae46442fe51f78e0620443aa82c305ca391a4bdc0950586022c0e7806701861c1c40087430f2e1c0c40886eb0172104c8fb8e1b05c608ec11e81f90032001c19e83410516109403d8d9d01ae14944bd51f78116019c061870710021e5c05c86ab07ba47dc9d680df0bb614949d5841ea75b025438188110dd6019c145820b1bca010c03f93ab887638828fbc3dd012a019c061870710021e5c05c86ab0c2e109429285db01be0a2c0fc8d969a87025404580670186066405c82c5053a2de4143828b051a00ac0fc8d4323ee4e9635786ab0d5a12ec2eb80e1020617f28fbc70310221bdc0458df71aa6010c04d4d438116019c061870310221bdc6a1804323ee4b3603391969a871c0c40886f701164b346a1539b8586022c0e7806701861c1c400879701721aac7198e07274238c452884bb2736362a9d0c0b900ce1aac1ee8617084a49ac2928e350962176a90dc1991d2e0e5405c867d0ce638ec75a8095059a389490d922d08a629441b38da70eae042c1a092d11bc5486e71d8095059a38941ca8779039e022c05c80670d56030c381870710222004375879724363aac52884bb1b4e) (q (ReplayFast.packedGroup 6 0x6941be8648833302e40cc828308c6038c07680ef01ca03c46e88dcb1a820b241db80911bb60f242588d4288c7137423186db234a0b4c9a246db88c61aac0cc80b909ba175c0cb86b10d5e439c081936b2721118e9da84630db64cda9d0c72f03ed1b6e2318199017213740cb86b10d5e4e841648103076e0f2436d93bb81c24dae04881bc88c74ed431b846305061aac73b936b22124a929dac4dd05063a0c9b491a4a3733a0c16b80b9237146960cc828309ba1aac05c85db0bae118c2ee852500ee39dc73f8dd114a2377c0e28d9302164d7c8d28718a6d71de49b553a18d56439c2eb536b88c6066435580b909ba176c29282830116019c8a6ce7714a2364c73f810b039a05e475cc0c323c60552231c1990d5602e426e85db0a4a0a0c045806708c63ae49bf8e83001a12a47208e7f1ba20adc21d81c50302030c381870710222004375879700fa002420f4eb988c6137414181990116019c75c8e8309522d9437c879710021c1c06181c504f6374275cc4dd229a4dac75c84a10506065c35886af0c9a0b5c73d93839c2a39e29b5c2af0c993ae626e82831d7210ec73f936985ae193275cc1990d5602e426e85db0a4a022c033936901861c0c383881110021bac3cb8eb9083d4da614181c50c9a0b5c6e8514d88c61aac0cc80b909ba175c2ee85db0a4a0a0c8a693578872126c033864d05ae2d8420f83d707ba4d4473c446384a6118a938c197038a493c6e890eb86b20eea6a3d2eb0d56176c339867b1c5a0eec1ac854688c713741418199011602e403382471d0612a42318d4716ca1e5c4008707018607148758dd91ba222e616488b8a1d70a0c26e82471d0612a404580b908c6351c033819916ca1e5c40087070186066c0e281970d621abc2259271276a43aa5b2c4a908261aac05c85db0a4a019c5b283d707ba4d441718a4108454d46355918b812e11b26a3c2af057a0b043bc83b71c0e38741e480950206350e36d80e096cb12a435580b90bb61494033841f084a10ec30b8e2088c70a0c26e82471d0612a435581990172175c2ee85db0a4a022c033843916ca118c6a186171a8e0af406181c51b8d350e03384dd03321aac05c85db0a4a175c2ee8283048e3a0c21c8d429a8f104c35582e30c2e025c2368e0700724b5a6a1c4a916c2108a231c4a908261aac3818707102220043d887970996107c211846f07ae118c1714b6588720a0c26e82471d0612a435581990172175c2ee85db0a4a019c1ee841f16c31e4c40887b109a113761418199097612fc26e8e7704f602e406f8283033212ec9b584dd8506066425f84b109ba39ec13d80b901be0a0c0cc84b109ba39ec1db83c91ccd13760cc84bf09621ab432d82530506066426e84b701be02e45b08b651cf20edc1e48e6296cb066425f82831d06037c05c86271726185c9a84b618506066425f8e8309ba0af425b849701be022c05c80670336030c38388010f2e1d0c9b482010c2e49ac11f93571cf113760cc84bf09621ab426e865a8df30adc1608e0889bb0a0c26e92eb270638b226ec283033212fc74184b70962125c06f80d3011602e403384dd16ca2d8437c8b791c0e0b049d0927d23ad1be637c81c51a812d86357809908ea12445b04b659c6639e48c5828696c32d8c5b2863916c113761418199092e037c04580b90336350c26e86f916f238b41db83c91c551be61418199097e3a0c24b8d470df235126a1c283033212fc74184b7092e38cc70d86f98582350a26ec03f07ba11d404e86fb0df2200440987970f6625ea141c199017219f433983950506038c07680ef01ca03c46e590eb06fa350404884dd16a24e448b38dd91bae371c528824706ce36146f193ab868237563138ad696a312c425d8ea089bb0a0c07680e501e2350404880ef1b9643ac1be80e301721aac26e9391048e49c46ea918908d2387424386171d262d429c8c073058e038226ec199096e1372938c2471bb2378c6e386271d1543ae6e48b791a81355e6ab8b791c69137614180f101ca03bc0cc84b116da3ab47268d5716f238d41be862704a6137246ac7270e961ea446a44dd9d163872141c19901721ac435584dd04e20aec1be82830896442425b85d724e243ac9c892a71c8e4ee48b3937f2756026414891790c7e0aa44ff53b9893e4ede9bf9178a723025c3558199096e11b41f091091d0e022c0cb86b10d5e38649c89167276b02640de539184020114033843f00fe1bac408874927214ece317827ca1d749c40cc8283096e137415d84a9093643ac9bf8e8f812e1aac25b846d07c20f5c01b802d0172175c23484d90576022c05c80671c3a3a3c1008045086a01fc37588110d9e1cfc00d918d0212042c19e8d7b1b3e058c0c28e66a1d7025c3558199096e02e4234808b032e1ac435790eb03794ec621f84caa54f025c355846d07c200b423482c72452038407d90eca4e30a0c04b86ab033212dc23683e1221202e42eb846908de0f5c2ed852509ba0aec04581cf00ce030c38188110f621c1c4008797254e1bdc2ee92711d4a110c26552a780ce107c749c43b086a3a4a141c4dd06fa073c0cc808b0172019c3558283092e176c292923f254e3a745288d9d1d62042c0bc81550e3a2004394819ea54f066426e8283247e1aac05c84970bae0df42528499089a114c5b192a726fe136475e52a78172) (ReplayFast.packedGroup 6 0x3b1c25484a526864d121d5c497048d0e760e780190116019c1ce83ab048e1de4061870710021e5c38e890f16ca47dc1ce80190756073c045806701720664123877901861c1c40087970e3a243c5b2870310221cbc35585d70bba176c29280770cfa19cc0ce8bd314a20d9c6c28da3075a07da5e9cdd71d4a24660c081f2921f1aac05c85db0a4a019c87793951a810eae0cc86ab01a6037c25884b716da2d4470e8ead0c2e33345bf8ccf0c4e0e6c9cd8bd305fa0a1a1cec019033202e435583ab048e0e747118e1d1c4a1b040818b831232246c070837d25f50e760e7808b00ce00641d582470ef2030c38487f70fba0664355890f221245348d2837d17020e745c151a580ea02e48d28ebb1c72040c6a251a580ea073c0cc91658b8e1494216514d839e022c03380c30e0a204c39381992579243e3bc819901721aac9a2914d0c2e243c5bf8ccf06fa1b0499b8e38a29b1c14409874b0332022c355889906fa08049d98b808757073c00c81990116019c35580d301be194c3bc80c30e06204437b83ab22ca12bc75d8ebd0d822e0c1be8e3525de355a1d5c1cf0116019c06187090fee1f740cc83ab1c46389426ec4dd0b8d0eae0e7808b00ce030c38388010e86037c06981990d560eac30b8b7f199e0df41d186c11c72483c11f43ab839e022c03380c303321aac7638ebd113212b41d58b6186fa118e3128b80803346942318e110032022c05c80670d56488c2ed85d7048e14942ee8779229a10e45b0897aa447066404584bb097e12dc73b8e831cf2185c1ee926b244648963ca921590261ea2231c463234b125c24d849f0932091c8bc44638032130c05c86af0d561ab42318d538bfa175a6a2c095058a03826a1c09708d125ee03384391a81118e0e780190332022c03384bb097e12dc3bc80c30e061c143838811102620043d887a90f2e118c70c8e1b1c4a0f746a2897a88c7022c0e7806701861c1440987a90e961c0c40886f7096e12ec06f80d30332118c21c91af1d3a350c22d84570c4e00246a944638116073c03380c30e0a204c3d4874b0e06204437584bf097612dc06c819908c63a746a1922508ad118e04581cf00ce030c38388010f2e1c1440987270e062044375819901721aac231837d034a2dfc0828017000a042c30b841f00fa48f46d344638116073c03380c3273e226200cc1990116019c355846300324dac8d28e811cee074403a91091cf2091c3bc8e8301861c1440987a9242a488a9b5c6ab093a12648fc51a58032118c0cc80b9048e1de49a286ab2212022c0e7806701861c1440987a903324694221936b276a0df45c193bd1d894ed638487f70fba1c1440987a9039e066404593b511314dae03a9214a34b1c144098727039e066404591a5251e4daa9ded35327794dae355910900ea1c243fb87dd0e0a204c3d481cf0332022c05c889926d61b042e185df266e38da9a2c6ab1d523aac3608b8312320df47189337858a2b82873c06701861c0c40886eb00fe001c6cb4ae1812a0a1c17fc2ff01c1006623181990116019c35580d301be125c8738e811cee074488484bd1cf21de474180c30e061c1440888130dee1d2c3d492230012006499b8ae11c594cde5bc82871a9e0a3423a809ea4474d4c22b8e2d08ea2de46a750e7892e118c0cc808b00ce1aac0e790e70ef2030c382870910261fdc3d487dd22ca44249119337268a4ed41be935317064ef63608eb2a76b130c35786ab26d61b042e184c708ae314c9398b7909214dae7598e3908ae2de423a8d5ca68b118c033819921ce125c04581cf0ef2030c99b91650e121fdc3ee9223088603641eb93450a4a10aa9a2c1cf092e171c76052238d56442438288130f5206648d2933724461b046105223839e125c06f80d30332022c91153378e0a204c39381cf0332022c95ec899251f0df40d15223a72e3acc9a98e388b8f1b042e351a58e0620443759224a2cb037c06981990d563aa475586c117060df49968e30a1cf073c24b80df01a6022c25c84bd1d3a386415f80c30e061c1440888130dee1c9c3a587a91a86115c00492231aa738c45bc82871aa60a3404f4d43857e0334069808b08de11c423a8e871aa62de402e8e3122ca02ba231c1990116019c355849b0872118c12387791a863a047088e8303a2185c0618ccf0e061c1c40888010f621e5c26885b31a81350e23182470ef2126c0458067039e350c0614d45a6a611d47038b791a8938863608cce9a87091c38388010f2e1c1440987270e0620443d881cf119610e424d8d43251e185c71192d31b8d232e26186ad0d5e17e40cc86ab1d8e378c44c85e31195350e0cc808b0c913506209841f08460f5c1ee935105c63ad2231c4390936066404580670d56118c7408e1103a2194c74187790c2e030c66787030e0e204440087b10f2e13442d984228db7353c5bc8e2c88c710e424d808b00ce073c329877901861c1440987270db614946a080d90332065c05c86b10d5e19f4339846302d605941af81850375350604581cf00ce030c38487f70fba1c14409872701be034c0cc8197257a4ce49cb828b0a5a07e49668d888db71c1c40087970e0a204c39381cf0872126c0cc808b00ce107c324c017034113762938e208507019c38287071026200439387970506107a231c1cf011604140d04283839e0664045801707ba))) (q (ReplayFast.packedGroup 6 0x1aac75d8ead254e175a239c4970936127c24c93b6873b006416380b9193211cc00c82c725d601cc04581970172019c35886af11320e741db83bb077a0cf41ac8e610c9a0a8c9a782bd01861c1c400871d1a8e040c9dd4e618116019c5cb8ca3057a030c38388010e3a351c2578e609a8f019c6ed93271b3d0e7644c847300320b1c97580730332022c05c806716a2193495980c30e0e200438e839d21de45346a3439d9cf63a0c0819229073a03828a6c6ab241d351e3558e3b1c5a38d43608103123603825a8cb5116c22e5c6518d471a82232a6a3ce7b095e39da6a0c6ab06fa1b045c14ca396c23af42578eaa972f38d42578e3096c312cc25e8ea0913311cc00c82c725d6066404580b90d56104c44c83950776467419e835916c2350415191a50216328c5cb85db1a8e149415e8d4c96c3226400c80b9058e0eec1ac833d08e64bac0cc808b00ce2d8415191a519462e5c25884b71c6a3ab415e914c9947104c339867b0b52152c65151a59132006405c82c707760d6423992eb0332022c0338d9f1b1648a415e8d9d229b030c95e92150e09328e04586ab021614b464f8ca30c8235325b0c41301161abc35586730d5a19ec25f84b31b2217e42a58e351b3e4bbc085852d193e09e46a6489988e6006416392eb0332022c05c80670d562d84326936f01861c14383881310021ea43cb91a511324b8c45585d7254e453452083dd257a486a44cc08b00ce006497582c708e62d84326936f018601cc0cc80b90d562264907c37d1706228c36080e102063af25b0c47300324bac045806716c236449b780c3241e39ec2588e80a41f1c1440987a908e6364400c92eb0332022c90788ab096212dc5b692bd1d59364625f84b31d752d862398019058e4bac0cc808b0172019c5b0936f01861c1440987a91b2246967168e7b1d0648a495e8e789b23022c03380c30e0a204c3a5872703321aac44c837d1702069400a93b2913311cc00c82c725d6066405c86ab113238d4360922919a6187c7194b618d5612e42598ead1cf62d8471a447380320b1c05c84731933073c938447388e6006405c82c707760d6419e919d072a32649758d9126fe3a0a239cc9900320b1c0398199011602e403386ab234a4acc061870710021c74239937f21de3a0c7408e7722124e941cec39d1cf143be16392eb00e6066405c86ab1196176c2eb90ef254e377c1be8b811146189c9d28e9c9bbf14940338e310a7a362c71b810b02f20552465c6ab1d5238e4763910906fa492c75944738116019c64c8019058e469495980c30e0a204c3d492eb03321aac6ef88cb08e5469664c801925d6066404580b900ce1aac21c91a50ca64dbc061870510261ea49718e2d1d063a0495e85d7254e39e2971c70710021e5c38288130f521c9c00c92eb0332022c05c80670d5622ac2ed85d70a4a4a9c20f914d002e4e1a455c19901163b1c71c88ab257a3aca8d2cc9900324bac0cc808b00ce1aac6ef936f01861c1440987a9119638b474192bd1cf2025c9b648cb8e121fdc3ee85a900324bac0cc86ab11961b045c185c306fa178c6e44ddf80320b1c3268c9980320b1c97580b91bbe0e541dd919d24e20cf41ac8c99198236441514e619b364c9c6eb4d918116019c71582bd01861c1c400871d1b224b8c0ba8dcc998312f47304c999bbe006405c82c707760d6419e83b7077a0e54938919d25d6066404580670d5610e466082a319322e5c25b91a5057a030c38187050e0e204440988010e5e1ea43cb871d23ca14942e885dd257a37646ce817503ed4af61ee9352a3cb107c00b83dd02b236728d2c019233a4e025cbcb971c71326621c84130332022c03386730cf616a464c854b057a030c38388010f2e479435591a49983377c00c919d097e39b433d8ddf003202e416383bb06b219cc20984bf0a96130c35686af0bf20e5493892eb0332022c03386ab19324af406192ef04f2334c66085b3193d4bbe3558b8316f616cc5b752bd8972377c00c80b9058e0eec1ac839524e2019c38388010e3a4af46ec8d9d02ea042c2968154a57b1c1c40087970e0a204c3d4870310221bac21c8ddf003202e416383bb06b20edc06680d30332022c03383dd083e115c296846f08ea4d7469e82fd015d326633d86730826152c26186ad0d5e17e43558dc91b16178c2968c9888e738b473b8e83221239e4313847308b548de1be8b81170618e45bf5223834a001403f520fa5d638e425b914d8e0e20043cb870310221ec497592371c65377e6ef914ca34b327c21186391945453626193a90031377e00c92eb03321aac25f84b9097a399c6ef8ea59cee38c45b08e9c9ccf073c0e88e809bbf022c0338e670186377c75282bb1cb53a9600c92eb1bbe38aa733cddf087212fc00c92eb0e0620443d884d11cda12e421c8e2b1cb638560cc86ab05060df42d98b829bbf093c00c4d418caa399a00cc019059202e42dd490f81720b241db83c91b990eae15c918c873b1aac04a93411229006600c839d0cb239ea1cec019033202e4355867d0ce6073c1ce84970756175c12385dd121e2f4c8848a5106ce4dec1d68d4123a20d0458b863f1629350603b90ef1d8a1c646ef8de310224e825e9c1970d621abc9168e151d41243e35580b90332065c20984a9245a3af491490db058a3a4c97f8b4a8757125c35583ab264a) (q (ReplayFast.packedGroup 6 0xcf40fc82388fdf104c3558e3b24da185c5bf83a3199d0a0e1458283050d1bbe061870510261c9c0cc928e88c7073c0e28dd08387118c32880192666044c08881990d621aac33e86730d5a387473d8201039e0df40e1828f1bfa098c1af83cd075a2cda231c6510226044470e8e351cf60afc04a82d105160a1c0e7828383f20a340e141138032044c13d81130222006472684b326d1044e08880191c9a066404580671c82073c2318e570586030c38287070e12204c40087f70e4e1d2c3d4871d0fba0a0c723845d02264bac9c28e26822712bc03a8e411cae073c0cc8e090226459472a4283803239040e7808b00ce118c72b82c301861c1c40087970222066414192eb0ddd0a0e72b8e4d050612c45b244638222006472684b303321aac3f7845d2716389c97684628fdf006472081cf022239349c686ef9c4e1bbc21d8e508223066405c86ab0cfa19cc08884970936127c24c936b22f24ee49b487ff2212294473c8e1b0fde3a5a3ffc49f093612648bc849703321aac73b8e9d012e11b49c7916907c20df4743843f16951fbe1b38d9d0c530df41a08ad088bb1aac8fd41118986006435681110cb5116e1cd82e8860f022c03380c30e0a204c3938199000a06820e1c08b00ce030c38388010e8606648c38239067a0eb2089c0b90d56176c29e8525275d04460e180b902220b5c1dd811326fe0d3466041138032044c9b480b905ae0eec19e808b00ce12fc25e8e191d520acc0e88a3f018628ec71841139c8e12f49b4411183860664355811125d64dfc25c84bd1d4904460e1811101721aac0898307039e07347338e77240a364a183c1c30222044c0cc808b00ce1aac1838e771c2244249c582b31cf238b406187051026193439387a901a2032c05d828d05220a3c6a78df100b602bc237845b04ee068a183c1c3022206640458067056a030c38288130e4e1d2c22e837d034a0054183445d8386044415a8113271638c422e8075087e10a41ef8e2e82270664045806701a6037c25f84bd1cce386473b82bf01861c0c383881110021d543a180bb05d20a341d68287067a463471841118c6e00640cc808b00ce1aac7208e47039e442425e938b1c924dfc71392ed25ee2e045c180c30c522dfc38286951026186c39387ef034a205408981110ffd070e26180190d5a070c32d42838d5639047048e571caa07963608617199d070e0e1936903864dfc05c86ab03ca073c73385db0bae14942ee935683cb070c21c8019011602e403381e52666030c38187050e0e204440988010dd61c9c3cb874305060df4708918d00fe020c19e800902da193420f80d70a4a053c0b48d928ddf022c03380192666030c38388010f2e1c1440987270e0620443758271033202e435592ed114206940828017000a042c20f807d247a36320f2c01903ca1bbc97b82b31c211bbe0f281c308724e2c22ec08b00ce030c38388010e861c1440987270e0620443aa86eb0332381c716807f000a001c0d28239072e0ba20f2c0191c82389c9c781e48387130c00c86ad0386196a141c1990116019c91141c38386037c05c84bf0506399c87591d8850712e425f81c325d6037c21c84130032066405c80670d5619cc33d8283076e0eec1de833d069a0d642a586ef08ba0ac437c8c9f04f22dba22ec4390032022c03380c30e0e20043cb871d23ca1be4736845d26b11be672a852d1b191bbe2098e391c66362c1ee91cb0a5a1c8c3ce841e850712e425f843900320664045806705064ccc06187030e0a204440987b10e4e1344377928f1d011bbe21c85df1c2a39fa141c4b9097e070c97584390032022c0338e2d1c720a0c71341c38986006435681c30cb5029e3bc86f9014d070e06f80190172019c25f81c3017a07447338e231caa0edc1dd83bd067a11cc3688e3888e7037c069828b050e07e41469102838712fc06f8019011602e403381c307760cf42398e231caa0acc0618a3b113111ce00c847304e21bbc48ad29105723822377c4730172037c0e183bb067a0edc1de84b908720064045806701861c1c40087970e861bbc22e939d1c351176045806701861c1c40087970e0a204c3d4870310221ec421c819907ba117420f8525250a09dc26885dd25dd1bbe06f80671c920f7420f8e3f0a5a4a346c6447381be02e40e183b7077a12e406984390032022c033847305160a1c105828d113224541598de5008601fc37788010eb20baa48ac0df0032019c72491b307ba010c03f86eb10221e4c901841e9133037c06980b9076e0ef42398287051a019c061870710021d0c8c380b901be0eec19e80d324023822239c0671c4e381c1599252838712fc06f80d30872066404586ab03863a049cb8e3906fa2d2a0e1c4b901be034c21c80190116019c44c84730516082c0f28e111c8237c415981c283cb130c00c81990116019c97b81e501860f7438288130f5211743168456913312e406680d30872006404580672666030c38188110f6213442668e1508de39e4720847508e202ec6a7923b1ce911ce25c80190116019c7138e2d05070ad40618283073b149c71b4019833202e4355801900e64bac163839d092e11cc64c93790c9a4c946a38e83094a226408180e1123618fc48a4d47a64a066405c86ab11960df45e988a3274932662398497058e104c25084a7113248a432a922c9133) (ReplayFast.packedGroup 6 0x6646dd8eb31c36471c0d58d9d020a22661a091068f5303ec0e046ef883e19268d886ea875b006405c86ab1b6a38b404983ac88c7006405c86ab1b720eb4718445b803202e43558dbb1c660eb690481aa83330064139845103310b560e981d71b4a471c6e04199811e10e403381138186454438140b180ce023c8eb926a8033006407680ef1b9602c400c80ed121d04467088e830d5639dc30b8ccc8163006407780ed0162372a060c2f301c102c60cc801901de039407880b10cb21aac7268e7b1d7a48dc6ab40b1803203c407780e3033202e435886ab0d5a02c4259865502264e4c720809106fa228407082d51c1203041048ad1079a4c241bb897302c60454728817f1ad9030605c80b10966195400c80f101de044c720837d03321aac07193930122228407082d51c1202cc05a87a88163006407880ef0ca6393200cc019018209ec06080b1092e4da2060c0b10032066435886ab0d5a118c060847302220df45c08b830c7e0f446f183a9877e2cda088c0b10182044435592a51d0644242548bd28183192406082d52695030632480b1017e125c05c806700ee1aac37780c107523a0473b85db1ba214f42928d931b46042c9af871910221bac03d804508b5030637783ad08c600640cc80b90d621aac33e86730d5a0df406083d104122cdc1b383bf14a2375a060c8990d560664231837d114202c400c80b90d621ab471180c115a208241a083cd1b4a0ddc4b98163022a3b040bf8d7e81830df40cc80c11c452266231837d033202c46fa80190d621ab43ff8199018302fc06087a98116019c19e918d0e8e1f7c39681a28ddf19241d684630162065c35886af09424e0c05884a70942044400c819906fa1bbc747923e8ddf09c435886ab1d6646241548d5d052227d2324c4630162125c088819901721aac33e86731cf64dfc1be8e1d0c923a848848ead09464d34921834106ce2b42324c0b1092e4dfc08884a1094e3ab47478eba875b02c424b937f0032390423180b1033202e4358867d0ce61ab43248e4708ba128c72a8a5107a20d9c104c3ad041119260588111003212842538e491d1e3952231c0b1022200640cc80b90d621aac33e86730d5a118c99284730b8e12a42529375012a0b343248bd307a21fd48848a5106ce39e4368c3bf0411192635591f88b8f1ac4355867d0ce61ab47418e3b012a0b341e88de31d8a0efc0c08209130613761b8835e88e747f472b446381620d4c716846324e6112c2518e971c71118e8b4934886a7125c9c541139c9a389c168919081630064058811304f5070e0338472822702c4089811101720b5c1dd81c305620d4c9a5833d011638741ac937f1b3e2d846c8810b039a441a1a9c11303860ac405c80b105070b5c1dd833d076e0ef403386d0838702c416b81130222194405c83bb067a0edc1de80671c6a025416691810516387414681f90566440a058c1130032066404580670d56118c05892eb2622030c38288130e4e1ea40e1835309ba0a0c7418e77221239e432493528507118c14144dd86a6070c08884630116019c089801901624bac98880c30e0a204c3d4870310221bdc0cc86ab09ba39ec74192bd1cf2025c8c484ad1ce2353a26ec35308c6022c0338113003202c497593110ddd0d4e0e1811108c6022c0338113003202c4975931101861c243fb87dd0e0e200438e81991c5a38ac1a98b511c621374039842c89bb38ec0cc85251bbe171c465435389ba02c49758e2d0386118c08980192622066405c86b10d5a0d4c3ffc3ad07a208221a9d2eb01161aac19e83532586362c2ed810b2731137605892eb022238d471681c31c76118c04580670226006498880c30e0a204c3d481990d5612c425688ab1c661b041ee84570c5a334a0e1c11108c6022c0338113003202c4975931101861c14409872705aa070c26e934b1cf513760cc828381164a3a0e1c2d525d64d2c71a40b18222118c08981990116019c35581c30ef2030c38187050e0e204440988010dd61d54393874b0f521d0c26e80b1050639ec73b8e83221239e49a983db08b7438473a4283833204441388b510ef2118c04586ab06fa2e040d2801504fa0a448b38283060f4974712428388c6022c0cc837d034a001408286ab11422e0c05c8067231a482c03d833d08b605b40b193888163137408884630116019c0e1877901861c0c40886eb016239ec73b90e11cea0114990807e8163137408884630116019c0e1877901861c243fb87dd0e0e200438e81990162389470c91f71c3a01d425791651c4502c626e84630116019c0e187790186044c00c80b10ffe025414180d701be0c1c6fb80bb051a10a401c828888b71aac31c845b17010c1e045806701861c0c40886eb1d560c1c870807f1d36110476247ff89ba070c089801903321ac435586ad1c7649cc225939b11961b041e8931b1b910a0e04a828302251376231808b00ce070c3bc80c30e0e20043a1870510261c9c26e87ff06fa384498b8e828fff066404581a289bb070c3bc84630226022c03384dd1c2238b474180950c2e365c3f7c1f905120a3405d44dd8332070c231808b00ce1de406187090fee1f7438388010f2e1fbc7128e070ffe2d9426e8e228fff037c9d647ef8332070c231808b00ce1de4061870710021d0c38188110eaa044c3f7809501760ba414683ad0512)))) (q (q (ReplayFast.packedGroup 6 0x66605880df01a61aac05c8463035600d48e380d9048a066249dd3332622389a122c67d0ce6091412b836088b7232c0338d6b1b1638d402093648333037c06986ab017202c423181ab006a0a2c08b8105238e006425f82d50966232c24b806725ee116c04680c30e0620443758199119638746cf8d7b08d305c4920419981624bdc00c84bf05aa12cc46580df01a61aac05c8463035600d414591c7020a045c22d808d0cfa19cc1b386b10d5a06643ff4463803212fc16a84b3119612f424b80671b6236ec6de8dc11b720ad4047843901861c0c40887b109a2177c6df40b1803209cc05c80670d56194c0588db50f7e3a0c04981ab254600dc08b8d7102e2118c04682bd0c4e39e4884846d1cee125c25684b7119639ec740843903aa28f2231c0b1075a0b1471640b18ca602e435786ab08c602c497582c70f522e5c26084c3012e11a423692b7272102c6231801901721aac058893b012e44242368db9006e06aa49dc0b10ca61de4231801904e602e4355893b0126471c0d587a9005200dc0828117058a2d445b0862708523a725b0d1c71c66362c0e9897a96a3019c6d38e3b1c4a074c1a091a116fd25ee3558093017206ac08b8105238e00641398067011e12943138e071ad6362c0b8834102a61c7c3fb8709018603b46e4493d80320b543558093017206ac08b8105238e019c71d8ec716fe0234992871f0fee1c244bd80c29277006405c8db9098201d499b40b18ca61de423180190172019c35580b10bb6149449d844b012e11b401c803707ae45b46e18dad122612a4212879b0fbe1d1c96b801900ce482c6d7493b88c61aac05c80b10bb6149420986530ef219cc33d893b238e151a49dc413245a00640338dc31b5a36ec260861707ba0a742128dab0f3607ec3ef8747047502c6329877908c6006405c80670d560b54058844b012e11b401b83d707c245b46db8dc31b82244c21a84a90d82108449e879710021c1c06180e51196462469f40b18ce6194c209877908c6006413980b90cfa19ec91680b11276471c3d483670a960b144b9808d16a2189c1718eb31b3a1b045b04b518d56024c05c81ab020a471c00c82d51b4e4ce471283411a9a25ee0768de29277006405c8dbd1b8636b46e084c102061b0430b8095058a24ec07040b18ca6104c916801905aa1de423182730172019c355867d0ce603c40588093238e06ac3d48367020a045c162897319820234061870710021e5c38e897b16fe14b48ea40b181e2104c91680191b8636b46dd861701611ea635886af0d561ea2260c01926a9118e23184c101be036432992eb172e471c35580d301722d42651cd8b25a237225cbc01904e602e46de8dc324524a22260c01908c62f4c16a80df01a6194c13980b90d561de42608ca31a9e471c0d58035020a045c1458b970c4e355c88492291d41355e6a388cb095e3a726a7cdbd095e36e25e9c0df01a6006413980b90d5612c45b684b71b7a3ab40d58627006a0a2c71a44c18ce6194c209846301be006405c867b098248a475e8dbd1c3a3aec30b91c70d82367c2a58b618a5a32da260c01905aa194c3bc80df01a609cc05c86ab0cfa19cc26091c703560d9c01a8105022e0a2c6a380ed12e6378c3138dd892e738e464c8bd28983125c06f80d3003209cc6e18dad1b764a240478b79051634fc0fc80e52599118e06f80d901a6194c00c80b90d56130423182d51a9e4bac9988b6112e5353e00c84c108c60b5432987791a9d118e06f80d901a6006413980b9235e4e9425b84630c4e3a726a7c0f1092e037c06980b900ce1aac4b991c7035600d408281170516351c225910924e638646cd8d77011a0d040b891de9a8f125c00c827300ce116c04680c30e0e200438e8b7f0c4e386c6ce8c9f1af12dfe0338da71b02327c712445b892e037c069806700ee116c7038d8b011e0d0406191e324cd25ce078849701be034c00c827300ce1aac6dc8dc322124a246dd829d16f20a1c0478dab1a7e0a34061804308ea48e404f44c18ca62dfc8e3830701b21aac06980b9035600d406f8972860f037c06986ab017206ac01a828b022e04148e3801904e619f43398367098212dc1838ccd83a6369c6ce8b658c4e362a183d33101e2125c00c827300ce2d9464c808d01861c1c400871d060e019c30b8da71b02327e1a0926496cb03c424b80df01a6019c0588eb51c36116c6ce8d790402023464f44c1a38e19f433983670826037c06986ab017206ac01a828b2662045c0828037087203c426184970032019c16a84c108d611bc6608b65258602340894cc180320b5499880671d8e38e47118da51afe023430b8201193f0d040b891dd16512d9699880f100ce2d9464c808d26c5326671d86171c0d2d9699880f100ce2f4c0468b6497a738ec7038d8b0d820d045944b7f803209cc6e18b7f25d618846d74b7f8032370c161843901e2125c13986ab1b5a185c5bf9289096e37045b78e2096ff00640338b79245e34fa5b7c0191b8636b430b8413058603c4261849700ce0b542608dc10d8224f45b2c0c30e061c1c40888010f621e5c98a4b61a38e2d460d5803512e528ee296936092e719f43398245049e0d82487c2bf1c0d1ea604981ab0052045c3d480e0919703b40788dda915714b49b08d7a914301040b8807a8333006425f82d50972125c06980b90d56) (q (ReplayFast.packedGroup 6 0x10d420f85250a5a176c6e0445b803202e403391c71b62474c6e180ef0952030c381870710222004375879708524d4401b83d707c236dc0228435263d10a63568307895a196a122c4b926fd0666355803d2212006405c8067033202cc05f82d5096e176c9a887930a4a0f5c1f091c71b6e36e474980450dde01fa0ccc0b125ee1aac01e9109012e112c00c80b9033211746dc8e1901de471c0d5811714790666058803d25ee020c3559109012e02e433e86730cf606648e381ab06ce00dc2368307095a12dc6cf8e1d1d7a3aec2a583410d8214b45894199a5ee020c225801900ce370c6d88dad122612a407792b903324d441f08db7086a439c36f80110475066600c8dc30952112c4898dad0d5612b425b81991b7a2dbc48840838d56442400c80b900ce12e49c79351006e0f848b68db71b6236e48e98045086a03bc03f86eb10221c0c061849b0ca236f201ec01904e6020c01e92eb0982471c6668083007a4bac26086ab012602e40d581170162118c8e3801904e611a4998824500ce01dc35886ad085245e46ce8d791c6601040b8808d2192030c31f83d10fea0efc0c6898a8853020c01e92eb09821aac04980b90356045c0588463238e006413984692662019c03b86b10d5a023c3ff8429018612942298d8102e20f446f1818d077e260a214c01904e64bac3ff80670e06204437584290c4e22846b544298e06204437580671142360201ec245010602c43bc803d238e10a40588083048a1de401e86ab012602e40d5811708c6471c5b080830ef202c4122803d003209cc22d82710df211cc25284530b8d1be6950808f0d56024c05c81ab022e041423191c700ce030c38388010e3a1be4047893c8df3019c6c68d6d193e382222dc6ab012602e40d58117020a471c4bd8b50807b006405c8dc3098236c46dd8db91b5a023c252803d03a60b545288d82807b03bc04a801900ce030c38187070e12204440087f70dd61d543a187dd007a360c1a087ef047100f60778095003202e45288dc10d8200f401a9322807b01d404a801900ce116c1d0807b1b5600f4022820b00760f7c6db445b803202e45288dc100ea019c0b6816302ca0cf429282390b8a36fc003856f00fd091604180b1003209cc12292eb0982471c2318469199a13043558093017206ac08b91c72662104c91680670df2116c7198d9d1af20234020817101861c0c40886eb148201f222dc6ab0172471c20986730cf61b549988067011e030c38188110e5e1bac00c8273238e1ffc3558093017206ac08b84b108b6189c94c8de312130efc0f846f989821aac04980b90356045c08291c7082648b400c827300ce1be404780c30e0e200438e87ff1212189c99c93611b0124260338d6b147638e23ffcb651b4d1be60338e331b3a35e4759808d02e214b475c44699c92389c3138e56848b104c04180b100321de43ff91c7048a0b543c9830717a5091605880830ef21ffc3558093017206ac08b8105006a19cc8e38463082619ec5c186d501061de405887ff0126471c23186ab017206ac01a8105022e2e0c209922d00ce2424061870710021c74234808301621de43ff91c712121aac04980b90356041433e867306ce118c209922d048a1be4950893d851a24f2484c67b0ce6104c2a5808f1d6a367475982e30a5a242249ec06701751be672493091b1a1be40478d4c848b1ffc04991c708c61aac05c81ab006a041408b8b83082648b4033824512e624f40468d5e9707037c1458d468fff104c91680191b8636ec6d687ff039236a23ffc617011e00646d880ef00ce365c0fd92bb1b55066604a801900ce037c14581f91b2e08ec16a86df08722f4a041c19926fe06645c191c7010610a60e981c91b09020e05881991706024c8e380b908c61aac0d581170c9a0b4408292f700ce2e5c2ed85250106381c6c48d691c3602340b881550e3e1fdc38487ff0185020e0cc86ab017202c40418b830126471c23181ab0052045c01b92f7085228f2660c34102b11ffe33e867306ce02c400c82730d621ab422987fe972f02c40cc8b830126471c05c84630d5606ac08b864d05a24bdc0338b971c0e45cc6c48d691c4602340b88df523812e5e058819901062e0c04991c70172118c35581ab0052045c01b92f7147a19cc33d9198947b366c51e8d76970700646dd801927162dfe6d7862504e5020e0cc937f0332104c04191c70f2602c423186ab012602e40d5811725ee1934168824516c3386c6ce8d79147b0d040b889588f27006405c86ab0ce619ec16a86d58a8e176a231c0ed01de372a122c3dd0942023c97b86ab012602e40d58117020a471c03380c30e061c1438388111026200437586d30e3a1d0c122846308d336246b486d526c1118e3558093017206ac08b8105238e019c100801b008235841a0918c848b1aac04980b90356045c8e38d6b1b1611a47034083833200646dd937f07ba128405880191b6203bc1228dbf0d5602e42ed85250032019c21d841f0f2620443758083030236a2122c0191b5a19341688daf0402128404782b501de09cc03386ab05aa030c3818707102220043aa87b10e86194417282e9047236f413b839f087213342288b82833302c400c80b900ce1aac06980df092e12cc25f84bd11960b5423191c7035600d408b828b1276066474e8d9b1aee023c02081712381) (ReplayFast.packedGroup 6 0x109c123865506fa19ec339854b092e484435786ad0bf209149be81c30216386c74e8eb3034a2262122c6ab15a24bbc71183411b49070e24b857b26fa37846c8810b01ea46b205ec67d0ce60d9c00c86ab1a22340c68f90e30c5102c632a82cb0cfa19cc1b380190d5e1aac6898e2d1c66381c6c5806f01fe0d0405884bd01c2024444888870922114444140b19b161aac339867b084e38c42a58e390a5a15ec586403d816200f405e935483333b1c35786ad0bf2066475e40bd84d602f20ccc6ab06fa35045bd85e31bc502f600c86ab1a22347c6958d3b06fa189c5c090e314a23a2c693403d8caa020c05e8dbd1b5203d401e8246817b091c32a80b1010612fc25e803d017a06940cc8de101ea36420d2cead01ea37620ccc37d0d5a1abc2fc86730cf615ec2a092ee817b39ec07a8dd08173006468480f51a5d02c600c8d1304ce38aa041c08305760ae47084083921e38b201ec4bd242212fc24b865523a60064061803d0606020c0588d0504ce36ca058c4bf003202c4059c26b1a3d02c619e80190412438c1338e630af639b2041c497097a4844061870710021d0c06982cb010646546d64083892e12f490880c30e0e20043a184bf0cfa19cc041835f231a384470d8e230af60822053c0a704f9020e24b84bd2422030c38388010e861c144098727097e0064041837d014e099c11c8d10814f005410081a51c3615ec71140838032099c68f403d8e121fdc3ee84971c6636bc7188e351c7237242bd85e3073a170200cc0b9007a020c00c82d3076e0eec1de833d06b2029c058924f033212dc3d440b1814e0064122803c814f00f400c80b905a60eec1a683b70d621ab41ea80a7007a006405c82d307760d6419e83b7077a4bac3d483ad033212fc15140a7807a006405c82d307760d64975808323b627ec2604019807a02e435580a7012e00640d5803708da037c25b83b707760ef419e81988033029c04b80b1010602cc05e803d003202e43558dad1b620a0c6d782cf076e0eec14583bd067a00e40e1846c850702c400c8db11b5a00f413d8083016602f401e80b90505029e05380b1007a0c1c13d445b8fee1c521d6c083003209cc93e862725010c1e01e80b905ae0edc1dd83bd067a066425f936883331aac04980b9035604148e3808303324b440ea8de0833336140e58da4814f02c404180b3017a00f400c80b900ce36b46d880a7012a4604167828b051a0edc1dd81f921a1029e00c8083016602f401e80b909820a0c6d74083807a06640538083060e0916122800c860f00f40cc80a7010602e416983bb06b20cf41db83bd25d6025c3558307035611ac3d481050972328c15e82a2860f02e40cc803d014e116c04140a7807a02e407680f11172118a041c199012e02e435580b1010606ac01b846d01be125c25c80a7060d020e0cc80b1007a00646d68db10566020c13d4199807a006413980b90d56066497582d3076e0eec1de833d06b211744658b89075a024c0d58463020a195465186270545117601e819901720b4c1dd8359069a0edc97586b10d5a11741ea86ab0b8e024c05c81ab020a00f41dd833d076e0ef400c827300ee4b3c96a8ca304f209d417e89468b8f00f405c83b7003209cc2608daf056209e413a8db10caa171c9ad82fd1095171e6de8da91b061abc33986ad0cf612fc25e8dc10a9617e49978db888bb00f40cc80b905a60eec1a683b70d621ab422e83d508d71aac04980b90356041401e928b05a60eec1ac833d076e0ef4975807300ce1ea49678ca3019a125c046919b0186358c02090c888bb00f40cc80b908b70b4c1dd834d003236ca0ccc03d0cfa19cc0cc83ad238e118c214d2dd260e0f241b143ad81da00646d44199807a02e4355867d0ce6066415783b707760ef419e83ad0126471c0d58363006a04141e4828b122a328a1d6c03d01720abc1db80191b5a0acc89f8db0833302c401e827b0332125c9b4803c833300f40cc929d060f1aac04980b90356041401a91c7007a019c1db83bb05160ef419e92cf1946023406187030e0e2044400872f0e3a07c40a98d84833302c401e8395003236c46dd8dad033212948dc4199803236ec047803d0172019c0618a3f0e0e13046d7880105ae1d0c63b83ba816300f400c80b90cfa19cc16483b707760f243888362807b006405c80670d5602c401e8db50f7e024c8e381ab08c600d401b8105022e066473c910908da11ac73b80df092e12e425684b708de0eb4145936f1d0202340ea845d0185066600c803d0f7e36d43558093017206ac08b8d7102e202c423192a304e6023c0cc8e1125d638b449d86271d060c1c99a81d513f63a02183c49726fd066600c803d0f7e06640e38dd0833302c401e8e4100321efc6da86ab012602e40d581171ae205c423192410dd6204438c87030566023c08280670186055424b84a30a4a176c740403d81620064355803d2212066403992eb1276091418381c905aa12dc3c991c71b510c1e3559109012e006405c86ad085236e40d58037060e11b2214c6ab012e02e4033845b085206ac2318037020a045c236846b092e12b425b846f08ba030c0468d8b120a38e222ec0670e061c1c40888010f621c7422e8d9f11563aea22ec439099910a600c80b900ce1aac6d88d8323a6370c07784a901861c1c400879708524d441eb83e11b6e))) (q (ReplayFast.packedGroup 6 0xa1c146803d25ee073c045825d1c3639246ec806b077e03cc1a9918684bb00f404182d1250e1ac404a82d1050e0a2c10582ad00560a3497b81cf011600641a9825d097e038407c834d1a2d097635686b107a24bdc0e7808b060e0d3407c80e1096612f4908808b039e4bdc12e870310221d541718de101e64ca21a6c0191a223424923806b077e461a183c0190d5e1aac3568d171b96395407c857b01c212cc2fc8e4d0bc62f3c5bd839b1989020e43f808285ab0b8c711423f8d5a1ac401e83d11c0e029c11f4083807a020c16a42df80de021a16ace3306fa386c10080191a5601bc72492f7039e022c35886ab0d5a0f446ec83bf01e62cfc13e80f900a20a0c25f85d70bba021c0b681f70e6a1fdc3a793b285071aac59b8b430d5e1ab475985af0bee2ce213ece331c921ac49874083810612cc01e92f7039e022c35886ab0d5a0f4413e8e071c12371c1be83bf01e6225c59f8b3708a615ec0618e230e06175c40885dd0e5e07d213ec6ad0d6200f41e8808309664bdc04586ab00d6029c2eb85db0a4a48d407e82d506fa0804141834d060e0e741ac83ad07520b7c6e6827d0e9a20043a18239073e27fc13082a686b319f433984a108a60d646eb43ad833a48c46c2439d877e0ea21a6c0190d5634246999247077e2cfc59b845108a62ccc0ce848b1a06348c5988a510866349a141c03d010601ac05392f70d5a1ac41e884b30d56176c2eb923505aa0df407e85250032345c6e5806f00a20c1c1ce834d075207a471f9305050636321d4cb3f08a21364599439d8cfa19cc25084531c8e0d6659f8a5106ce1d5a1a6c0191a2e06749188d8c85ab1aac25985d70bba176c35686b107a24bdc00c8d131c4e372471b83bf01e60c1c16a8b3f08a2114c599920d091638c4717843316610c1e028867d0ce608241b3815d21b90b560e7808b0cfa19cc0fa87350fee1c24061845326ce276c528836685471c2406140a780d61ab4358803d07a24bdc0e7808b022248d4151837d060e0b542bd8de1077e03cc59f845301861c1440987270e96029c1478e0304c239b2183ce5505c715ec16ac26d048d0a8e0288099020201bc35686b107a2130c33e86731c4e372422786d1048e0d9c141c187010d044600c86ab1a26345c68490e306fa0ea2041c1111c0e0df401e8e090d621abc35586ad07a2371c1df8b370af6020c71142478d6219f433986ad06be0f341044111807a044497b86b10d5e1aac35683d1246a020c0d1c06b039e022c11f837d04ba1c144098727048e068c0cf810b26f9097612e8e4d1bb63aec079930c84bb126406180f7240d091e07c9230847f1ab435785f90d56389c6e48e391c6a0efc2bd85e3179d044600c81111a250696084819e82230df435786ab0d5a070c041c4bf1aa500f601e80cf01b6020c43f932d26a9020e0d28083003234ac1338e6281071ac435781110cfa19cc11f83670ca6020a11fc653007a03240f0923103cb006435886af1a76438c69b8d410222344a0ccc57b1a8206620e1c6ad0d5e17e400c86ab21c634dc6978d090bc62dea0d2c0190165020e135808282232de40de40bd86fa3752041c0191a260df40d2403da57e0064059808b010600f404a82c5051600ac143828d16f20a740e78111038609ac00c80bd1a55070e08184af01c102f600c8d3b094a344403580bc822300f404a82c5051600ac14e8b79050e0a34041808b039e09ac9169211003234ac05e81110337040c25880e0822300643558d111a76349c87181e51a6d020e01e8095058a0a2c5bc80190d5e19f4339867b0caa12440cd84bf097a020c6e08db91b6a36ec6828dad1b7a34fc088847506ce360c2a583410a5a2bea041c03d033612f425f86af16f219542488095058a0a2c13880190d5619cc33d80831a3e39e473d86db1d0239dc08884750af6364c2a5852d1889066e04a82c5051600ac57040838116020c32a803d012a0b14143828d05162de414e82712422109c9b3819b0222070c70d8d9d1d3a3ab46aa8eb3057e0d04085852d01d635320e1c4270ce619f41b3921101162de432a8095058a0a2c0fc8287051a0a740e1810b047e15ec17b8208847f3aec7548e031aba0f74024847501d6027c00d93770df5070e35784910d564df46cf8d3d08ea2d6c62983a315f9066e00c80bd1a55044601a802b0cfa19cc33d826706be15040b540bd803234446978d0d19f60afc024847501d602c697a809e807b00f40419355039e07347338e791c2238b47418d9314a2189c73b81110c2e066c5c94083810636d421382d48107109c733403d803200f40589355017a091c059867d0ce60d9c04186ab06fa070c70d8d9d1d6a01ac100810b06822b6c56b86c10c723acc11f84bb0bb61d1c29287df0e4205620e1c67d0ce6070a123c019016619cc05880bd26aa19f401e836706fa091c70d8d9d1d6a0b8c1a08ad4848f02f405893550cfa19cc01e81c386ce070a122c6ab0ce619ec36a41c386fa09ac0d2c0191a22340c9d58d3a817b02c49aa867d0ce600f41b3808300321aac6898e2d1c66381c6c58e3b00d6042c1a080bd0826069425d85db0a4a056438f87f70e8a09746f381fb047106963558e3926e21b0458b40bd9c7638c464c861f164d02c60588b7f1b7502c6165803d01624a5433e867306ce020c8e98427017a06941338e5a834b) (q (ReplayFast.packedGroup 6 0x34ac12a8e1b04c237e40fd8e7925ee471c6ce8069068208e439f88110eaa19f433983671c92065c13986b10d5a0f446ec80f3077e2b241708277051a4a84719410584da070a061c6ad0d620f448e381110cfa19cc1b3808f032e09cc97b820908a61154228823f03a6041406d81591b96371c6e2834122f647cc3a387df0e161b7406180e92656041c0cc415983a64bdc8e3811102b206b4123415982b20b540d583bf248a461a0d5cd491bd6389c14a8049016104168e3811125ee08fc04986ab0356041408b824f1b8e37146b1834103f6013411c825b80364b043a3424f8d56024c0d5811703a64bdc8e38111048f091c07983bf0186461c381828d10224a8439781f102de359c1478d6a848f04447048d6d1bd64c240fd8a37034508fe8e38d851b1a361c0e480f3077e461c146828f2542362a0e1c08f032e09cc8e3809300321ac433e86730d5a347c68b8d03056a01a40e983d1248e34240e183bf25420b341468367230e114c3684187a5d601b44648d9b030e1ffa0e1c08f238e006468b92471a06342403481d3077e070c67f810702de08fc0ee8d370946030c381870710222004397871d03ee054c0aa833d0b56082211fc019238e340c034808f0d5607c4399873510021fdc38e870902aa030c29284970946176c69b41c38032344c68b86b1035a33ec15482910c4a484a0d1c10702de054a059c0190166093c1288d1a8333013400d40b98032346a059c019016600f48e3867d0ce60d9c13580b8822301a40358d888173065c13991c7012600643558d111a563424681806b057e023c0e483410ca634ec25286271a264a8414e8b79058a0a2c1468d0d19f600d40738049016245b422881dd162e1b0469b403d803200f405c8d0504aa36ca05cc0b9007a006468f82551cb502e635686b101720f4401e92eb022239246ec8e33077e0df45a18b3f050627ec75a86391679056607980e71a91044601e80b90d5a1ac41e8825925d6006468b811113f6066205cc03d0032070c01e80190346056401e92eb23a609440e792eb26de006469d8d13094a189c1be88ad11aa204c38280c30cb202e20acc03d058e05640f2c4bf0c99056601e801902b2070e1288d1e834709446954159807a056412881e482b300f4975865504a205620c3c4bd26fd056600c8d1306fa070a01ec03d1b6600641368d04817b078452840a780ae437201ec03d0105021e00c826d1a3d020e00c8d1f04da396a01ec083007a4bdc0e7808b0d6219f433986ad07a2021c06780db014e386c7248eb51bb201ac1df80f303463acc0f083671b3a49dc1a08ac915d20df431f83071c65029e04380db019e1ab4358803d07a2020c00c80a703c202f414382d502b234241368dcc82b30a3433e867306ce082497b81cf011605641df80f324ee114c30f8e2500d6461a0acc67d0ce60d9c7048e5726120b8c3ab862d02b202b45664159873602b458140bd8cfa19cc1b386ad0d620f4497b8159030e371c6e48de31b0a0d0405e41878412073c04583bf01e649dc22987ff00d2030c38487f70ef6187c0e78e251c760d0412d415988d24bb498040a78d5a1ac401e83d10106006405382471a2e38246e584731cae39540358186810f00f404192f7039e022c35580871c3639246ec806b077e03cc0ac81a31d6608fc2eb917d0e6a1fdc3ad9328847f125c1a641a39bb2073c045932501861c0c408872f03ea178475841599c9237641df80191a5601bc35686b107a20b64719827d06fa024407c823f0505021e358803d01060064357825d02b2091c91a81a31a1201bc02880f91b9a021c0c481ba85c7187c93b41a3a5ee073c04586ab077e03cc1718e2523a2068c2eb917d0e6a1fdc38480c300d248445288d8883471ab40d142e381e60efc0e7808b0d5601ac17184a501861c0c408872f22fe0d36035809501be0c1e143828d230d0b8e03580f3077e073c04586ab05c6175c2ed852522fa1ccc39a88010fee1c7438480c309424cf40858cc085c701ac04a80df16da0a1c1469182848f1ab4358803d07a2020c355830705c60efc1238e2523a2388c2bd88c3030d0b8e1718de0848f1ab435883d1048e03cc03584a50d5a1ac41e88187094a01ac0e7808b0c75091e079806b25ee073c0458ec7264a15ec06182470da21c1c19e88010e86098411c81fb1c090c1e00c86ab1a7634248718d37077e1b045eb41598d5a1ac41e892f7039e022c00c86af0d56345c7048dcb08e6395c03581871caa0c1c1a685d70bb614942fe8359073a29446c69309021628dc0ac439d8ce619ec72385470c2e47fc90c823a86b302540fc81fb05120a846f5423b80d608ea1a6c06b1b96025406f84b109760a2c7268e4703f203d48cb430780d6073c04586ab1a92039c061870710021e5c16a80df0bb614940ce8d8d14a2469a16ac0950d6246d41434187a5ee073c04586ab0cfa19cc2bd86c1048e08245eb8367030e27040f681e90b86030c95a87dc84bb1ab4358803d07a2020c16c825d014e06640379235012203e411fc0e1034712c432d4199803234ec6898d090c4e0df49d340a7807a020c35686b107a208fc0888199014e0b520ccd23502224bdc0d181991c45097697b867d0ce611a47048e2725da11cc72b88ad17362cfc360839f11aa1d5c72a881306ce1d04528926f1c8d020e04182d1012a) (ReplayFast.packedGroup 6 0x5041bf4a518986179a520c5630a1e04940e04a3f89ea0f2a17fc2ef05fd24de3158936947b4b141e14a3b89b217ca51bc143067127ee09d842a93b70c341c349bf84160a121e6c2f70799260e2cd86be92f7201c35349738962137c0704941828610aa3cdc2cf12810046035879b243e467c91380110475251e04784a50d7924f62d39119071a4eea49dc5a103812456324807c92272444837844120cd244621a843b20d1243e4878eff01ca3d82487c0ed01ce3b4a2e6c5cd09f60f2a2fdc5fb0d6a17d23f8c09b0fe207ca482c18502c523560e9834102a5232e27d85950b920f2a464c19502c5230e1ef853d0fc91c8690b87209173182c34243eb87d60fa434248ad87220cca455c59f091d22860a385a503792266279839c90cb07ec1d088650471225e18c8332910f127435e484b80e2077c0704819807e10fc23d807d102b4b9404e481383c2058a408c0e5007e01ea404c2bd244d200606f84e08fff168c35f47fd8592078c0cd47fb83c61fb23fcc5e509951fde1ec841e8feb04540b5425d83be01c412e47f383e602743f8cce70e611fbe1f1840c8fdb0b5c87947eb897614f41ac47e78d9e1bea3f2c4bb03551f7e85b84ab21691cfe92f86cf23ce1cfc03e474381e6011c3a147dd861a0e023e9c47b01391f462d1842a8e870a443a147cf8bca07ca3e5c4af09c11f1632b86be8f7f00e420547bb8de21ebe23681f28f53494409747a581ea1e923d3c50b02611e962f287a38d7a468a3d0c155260606823cbc28d015d1e4e19e8d4c8f230cf41d8478b8aee06823c4d25f00fd1e1e25e85d48efb119c3af477b83be1de608a81628edb011c04d476785ae0ee239ac2b10e691d861de83b08eaf497c03d474f838a010412a474b81fa122c057474987be10323a3d2170de51d0e04d92c904fd1cfe098854f02a90f8e1f283e30d091cf60e886bc8e771da43af473985620a3c0fe8735a49209fa393c6250bcd1c66074804905321c621b2c0e906c9091e07482b3048d0d968f6809a86bb0d7433c83648e4b08f438fd21908411c760e8916e849f019c1274719811247c2059c089016502c604480b08e2b01ac6cb4713858249ea388c1c723911c2e04692e08e1303c49d84707893a4b4a382c2b526511c0e0479352833b0afc0ce41a3838e068a37cc1c726bd1bbe0e392748dbf02249d146dd857248aa36dc01921c501fe033807e80f7019c03d408180ce020203ec06700f9067e045819e847301ac11c409f8112027a13fc08d04fd068604581a0884301b4210409b8112026a22cc08f08b1107e036841e884b01b4212442380da108a11ec06b04790556034815482af01a40ab415380d2054a22bc08f08ad0276044809c814302240504281811a0a0236bc8090f411b56404876c88cb200423246d390021f3a368c8010e751b3e40087128d7b204499f445d90221172358c8110fe519a640887a68c771e243c346298f121d9a312c7e70fc9171e3f387ca8b871f9c3e245bb8fce1e922c9c7fb0fe116463fd87a28b1f1fec3f544679032119a2c6c8190fd9148e3be87d28a431df43dd451f8efa1e4228ec7df0ff1146e3ef873c89831fdc3ee44738fee1f42236c7f70e69118e409846288d7204c3c5446990261ce2233c7fd0cd1006e36e801a88cb1b5c00d44638da6006a22ec6cf00350956076806704a90eae03583aa834b07140d244558eae49da229c0952229113e03a90d8885f025c23240af812202ba19bc689066d0ce63448338885b025c233428b812a0a2a142c09505090a1e04a828685130254144442b8d0e1472214c6ab0b1d109e355859087a71aac2c943cb8d5616320b1c07102c505a6038816882d701c40b5416780e2059a0b2c07102c90eb6343852287531a1c28f439d8d0e146a1bfc6870a410cd6344833486771a2419d43338d120cca1b0c07508550d6603a842c8187112c061434f830a4be21a6c3e721ed0c1e03990c085e3006469b42e3803234ca16cc0191a5d0b5600c8d2a859b006469342c78032348a14ec0191a2d0a0e00c8d1084fb006468442738032340a133c01919fd098600c8d0484bb0b5c949420981e6080404582b302f608249204255a5d201ea0d2c08b0349093e2f28443238906e60779240836f06e435e81b6847f0ad4079823e848f01ac0fd8299220a08e211fc3bf05cd082637588110e9249320e1c2b505cd06ae03a842e83330f4c35b83ca818700f433e86730186471c21440c3807a030c18183b2820b1df43d740c3807a0b24339867d01860d8c0ef85ba818700f4164808f07920d3c1db924f03c6030c0cc8267020a09cc061803d05920f241db81e305b60e5400c86ab1a12438c6898bd517020dfc1e08781102a1d8492c8369137e0bc45564105818600f416483c9076e078c1a7924f011e04140ccc29d16f2460414682670032341468490e31a1a33ec085804901ce026c0d086f7030f2044392410584ce006468986270ca634ea061c03d069e00641338d02807b041401e8e6281670acc074918d05224b9a01ec1051cb600f405981050172023c0cb867d0ce6471c1b082730d5a1ac41e6820908a6030c975824b1276061c49d8e3f1b9a074c03480f3077e473c8c34187811e471c6c28d8d047e0efc0c340c3807a041405980b904ca030a0acc08901d20a64024809a820b00f405981050032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642eb86a116a2165c6dc86be904b01941a082bf104a31da6dcc331071a04ec1bc4db781b2035403786ab0bae0bc242fc85f10ee087c4974db5a2aa0c9a453c8a70d511f9e04e87e7026136ce6d88f20829b05340a591a89b6310e421f90809b5f1bac8d8841e9b5b04ac28a4dab80ea01bc7a58439216136a603a807108723f9c6d3c1752029369603a807300de10dc2218f0e91c7238c2a6856111b5238e471854f1205368e03a806f1e9a185c7a04d9781b2035403a80710bb2365c2eb4d9f80e601c40378f131f9e05d47fd4d9d80ea01c427985469b3701d4038806f1e963bd42958f429b2f13ec2a34d8d9b1a01c40378d939e4e05dc7754d9182de3baa6c6c06f1df1362e6c5817502f63dea6c5cf8702e23f0a6c4c07100de3bd41a08f308e4f1c9c40f4d87873e44f41e08d858c7620825e9c39317a5360e2d384089b030e4486a4835908620d420e88389aff1bc43cc8439083e002403e4011856600426bdc2b30e29073e0e681cf226d086633f8683043135e61ec8433083d35de160823a8f13132c3c487b49ae3014407c82de9adb00940168033007243141d44d1b897a43fa326c0cd019619323d6c4870ea30f84217470b856e03a491343af8b1245aa0cfc4590c8e14743d6400786fa0a44003819f000a005468d40078e5a1cac3a886fd0e16001c04d41d783ae0b0c1d74d1b8562346a6b5c06903aa21721f7c4fd07de1a126b4c58b0a9117362cc845f0b991e860e6810b02de1e826b3c1ed1ac728f43544afd95fa1a126b0c393037a24ec08b916a95fb12e41f7842c927f065c1c1493d805a007436485fd09b2102a499c07100de0632494c4f312371a84342491789ee102a440c6a10a89197e32f8661110124362d085f886d70dac19a48ff8076431409a842a91e316bc2be48d1872602b415448c5873e0f0a460d0871e5210d484648bfa05e40f43139044917722ec48685b3123522ee2d585b91251222e2cf888a916f169c24848a7900a455416e48a38ad604ac450c3290c5318a440786a6913b0e3443e489b894a4c2a44ac3a3219d223640291551285222e04b809109b21242067c0d1019e025c1dd803c910b139c2874869812e024c2cb88688d3f1a7c893488389ce159409588818a1e0ca43e3c6290f8d00be048802f003e024c45081b690f7024404a82a890d313d41e948678122025415547658d261d92424d11f10391b9637283468ecb0d1c35386e58dce203a35ac68915f9009e372802f019e058c0b581490122024c4338765004e212435a86b70379009e3b2802f019e058c372814901a60344013809101260e541d8893d036e049409c8869110618c4446486990c621a4316887490c71a4c18983290e760d1a424c849071a0f3a424c0910126212409c81b69093025c01e913301220254431884907260aa4155887d05b6086c43d88811ede41e472c86bf0782169c3c0915508f2250c43448819182158c462487d8122024c2d081bc9093218c899887d109223042b388be90931a4c1898091012a024c1cb905b1ede0d1c3b586d5036e45543c1812507820ca4148884890fb44cc4428567110121ee43d856311820e5c442487b918a0e5c4454863812a024c7f8905f06fa41f23b2c02f019e058c43386e501a21d941c9838d0762218a433c091012606140db4863812a22544688863072e416c13b893e8ecb1b9401780cf02c605ac8998091012606dc0de81250272169c2cd88f1122e23fc43d84e705ba1d942e1851307f624ca372c8b7005e033c0b18d5f024a05ac899889d10fa0244049869310ce06f42cd85a11146229c27385630dc9219e01780cf02c6357c09c886710fa1a4c185812502920e34194889b0ebe1da41a3839f1175357e0488093036d2e261c58b889abb253c0a94d5780ba02ba331c65d0cc614ba10ac215042e1a126aac39316d9117603581fb08b9354e25283dd0c2e10926a7c0e901e63b2a6a6c5e10bca3d226a4c1fb0441351e07d829f015d3506842843f212134fe25e8358902f205c4014d2f80e234ba69ec5a1128313cc4a04d3b947a431a69bc6010c0a2c8248ac915083d34ce8e1857e9a5f01d42a14d2b8c4e1ce2693c03f08ea0272691c57b08ad346e1488d1a9a3f017c0a34d1b81364b2496d4d178c4e1162689c1cd0216067a688c7570df53436673809c9a1340d482c80ef094a33323d3c04f0f4d341604a82cf01c1340e077807a99ff116c0984cfb8882142c03e9297026133360348eb8998b018c01d4cc187b60f648354ca3856207f4147827e993f076408e816a993312ec1ac4b6f896a2dba63bc1c723d2055a19ac31907220cd2629c1db059e0ec2622d11d0f052f5e1d1916097a7169c05681c0979f0b241dd4b9ba1961b0a5cbc4e50a9a143a3e0c4e50a9a0dec28787c110392e2617b83d4970704e419a4b7f8b3a1afa5bdc59d07392de627d842896df0f9c87f4411815a0ab2203c407004a10425b6c0fd015d2d9602e848707c210225b0c5af0bd12d462cb84f508552d0e331850c967b13d41bf4b3987360e1259bc6a10a952cce27983a8962f0c2c1cf8346961b1674581c4f308552bf61c486be95f71ddc88e82dc95c313642fe4adb8b5210a249bc6c90d7d24ae49b892a95ab1a840ae854495a316941ce45818b5e1602566c97b0fc5278e36589e287ff0ffc23587b29593) (q (ReplayFast.packedGroup 6 0x249c35083b51112224e4029155225521de49280d701aa01d40398071211241347f290ad0ae6159c2ad883d11ee240c6ce86a106ee22241dc8341213520d603a8073209e36948264267a052110c8134205840a01d40378edf04ce1c9e7d984431f691c2e402866d0a29099e0378075040a3b7c6ba8fb700e23df4133801d0e1617bc7da818d02f211047d587271072153c41b8b511b7e06dc2458d550f891c9e016801d161a1724393470b80220814261806f00ea3b7c06c80c7124a138448e89210e1611042b3855b1f5623dc481848916051c2e492868f0d46202c40185910f9211141f883f911ee168c1bf84e309e6453c4814205840a10d441a885f0e1601bc133848090bf10ec21c8fba906b081421a843b0872217c038806f1f023e340c681751069217e7de8b0d0b923eec016801d1f5e1c9e204848b1b7e06da102c011040a24cc393482f8c2e2482393c06f0e4e10cc76e882f107a15cc492482f961a36f2393c06f1dc50816499806f00e23b5c76c86131dc5080e102820308cd19d623388028c2705dc2958838829b3b8c21b8ee0802301bc2ee80110c260534771400f8f32487c87e9227001e05520a6c6130bba004403a806f029a3d02309c56d0ac215bc2aa88fd108a44cc485414d925e184c0a6801100de098c784461380de004479345bb8cfe19d42a3414d81b2031c008814d0cae13840ce8db70e4e20bc34385a30f8a184c1f88143072616ec42f482f805200740a3877d8d123602393c011029a19440ce813b0e4e15b42b088fc8e4f01cc0378f4d1e26185c48745bb8ada1aa422485bb1019184e06c80d500de0e7427984f50ba63d2c2198f38829b0674037892f1e8d0436159806525e621746bd8463233e1864309810d021e08e4233814d10061a8c4224011833a224c21d8dcb00211b5e0398071206a41a483b8fd5204611fc25482c120e2023c388461184d241ca008c893087610d436b8011033a00b400e8939083a18444858615081a36744a2868b0e4e1b0a30ad0a70ca242aa308c4a90c6e20bc21d84351b6e03640638073083a185c30886151c3e415482484e10cae1964244847f0d7e40d48298331056e21dc3be8d9f10891df6039903501de01c47e7806502da3fec0e38c771a120c2c087877d0651224e36b8dc30ada15842b7855511fa2114485813d1b3a21dc4a286a1112644ac3af90cb227a0e8c4594dc38022067403a90ad0ca21964859906f1b96405403a8073209e03bc16080711fce035c06a8175038e1bbc4229373067a370a497c56d0ac215bc47e813b1089243e6e5893890b3455419646d78022067406c80c700ea21647d984e10dae15b42b0855511fa242c3f1c5a316051b5e4878dcb125e179c3f186d70c1a1112487c0751b8921660ce8db7086a10ec38584811f751c2e016801d0d0e10346b9448181b2031c27086510e1601cc7cc8fb10c2e0b04254846f01ae00ac2408fad07ba067c313828b1f4112060398f990cb23e8c0778fb1058211bc06b802b0902120c3e28f5507260a147d0829118c64b1c36f470b88de196423f848b09121f1442c83930e1521660398f951ea20e4c0398f9d1f36035c01582851f260a4431388588e1701c4032870b1f063e9c7c78fb91eb203bc1598175038e023c250803f23811c2e038806f00ca12a46e6890f1f163dfc7d28f5702ea071c044803f0e15373630b82c10952035c03880650056023c1ee819f0c4e0a147bc8f531f3e3e1401f80e502ea071c385c07b24be1c2a008c071002215bc44dcfdb02ea4022008c19d01b2031c03a807300e201bc0328193108a208c2b6908b1fb641048489009086a071c27080ed210a1aa4328865908fe200c84a9065211e432c25482c10c2e0f7444d937300220dec2124dcba2221aa2262c4352105067603a806f033a13147908443211537161318f909b73174c5a8840c9b5700b400e840a898b13146dc844301b203542ec8daa898b36e42218da90989209603a80711f8a05c47c444c59b72209449984c4908316646df44c5887e110c0ce84c5099221143548805101620343f485930c4a17a44208dc51085372634686c29b8b208c03a807100ca1a3c300861d0c36183c1d082c10c661bac379871110621af43ae82f903ce0b9c7e948259b7210fc221819d098a13246e288450d522014401880d0cda432c31285e9024a145441288369b8f0d0415f8c76904b149403a807300e23f9c8278d9d108e1a2c35088250d8d371603a802d003a428c80a840d00ea01cc82780711fce149406b80d51b3a1a844128dc386ee0ee484e4db9833a01d40378db90bca3bf26dcc19d00de01d47a04d898d96445a6a9c0ad0929223e27a85d2833b10e421b80d901aa01bc0ce85d91e95067626384c5086e10e46dc86cb0c9e370c0ce888f00e601bc789488f89f614942bb806f111e162c7a68d531e89223e06b80d500ea01c40378f4f0a96185c35083b91b12223a6a9c3dd1aa6489422b4d978736456a0cec4c9098a10dc21c8db90d9601bc7a580d501b2176429280d700e601c40378ef31e26365c77b86a1033a0ee47974dc381b2035403785d71e9536e62188439086e01bc6dc8f369b830f7422b4dbf81aa00a48b5439987320e026dec02d003a10326dcc02d003a103421c843700de36ac6dc8f269b7709a432d4db98d0e36dc06c80d51b2e) (ReplayFast.packedGroup 6 0x35c06a807500e601c4487800720de3a8c7f3904f01de0acc3e281d5202a05d43779373067a1c5484e40078ca216a4697890f01b2031c270801901ae01c4015843508d21f1424086d701de25140588079072606cc142884d000e3f1a426c5a91a5e14b40ba884d1ec60a447fe4945894e16a4697807300e23f3c82c8ffb0a5a098c15b882b0e224072058c0ef086a11bc2d48d2f00e2019449e8fc71fc6072c131848b1f963d7402180b0927b129c03281d50a5a20ac49346d7886a400c13186d6924f03bc15986bd199a1bac002807a921f1c9c483c5550ab6249243bc82f00ea003c48388772115241e03a800f0b5234bc038806f08763f5c0bc8529032620e2417c00f0b5234bc4178907121e149c393490f80ea01c4037890e920f16a4697807500e201bc7a08ef30a5a01bc0398f130ca2368c483482f801e16a44174923a5060a7242fc6b70bed1c9e481856d1215053603a814d10be1c9a0a6c07500de053476f49138bc23c02487ceef1dfa14a42f0890291a709a444dc6590bdd21de2d48d2f00e201bc21d8fdb0a5a064c44d88388bdf01d443b85ef08761e7e21c90908bdf422c222c44321110cc675184411d0908162d48d2f00e201bc7818f471de6178c2968902802316a4697807500e201bc77e8f411a9a3bbc2948902801f0814198800f002210e421a843b0bde111432c826921211d9e13490848bdf248c85485ef214d111619886c90bfa0cc40078011088a10ec21a80d701aa01cc0388767201e42147f19049122203b40ba81c70dde0acc9b9833d21321c561e383b08167080438a400780e206cc7ae80731f9e0acc06b80d500ca00ac0d782851f823f440e280b3000e0cf47ef838d07611d9e4878daa888b10d421d84690d921112234c8891d21111600c86be80230814198800f0d9201d400884450882110c49390a0888b01d4856843f124e428a110c2b918c50046007807100ea1d9c7f3901502ea03b400882212146011403d807100ea3f9c80a81c702ea03b43dd422180e201d43b38fe7001e40540ba80ed00e6413c84584c307e2098c22290290f3e010c0fd83a122aa1bb4234826920de1bbc895829b04411d9e198800f00ea11043b3908109b236aa3b3c00f08820cc410287670bde234c489893d01ae035403a807300e2402c7f090470dde0d0419e83b1212d244e00c807500e601c449e900b1fc2411c74286ef06821f141e3909691a7196403a893d1225233e077807500e6406c7b380430532344436f47678d9201d485884410886429485787670bed17c621c843b106617c430890909067424c1349074904f1b3406b80d500e217c480b8feb0dde0cf41a083b9213d003e198820500ea01bc00788271e823cfc21e88331e65209e03788271e8e10c479b883392461b242fe482790ee01bc06b80d500e601c421b84331e223bc479a852b124e1b341348f011e3205dc41988d3104e251446748d381ae035403788d3128b0efc1b883b91e59209e07980650d1a0ed440190cb0d861b1c25483bf104e371a419c833108e21141df8939902e0ed2493c5fd124700b400e85191243167c204487780ea01bc7908f27086e3c92007c07500e601c4037800f1e423c2c0c98d8d108e211434683b51006432c36186171085003e198820510ee004448789270be217bc122807500de003c6d5892112463b442198ece801f249c03a807300de00b400e800f1e1e10cc2058f0c801f249c016801d0816003a497c2990175003e03a806f0cb21944007892f1e66185c79d492f80ea01bc219892f1e2d003e03a806f0cb219440078f1508663c5a007c099011201d4038806f00ca0acc6a7892f1e663bb477d8f3b0a5605dc0e384a9199a003c00b8424925f01bc04c8d4f00ea01c4219804b1dde3bf40bb81c70fe20a641318f04924f03642f885ef048a035403a807300e201bc032802d1e8234c47798f131e06071c4918ed50112039c6d58f3707b219643288f1b1b463d3415984a9244e4bcc90f9215084a14942ed842d0aee3d1423b8456924700746aa86be81630acc0fd82990162027c20d86fb24d208ea490c07500de34c469284331a41091606c80d500ea01c412240c380de030c14e490f89b20cc2459c693111f49548954889805a0074343840c90ef01d40378f4b1e8610dc2198f491e721d9c417c6c90bed1d9e016801d09121464204470b805200743448687028d030e06c807300de00b49a880c305a918a631482dc8c33402c21c900c86630cc4008870b087210ec49080730c324154328892720b218e4491470b8e160cc4008807300de222478989210c33249430c86170d46200c5cd89268e170044492806f11ee159c3858dbd0ece3cda385c011124a23dc2b38331086a23dc38586a88cc310d421c8073209220bc30a43318022249403a83310cc223dc2b390a30ecf0fe448e466180ea01bc33088891e81198619880d901aa031c03a88892162428c21f90ad09c2168c1ce84f3111d0cc6008882d01aa01d4038806f0662130c6de883511123d048458fe704c603c4133826920de0acc80a8da9038e1bbc388883d26e60cf424f8377213a1d9c8594331805a00742068011040a24946d5887709120fc46db80750d0e222484584450f3e16443e2915510160cc4351886d0cc20ca2444c011124a08142b9855b107a240c09e8d9d10da))) (q (ReplayFast.packedGroup 6 0xc8c0b881731e4d0c8e0ce807100de3bac21d8fda801f17bc0378323033a12340078f26891b001c037807106463bac0398f0b1a3202e40ce8065078e3b34246846f08fe3c8c25083dd1df208d60238089020e071c3f380e70df61bdc8f384650d7a08d40a9448d800e049406c80c7005a00742708409161a01bc03883231dd60674003812503163be43098f26878f0364063801d091613846aa86c90bf21afa191c32301da03bc44d8ffe8447146c1114323800e010403d83230dd6473437680070082067421d812500e601c403780650316208c24690091fb6410415281a3038e041c84784a107ba0f1a246c06f000e0494038818b10461bac8e686ed033a10e4020807300ca401c7ec903f0346071c0838155082a10641e3c3c708c512060ea852d02a90f1e11a86bc8647067421a8073207210e484186f30eba1bac8df80d700ea01bc01586510cb223048318617056e0b94631828d050a4172152c02d003a099e23f90db040b2d4420441b1853207ec159871903620ef437d86d124d2352411c8323067a0de20d8c2990135067603a819d200a06c413490008363001c03a819d200a120403a80711f8a041c092882500e63fdc0dc86eb0dda1eac67380ef008204c428281b12026081480583f507e602747af82631fe61174047882909064042102c075005a0074204846f091602747af41b180ea00b400e84c3087e103430c419d890201d403881b1054a06740e38fe508863f9a0cec481000e05ec076804100ea01cc038819d209a3f94836810703721bac13391cd0bba1be448390ac833b1204003817b01da01040ce8204854b12040768007008201d403883c7033a09a41528fd6833b17740ce4255838e09521e3c1b100ea09a4844433183720acc8c242a5838e099a104c1c701da099a0d8c0d701aa01d403881b1038e07247eb8fdd04120f1c1db42098362071c038807503963fa40e28fbf1b3201bc16690e500e201d46cc806f059a036406384e110821f120d8c481000e036406385f509c206c415283310b4e0822198c1250d720702152c0d9018e138403a848b091a0cc4104c07500de0b343e241b181b2031c2fa84e108de1204003817b00ea01cc0d88659041240ec8198263119d082632c817b01da010406b80d500ea01c4032807b0dd61bb437991cd19ce1d743f38f5b1ed6068c38282b305d20cf43b08f728363036406385f509c21204003817b01da010400e802b0916120c03d86eb0de21bcc236875d03e206c41528391046106c632c818701da010403a807300ca19443ab81b12096414415b8946836303b406b802b05660b9414681b1050a08223abc07520d6023c3ab4209877a05ec076807500e20efc15982e50f223fb47e4901f0412344a3c8c2b301ae035403a828f10ca1e44830420984ee08223abc07500e601c48198fd320ce40840838cc108b917d6240800702f603b402085f50eae1cca2fac5dd0902001c0bd80ed03e5120603a806f000e3c8424085f51e8106762f1819c8fcf039c04e45f58fce1414016801d00ea01bc2858f33081215840388eef02e6041c2d3882b00de01d476881251dfa070407385f4905700b400e840900e601d40378f0f00e23bbc5b2848b1e7a3cfc047849904d23c5c15980f7199a071c77e47e780de01d40388eef02e604940c6883710721eee2d28b028e2b23dc2b688fc8daf1b3c3944611831a21122fcc02d003a167449045f580de01d40388eef038e041c0398f0f01ae035403281f30e66479c0d188d5067a1c54795454b808e039c3f34481800e01bc03a80711dde3bf40b7812500de01d40388f41031a156c42244178b52036406a807500e201bc01680290cf619cc355827326a245b42a5852d0db624021a1c3410ddd099e0ba82058f7601ea0a6c299013d043636485f8816307ec11c407984ee430a007c43b08663c7a003c0070b42003a008c6910d4d003e007800701b2031c2d384e0801f001c00785a91a5e01d4016801d0bde05342d08079002202c4856843f214614646c140b180ea01c44718441088642847f285190a5223ca03cc5a90b4234bc037807911c610ec21b8527086623cc28c8f3480f316a4697807300e2081421c90551fd6405c0ba893d0c21001e00785a91a5e01cc038806f11a6001c2f78079021a129c1338f1b1e8e3bcc78980f7056614b441582631ad63c248cf81fb04720cf41a08f2f040a02c42f94267821a16a4697806f086e149c2fa89131205043603a806f0b5234bc0388f3f1e823bbc2ef85290bea240a03cc5ef0b5234bc03a807100f204342218fe50a52242c2fd856d1205043603a88350b5201c4856906f1fce1274159826304ce17d480a85e3105a1c4203cc5ef0b5234bc0398071094e10ec21c90551fd641cc13181d50a5a03bc49e902b105605b403c81fb1af6105c0864007801e0d0c469882f003221dc0038435087611a42d484808687003c469882f10ee001c00c85a900ea01cc1a18e1709010d0e00788d3105e21dc00380190b5201d403883431b3212021a1c00f11a620bc43b8007003216a403a83431c8a120642f87c4868720bc03a834302f2369a1a1c2b3105e03bc00781d511a621dc00385a91a5e25649b9833d06860cfc240852910720dd4485915910d5120600c80751d46427442f86bf0163035c06a86cd0771001e00c85a91a5e) (q (ReplayFast.packedGroup 6 0x233e4678c230ae6270a467c56d0ae226522f4cacd0bd123262d98c9a9183168c2028ac88eef1ddc346897a914b15b42ad8ca891370e5c69d4893873e34ea444c00711d121de0ed83b690db065c4ed486b806e00940a3486589ce217e0568393108d0cae185832a90a704ac958484d8c5633a2423c563107a1aa2422c2f90559210e34c839f0d8921060928197037d197632e86a2907b169c402866d14810076302868f003920ee89787dc9073167c3648a3a906f0e6c1da91230fb9207616e915707691e4e3c9881c906b0e7c52f47438d4e20148aa866d0e8520ce94f86a8906316bc2d98c688e9f15943a7482f8aae15b45fe482d90b22012415c50d0a5e10c42f3482991e2449428648278b72329a412cce30b5e3342411cd411e4d20663158bbe902f18ac5ec48078cd61afa3fac5630a291fc602f82ac8fdb276c89789428fcf205c35347e38b6617a23eac39b171d1f4e1fc910a8f7b0bdc15647979126431a3c9c80707691e4617e83c68f130e6c92847678ac2158c6174761977e18ac5e147578ac2158c2a68c148e9f15842a6898e8e87451c28747278ac2158c543402980523622391c0f10f11067e252819e8e2b16846b047078ae2359a382c69917ad1c0e07387f08dbf0784464424f81e2093a234c0f108d11b460788d7e8d6303b448c467585621d0a2f7c6910bdd12060488480829b01240a646618d0e24a2325c0eb0fa5186607588188c2b05ec3a7461381ea1c1a2edc0f30e09105e25287028663077419841a387222e0a06cc0470fcd035e2d38d5281ab1b2c5c440c3873e44f2016c069034500ae07286de805300ac06b828b005203548b691d300e201bc1398261021601d4166802d0d5603648c582d50942030c03982830566105c17885db0a4a073401e92470f260eea091c1dd02450dae09c836a8c2322a4303c08b011a276a2fcc4bf05a20382173c1690fea065211fc28f047d079e3da82b7244e134426681e708de1e5c17345f5897e17c60f185d68bdf154427285328bd71674215451b8d361a4434b8cf4891b1a841b043af8d4214f41b1412382460eba240c06f01f21fb2234c4430bca134222eca2b02ad114e0fd82bf0471109627a842884071a34101441987be113a1e3c6cb0cb508461088452866312dc2c585d68647047493f42a58b420e4c49b42458082340a0d8c115069624120cec05705bd0196300801d8cea1a92007c6171aed001e0388073003a0674003800f048a10ec7e7806f04e610e47f584351fc609a47ea80651eba03940208125031a098c0d88fca848b01c40378273024a3bcc21b84331de23bb403282691d923ba412282a51a5e3bd4293890b00e201bc77985730a350a96038806f1de63404139812521ca0634772826302fa3b9c14c839310610916246890e847b169c0e042358b460dfa104c4e70a19080e8a986c283731d0411c415183e61cdc29084ce818f071c0798ccc80cb22241e3401d800e0494499801d033a091421c843b086a019485385f900e641540038171046a42e42fe819d087210ec41385f080cb0074003824502e2067421a80410876041c092807300e201bc032818d104608d4063815110722c342e48837108e20ec273850d0f7a1f542be857f09420f740e681550e361c8c8dd84630f3a109434a86070406119c7fd831503490546003824502e20674037812500e206344118435087601cc032841902a241243b3900f122203b40e3833082a3067420c841d003a001c122817100de0494038818d104610ec21a84690032003c0398065078e08247b18ffb01ca09a480181b905661bac8df86bd02a208f2104c5dd00820822063c19d087610d42348019000e049485482a5078e031a11ac5a90a5a34bc41c40c7833a001c020843b001e01cc82b8f77216a20cc04483dd03721bac22e82632059007600e8245000e05c4308401d833a091421d843508d2006406c80c7003a138411a86610912195c3e28d8107261aa44368853114a20141869155064e087c48e4235803a001c1228171033a10e421a843b020e01cc32c82351222412430a81b9056612a430b86eb239a1ac424088d51272192a11ac19d048a10ec354880d0c4a0364063801d09c211bc21a8469000e05c421c8019024a03540398065078e12246de8b511606174c19184150a5a106482b8f77046a17aa00ec007048a067421c843508760494853801d1b7a01c403a854301b20354309401d833a091421c843b086a429c003812501b20354016801d064614b46dc90b88647001c12281710bdd09160ce8007024a01bc1918437086614ac1228f350bea1c9c246c0d901aa01d4038802d003a150c24684090c272d442eb45f58646001c0b985f50c2301bc09280710c2117d60ce832300de001c0b9852b024a01c42b385ef161a063441b45ef824a01c4037851b831a20e2122c007064609140ce448d8fc61c542b08567124909160b9852b024a01d4038806f031a20e42a182450bde17242468889078e36fc28d45ef907a15b4422451b824a06da246c839024a2ccc41b856710890c8e003819d024a01c40378323031a123420d8842891b0c8c0378007024a01c40c688231e06003c0ce81c700e601bc789810701b2035403282691e360acc07982a3199a11b4292852d1b3617642ee81f2864701bc003816f1e05003e003806f001e) (ReplayFast.packedGroup 6 0x33326e1c6df031536fe6e18dbe9d0315b45a34e7f86c6048609086849cf7032c06483b69cf34194812828f20bd39de67b8277173939d65098563141939c618d831d007537d618f8df48e9701743a545619432291c2b08a289cdb13ec63c4df5864200ea6f2c4b109c137363b8803c9b97372c4c685711801372e2b585631325249e03589269b8b169427a83d3035a2d425a0c1ed19412b9e5a083a315cd328626385ec936716cc6504831906226ca64bc5ab18e531d66e68dc51bea3202492c92514ed2e565cc863917290cee0a1833a91ff169447f49378b4224da5eecc9718ea372a5e2c6a122bd22de05688b6963b04e419d4acf87360e7c5674b0b963a2c2a55acab517522f142b08bdc956b2ad42b385631749325e61d8c970ac2339263ac5670ac630aa4dec39b070126ce63585b918e926c64d889bd0b7226ca3a7c74f1bc927064e085ab13752b661cf839b15b1399e2cd81a707a52cde0b08b369cc7046408d86849c8f169c2494c798b360f2a628c88d0769307e2d78c79183e31442638e469cc314042144e498d1e32da723c3f50ac2429a3c9c7931b91154e7248e470ad2154c60a4a7b8ae629ea72bce570ace15ac4a44e57941a15cc4a54e559caa159c2b589989cab30142b989ac934b159c2b989a49c9b39342b3855118253936602855b18dd2eee5cf855b1775392663889af0aba301a723c99b0a9e26e2409c547102615024c4cae51312053c5e643b9819603241dc472388e21c8a720c3df06c114c62dc853086e70dcc4f14e3f829e3f6a199c227066538ee1cf83c08a6313b42984bf987f62fe271cc3030cb52fe61fc8bf897e30fec1fc8bf089ab136c26a80e09c6f16942154e358aae31b2546c631151938ce36582f507a938c629087369c5f258c716d133152d044e07a81128fcf1a343f34e238d964aba116c5b31271089e113822d0075295652a8e229c4f0ddc4f14e258c5e2f82711ca4d0c5e33b2710c6690ded2956319862b14a924d607b8934905718cc4154d338962174a260c2a30982170211ec69709da16e469986c6815702ac11e4e1d861604ac1944e1b93be18bc55d4c6398c633ba70cc1970375385e01a8df89c2b0fe462148998b4a2262708c0c3226228824d8c5af0b6626c2704d13b188b31141944e07896e174a281c0390a0538163b483469c0707b44a94dfd87d606aa6fcc1bb037a37de02c81469bcb37945fe85591319379e6f38c0d0aa6264a6fac56f180d37c606e84e083470dd40d14deb8f561e526f3c54f0ad226ca6f2c5550ade26926f1c05d037d304634a8c109bc312dc2164ddf87ea442a6edc56b193537660f683c49baf04ac4cd4dcd9b9a37126eac5630ace15ac4c94dd1a21215026e6c5650ad230a26e5cc830ada302258ecb1d0ac22bda6e3c30b0d260d1255acdc717791c9e3938a87156a158454c47279b961c9c2b68a7a9b972a042b38a929b8f15b45cf4b05960a159c5784dc5938e2ca64cd8561135d20be25b85d88eaf37143ab882f165137166e58dc71b89372e6358c810ab630026e3c5510ace30326e2cc290a9e32aa594cc710aaa301a557c68d0d261a3c5944aa78ada256a54dca9b155e16ac5534a9b8b6616bc54d43cfa5560f3a51ac9570ab228d26e1c5710aae15b44c74dbf9b7e157c2b98c0c9b7f264c2ad89b29b7b03342e94db9812602440df4adf8d261a4456f4db7826221440f94dab87c210b26d4c4c70ada179a50fc5710ada3604899899892f7287c4bd4d898b4a36226d3c13b0381367e27186671b3d36962dc8dc89b4716cc2ab82029b3f45241bf4583832e160a414c4e71051367634686931659234e469832c9b372c846ccc6311601363665786331465362609d83ac9b0718c466c4d818aae15b46094d7f8c662822464c5af119135ee1cf837a9aef16e42d78caa892b168c05584050929359e26385e69ac344cc6074d538b7232926a7c55b194935362cb84f5073a2d441f080610815352627a8597073935063028c549a5f18ac5f14d138c5a2bfa688c06300be0dfa684cc3f0c62321a371c6e30d49340e31b82db0cb533d6888914499d318c45454cc18b4e4572627c631189d329e031840c989b18b46264c9b8256197a63bc631157531a62b18b1898c718bc5274c5d8c5618b46304c55883a156c62a86a68b1b16344014c559016164c30d4c3d86161a742334a25944a30f43198c86987b18bc512ca25105718ac51345c78c4a171c2e1869709ca16cc4154bd7843e23c647890c697370c0c1e34b8395922b364f08a798c662aea060c305018124964928a78959318ac31789de94831a3c3524a3b898618dc32d4a2b843e28861858326943f18b43178a20943b15442b18ca492b3256450e86330c62287a50eca4b0c6a31724bdca550c6a31924acc62d0c5618bc50e493d8c5a24f24a2c4ab017524f63158c3c92670be4153492985b60a9a3a1c5630cbf197c3a149258c7229d2490c62d0c563152481c90319d92476316862b18bd24663158a5c922718b4488c62b1765243e25684b90cb5241e547862d1575144e8a38512920b18c45db49038c6231922a6ccdb0a9a32c2480c62d176520d641a8ac491fb18c454848f787ce12d421648f38c56336a478c30b253d23a6862839c91c70e2c3de482d905a1a9a46ac097218a0e7421583e1026a00ea469d1570d51)))) (q (q (ReplayFast.packedGroup 6 0x2dbc2ea83cb154a18dc328876b17ba2c5c44a8e80962f1ae42478687104a307c62c8eab198611447444aa5883617545b780850d0e1d5c013815b00e20384179815d15ce052434487270d721acc32d84e117ba124c5528ab5123a0e7c70280ad046d2a9635d8e268ed71a1c3ab815d02921aec16b8f5501a71a1c0698ae688371a1c35d841b1c4e2ad2007ce29001e397220dc66f0d0e1d5c33585410b5205745738149077a034e3438ab50d121c9c1858aa517b9009e335866f0066034c87f854702ba009a042c0850d721acc89042378d121a1c3938561043e0646644876719b5021634486870e4e0494042875703222b9c18586bb1c4e2ad40ca818d02923e845ee83b90d320e7c58b8dcf10921dac12b85e10eea381466f8e0f19b618cc11b841a9f3b159c7ce4fa1810a04940c681490d0e1d5c0c886bb1c4e1a24343872715ce0c2c55a8bdd07720e7c6e788490bc23814614419186e206427cfcc230ece300a7cec56d18f93e6e8c781ba9f33015c3a44ac18d0e1d224b2c68912ca15a45434aa5873e212203ac125154901c6335866f00e201d42a34aa58d721aec6dc49d5954a04ac4dc49c993aa04ac56049c1880e34824d8c9b1138227227cac30d04ee0e1a494c39721860f0413889289f271a1c1c9912c9e0f3c1c21d90268f7f008c3df43a181de0e827c8c5e303e91c661df82b50e313b462798ed09de31a1c3558ef09b9316bc6e44ee18d2216ac8894635808e039c04d863501b136de08381c71b6d23a62d288e896db0144770405b80b62db274ece9d07c200f256ac4f315a93e3e030839c9f1b0e8c18983809f170a6407491048237045c08d8428912f0da444b48ab89b222aa7c4c6bb0d7206ea7c3c52b1cc11dbe072807e8e1b072407a870c8e6b0b4414546e7895e0d6234ec5a30759106e36a87830dce20843b785930d3a18041cf884301860f0c1e086390c8619140e580f30e6a0b943ee8755116a02ec20d806b0c393e163338532918b36144624f8383c2350c21685c9006e05aa007c43307b20804254800e8eb711b43ad4d939b2606040ba8fda883701b420d86bc9f0300cc2054f7f807e026a7bec10b02a93dee1c681bc9ef308541424751896e162c3a84f77896e1d42210c3dd094210827b9c03f00f936ae2568daa9edf0c4c1c14f6b8a3e1c027b3c1e121bd1f3e07a87ce9d73047475c4f6182d2059c064802105bd251615889448ff310dc3fc4de187c237827afc4ab093e179a7adc06900d60d227acc38b05ee0a9a7abcd7104dd3ab68f3846509de3ab27aac3771c453d4e08a81669ea305740c9474781de1d1c03f4f4f8b4a0eb27a6c38d1c4d3d2624c84cc9a7715c469d4f4582860cd2361c68f0c721b0a7a1c4b7085d3cf634186790a893cee0a18b509e7317040d091bb0fb53cc61c582fd0d960f426e8d0f51ba124765738bdd156a1c9c39dc6990e75212634c88492279240e48e89029e4703dc2664f198082042407681a11dba01f278bc4a71af13c5624d852b1af13c4e25083dd083d3c4608481c5034133ee2f081cb0d612e5e0208cfa884b165c21247c785ba1f1c5cb4f0f8d2e21241bd4f0da2620b7249fc313127d3bfe2618b9a9df70c341c141f181da07c4930807c9def168c1ce4ef5861a119a778c5970d7d3b0618983970689096e0fd825b08a539860b78ef09c8f166c7604b1d815a391a1c4c39116390dce1c483728903078c240414d81d205323b6c0e70ed9291e2ca8a468e7f166c73041e78eb2079a38fc1730e7d073e0e281ce8e3b022c38e400f8c2e1c7c0074ef1838e3ab248ac43f008a01f2368c1750da210e487e86f9002e001448a4eed80aa450a17dc2fb05da0382775c05305bd3ba620e908a9dcf0e3c35f440980c21022772c5a10bf928f651e86a4988b311474b419182ba0642771c5af22793b8607c80ae9dbf0e344f149fb8b4a27ea76ed1bb0dd93b6e2b38551182d3b661c6893a9daf16a42fb4ed38d9216842fe81930bee07844b94ed18d4205742a34b0b83c60eda573cae716153a6e27a84f922d539262d28db9027600ba6bbc1c1037a045c68f49b39aee26cc6614bed9d362fb228dc51b1c910bbe15582ad05de0a2a767c13b0bee06dc091842a9b2317242fb4bbb977615442b38ba0948f17245bc4a35946a291a6c5cd8b1df2364476d4ecd921e00f2765c28f07813b2614787dc9d7b3af484c4eb1812e3ac24f2c39f07362792763c39b07053b1625885d89d830e4409981a9037d3af685486c1215539860d48e60923713ec48d4df1819237c275dd0251ee20a648324eb983b20592325c04b0c953ad60ec811d02c53ace0ed916a9d630f8401d4e819d022d342b38b689d03158c7404ead820e0552755cc8118b20fd46144ea98d960bf415383d1059e0a2a702cbdd155e0ed4573880306163812752c62704fd3a8601c80350d5645ac8b180dd1d3b4d4401e43ed87da10ba582c36306be077c0b24ae7960a15b457347638ec60c9a2bcc775267615e41c1482f905e0f4a73bc4bb21fd296673b8a589d372e741cb8b2e9d2f0e6c1e14e8f8b3614040d48e8f1d2737841e94e8f8b3631e4214842d035243ea39dca210e762c5a745c1a70851243e4878d428ddf3f6c793906520821bbc8044ae795d62bc42b18af68dcb1a34372914495b32b645734e8787362b2a741c107038e) (q (ReplayFast.packedGroup 6 0x128c2f085c09e93110467d92611ba921460be87cf10a21e9a5cbc109172d348e2518d229b5f392c24d8dae866f019c15991c0827b0dd42ce813d08561a0c27b84f9066d3d1e318862d19dd3be61c58ef09dcf26cc672438986ea0e225bfc6c921a521163648b7e867308ac4224235880a08d209fc13f06713b6e1388380997f0e4c0dd4897871e08a444b4c9d993a16cc65f4e0783ba381a769c1dd22d5364e608843f1e8102ce15c80b297db364c5f64eab8d123b9a752d29d076d28de1c88a369d1b18c45c241318d9e04c2745c3a30626053c2af86e495b74a6c1d1819715b61f9a743c403075138e60798e389d0b0e341e8488781ea221a68bc3db1a2d39ce2438d568b8b178c2e24c75808a10fc63a4e4b887231d271cc2b7244d383e3cd8198929f253c0aa4e05868208e26fdc52118e537a62ef849d134536ae0e58daa9bab03b40c0807c9b9f0af475247f788621fda4a7c94f25e1372e10a828a83bf14b4211416b83be05aa6dac3db08b131661588c588243047c0904dab893a43a268ec1c9056a1af2687c3eb089d337e1f3844e998b0f8c6624cc383c2059263ac0f100fd31ce07b84d085a30b4425c842d00720a2a62cc28f05c902ce04680b2988b11fc6d54c1f95f63bea608cc111e6e10e48534c11886210d47a34bef98ea2cee6e58dd50ae615b44d34b178ad615c463e44dd85f213722c6ca410b1a2c5a505c7d517c527fe5df839b16d527c65928be5072e2e424f7c9ef15c60e8c59d49ef873e0e6c56949e793ca279c4f883a3141527964f289ef072e27fa5f6d0091df205e47e14ad995b22fb2594d0c716492c5e300861c8b9f173c576416182c22202576c59b1d152b3e2d3848e82af05d40ab4aa581e61ce254cc1c70a56055a53dc49b0bca10dc268441b88363ada506c471135e189c3d9921508b126be2388f489357236c15549a381e2110c268934700f9133696584cc933f0174560499787c210324b9c1011dd525ae1cf8e8692cb2a0416e8b4c92971a5c6084337844e0cda2c2c63313d1121624285851eed24760a183910b4a36e2425c01f006208c446d884a8a1f13942a8850e922b431c89190c29217024404985a51ef5236e00f803111b51ad636586b4918b231406148db85f208c244fc09701221242425c39310f51e761868c448ed71e74386464987160f3217dc22907110bb609d8bd283370e4c05681a9034e00ec0cd931d11a1066e17682fb08be0f2c0cd84908a0f1aac5c044dd871e08a41534453a5ca00aa20dc4391d450ec63f48db50cca183a192c0f101de392a0b9cdfb0cb237a2068c69324aa2882032d1b10f99003e068800f02e604ac19285670256141c28580650ace265a032c06513290c963438b2906490d663248f12864b271c4e786b90d6617f426c82d38c62268a0b9c9650d1205762b3856b12b5034600786870d1203444ae8a7b1531034634380d102ba03440078687135e15b44c6415d8ade15c460340d18d0e03440078c81134e15cc6e540d1801e1a1c06889ab001e04940b9817d02fe0c9435c86bb0d123b640df82d3067a0572068c00f01a204943438359135218cc4a5863117a6267a1acc33d024a05cc0be817f05a60c966b88d0685a71ae435d81bf05a609b46808cf904ae098c13483231a1e342c68a8d1d057e3e2c22942d39a32352c135826504b238f46f682471c15034600781250d721aec343868901a226bc0b9817d02fe341c6b88ed9037e05761bc8eb51b1d034600786bb0d0e1a3c068857315d6300c185863324ae283410d863105f210445f740d18d0e1a3c35d89a912d618cc185894b24ae0be410d8631055a02b44cf40658c021a3c3528065100a0c943f4860e810b11042218e8c80eb339c06c402781e22452007c6bb1c4e009c35c86b3001e17da038c6510bf9003e00780270b92049435c86bb0b963e6c069400f804e049435c86b3010a003c03a890b1f1217dc2fe81dd12e5003e0ae80710d0e2eec042800f004e19ac33880d106e213740138e590736096444f8ed281a31a1c5dd8acf219e396431b826905a5021600780270d0e0bcc04282d30c6e03440ae835917762b3c86743598c5632c2169c6b30d0e196c26c86e7080e0574169818d18290b4e169850b0ace39cc57683a316910b4e343818d17f905763438cbb1db631ca068c6871c9a32e2042c66b0ce2090c26e400f804e1acc343808506e203440ae80df05e60b3c16982d706b2196c7058e6f1cbe1364203800e82bb05741db40d182ba19ac338915f05a60eda042c02702ba0344038808481a303441d8415d8d721acc0f185f680e3001c03888da810b0494069815d004e1ae435985f7072a009c04285a912721dac3f5841a8ed71fec35984b710960bcc32d84d91f05106e013816d0d0e106c0c68c090a163a247428e5d1e2609b4134879d1a42390c37a824488371ae4359868715c2101a0c6c18d1d0a397421d826d1a41063621984411cbe09b4692415d804e1ae435985fd09b2240a013c125004e034a0adc6931479034e0c6826d031d009e34387570cd61acc344866f02920574013815b01a6150425784bd0cb60be418182371239034e35985a9097e12c471c80d282b71a1c3ab815d15ce1a2439381490d762f747028395073e3d5455a40278d0e1d5c0ae8ae702b6009c03880850d7219bc070841b0fd6) (ReplayFast.packedGroup 6 0x398c28b8834953b0e4c1534a9b95362a745544ef98d661aec1ea458787260ab21f6c587096e0fb23e0ccdb196232243e08cf0884712a421141e7893e079a566c6911599027e24c847509964b2c04f4ef1a18a0dfa76ec06d09524882280d2eb055113fe28084fe956f168465f44ff89fe00ea32ec3e10cb9137e24f84d08573137c32d420184020ae413f4aa39e223b74747494f82f2253a25cc21123020d7a22ec4b908590d060e9834108ba2a8a2fcc0950bf11cf6045873c953b2adc2dc8a9c9aa7354c66e4eed8b5e16ac60b47ff8d0e1ffa767d0c7219a210a2ddc5bb21e13af62b3856314253a3e02080ed02f601ea73fc08d0562489a2acc5251b7e30a42ac899a9c932a149128f12866b0da419a42278d0613dc27c8227146d38fe6df89b9182a15bc6554e2f83ba12dc8b6803726a11a5634a85af0d8d38b613883849c0f0e5c3b98c7695ab13cc1ce8ed11bce2b52702c14d23de48ca6f3c3df1ced371e4b58b569b8318b4547401f803e3e026d9c39b1b651c862d789ee8b971a4c1cb831310c60ca43af91550ed248743c08dc71ede0f0c1e082b3039e042c0bb80f30e4205520b0c5cb02c136ce1e192c50769364e5c7862b173116ee73b85ba9b2318ac0084cd58a920fb42a3475b80c61d22115c225045600ea170c0f305c21d6c0fb4b7b89e62dea2c6c68f0b190e1e3ba838698ef0e5c7b74c6b8c56319a3bbc77702d530866f39144902f205c5ed45f5872e0c4c2fa80c285770afc15d902e93e33c346cb478984361e224f7c39b0fcd22ee4f789f082d70e6c77d411f823e05aa434c869117514be27685b90a5d30461d1837a98170e8c89e4b138c562c3a566c6930d1a2c4a562cc23158718ac6134abb936633523fac1c50fe9171e2a785c6804707b40114ab3838a3c62556c0451e912a8e15f8e0483bf129c0ef4a9982ee2a620abc1c702ad29ee07a8a7a952f127c7914021806a0082548c91d1c91246e2d0891a950b12846e04a798d9a38fa53bc6cb1df11fde24d87f685f70dd417d4a6b81ca3dca3b7c03f0edd297e2938f16947f165c51f49e183b2463a0f3c0f303cd01be0378eec8e3f041c38f498d864239fa49ac49f1269258e3488c5480430084747492f8b423b3a48dc6b71b2114c634b853091ab169446a424f8302093a47ec6ab1235146e346851a8aa726342a94875981630842d98c1890e7162c703483580be450a3fac0e703e507360e68f7c8f870a447bf47bd80ba0f84243840a81d303a4497472583b6341232ec58b21e9170e16087248b1f163c608843b086e10cc79a458f8b1e170c220843d1e7d170e85084431e65163e63590a288c336cc844420387be102a0adc9cd0c662552011ce97258a1b62008cac318ee2acc0088aa30aae2b142d9846080232b140118a7714d6008c53b8ac302b600446b1415b9586080c008802314ee31dc55985630ae22a5c4b18ad514be20d40ad44619586004463b8ab3221e4512008ca8518ee2acc0088a97157611845618acd11fa0fe41c98bd3015a049417c87f5055a1f0c2e1821b0b1e203432e860e802331dc559802314ee07b44b1913315462a1463b8ab3158a16cc0118a7703da00444b14461804629dc63b8ab303da258c56185570ac638b455142cf89ca20f20cdc3971f35008e63b8ab31c5e008c55185b31589008e71785a9071a1b2c63b8ab310e621d46c98ac50b5e2ab427d8e6d0b3610a455d8a7913c20bf477c8a970c622a4405688d108c2066c3de802300c62a1439a828b07f20b3c75e4e2f9b262b345618e2f072a3cc2717c7e7158933d60a78cf4840716a41014d67871a1b2c7784cf587460c4c787401198ee2acc5618557002220343128ac51576171c54b813b18ee2acc6b38a910c6638ba101cac3150a31dc5598ac50ada080c3f3863719ea3bfc53b8a6b873629aa7cdc3130d3d361634b839b25b236143634f6b824a386271fc5a10bed38be5e989e09aff157c71f4c7798ee35fc41c48458d0e21126f3d2c51d2d35fe6bf84d918ef31dc5484d93950a2b0c2ad85730ace38bc5514d7f8d9235fc32d82f9159935fe31b8ac30b521e4c562461b8c02186a635cd9321590f361c586cb07991c9625486170e49269e3158d7e934b072c0e487e6931b26342ad89a4931b26342af856b17f926364c68551131d1d3e3a78de71802269c2ae8c6a9c67023493c4a178a8e045440949838d56260a0bacff51f9a05d4785437da05e0df481b43e58c56285a0d8c5a90849058e2798b03073a0184205803707ca0f841ef85410a8e07840c2927f02c606c401e8660911b0e5476d47a186264cea385c04b07fa3dac04e46d98ae245122fac849103620848aa87750c760b7474b87a11d8d0ede446914485eb0e6c1bd4073987630ac2ab8c1680e30bd43658e84805312fc16b85f503c60edc7cd838d0052024c36c8e3280530b5c0f185f51f360e340e084bf00e217641dd802900e619c4385836f178901c62fa8f9b0d9a01c27cdc2d716151b4624d86d09f17071c0f943b79ef60eda2fac59b0b4217d212ac17504a93e260be87ce9f0705f43d34f1982f63c6234dc68f24ad198e34d86630c39345e2528d168fdf0184435840c8da701743f740b78aea1f3436991b10e66107c05f80b703e5019625385e10a4e107c03285749eef2d340f68b309eab0e5c1d18baa8b83))) (q (ReplayFast.packedGroup 6 0xb0437281d50b523d6c86586cb077a1ad443186d911423b8c5ff899111be18cc78c81eb142229fc8c382fd1ca23aaa450cc01132630640b792b090c70e8c8b886370e0a16a48a2880d0c4a200c86586b50db21ba4424c3a31dc618cc2f68a110f3b130c3c846e9984e18e461246b58d261cec35586b50dd230444c78a7d1e322ff2374c9931d1630322e5c3a31846172c77186e918351d8e039821f021a1c743b383951e9a1d8a3b3c6cb06063a123b1cb4d228a200c86587e7045a3b8c2d48b4b0dd22d2238ec69316ae30241b98a891e323d344ce46e98b361b665bc8b451cd9087e0398579043e3d522e5c9951d16303a2bccfbd18610436039810d1595087e1ca83031f71043657c8f4d0d1a25a41b98a5a80b7168449d82a516fe016c5b68dc3021901ce4b58fb70af201cc2e5821f0dd22e941168ba1226625f42b886d90e0a200c2d78fbb17451ba6374871d027644cc5a889390e7721d42d785b918191c762d28559160604940a1871d1326256c4f885e10f391c760118a8110c605dc3ce46e9862616948638c210e3a1d94402816f004645543ba89651d8e0e440a18e18844f35844ca421f9f6e172c189896b0af201cc2d2869307661b24091821f12fa3a2c5d08d3d161a29b409286e90bed087e36483130b4a1d8c3b3822706f2396c7c9821f161a04942fb85a9109223144f8817712b5087e7d388a11292263c10f873b0a523842450c3131d16283c10f8b1c844f050c48e82270bd51d9e3648ed70e091d8e2d289951d16303c69e8b0d15d62a0a2e5c96b1f6e15e40398b4f1662172c5a6822d169244cc4b88f771a75172e2d286930d92048c4b885cb0abe2d2469e8b0d14c204942fb830b0dd30ca42d486e90ebd172e3f385a910723e02039cb5718622eac2e58c2b0ec615c4039913313391d8e2d290c7113620140f68775133a3dbc09d8197037632fc1c88a1b17ae2a222e5cb5706261b24091899d0ece157c60b8d3d161a2a2409288630b9605dc10f87628ecf0c4c34987651136053c0b78c17114234f454445799f6e1a4c4b58bfb13e62b843b38579156a2e9438286a7045a16a42d7880517422e8c3ba859b127e2de22bcc5791802008c116871d17fa24e42d485e10b5e381c5ff81971267166c5bc4579968e158c5f7857915022b748aa87751456250c7c68a13043609c41c989328af30c4c1c881390af221240a48375031d15e65a3856306261a4c56e8bf3184a166c300857918312fce3ba8ec7032e18c43198bf31ee6284a56ec80515b92d1e1898693218e1c147678c210eca1c7440284ab039605bc0118e8b02961dd49588f391d8d1d9e6018ba718461d9c011871c95c325ac7db8ae117f52c7639d81770ec52b862d086c91d1a17da38ec313218e1c147678c210eca201440784ab0eea18ec7c68ec725b20ac438e49f392d63edc5fd8b4f168e2b8458e8b4d0fce08b42d485af16922d2c2cd8b791cda2d144f982fb14c21d0c31881251f5d2d1675a8b6f0a852b8636485a10c622b845a24bfb96ae30c47df8bdd218e20143ba86330c623dbc50d8bfb032e3f0e1c98fc1815a169c0de4fbf8d9216843188ae117f53c662b58f189f7b18ac61c4fb79f7a2bca575c1250bee16a44f8496995d63edc78c89689f7b18ac57a4fbb8746432c90e913d0b523dbc0cb84248e3b03cc38e4fb3923a050c2d28fb29f5f2f4c5a24fad9f5a02b47d74fb98d9a3a12059c3a306261a3476790c711362014401880f0e0a072c3ba87690c7612ac7c6834525b203cc0594fb795d615ac4b44f559e2e24e22c1c5a70b05371e2d081bb13c2063a56ec6a5076a1a4c57c496b92d62b744b58f55166125ae6e3839712d62be27dac63312913ece113842a9f633e842154faf8b4a07027d6c5a508560eb427b840b00ba07027d5ceb31d093e9e543895b0abe29f27d2cc2f132a157c6074f7da25635360928bd2947f353451f488991122a1a554c3931ef9286675c81ba925f3ad40dd4889843e28620edc1db0375048e2d2892f13f604ec7a785fd0bee017424581231111001e0038aa89de3001c77845f9800e17e227fc00709fd20d60038834844f001c113422b800e08aa392c0070e49030600380c0827b001c09e4071800e01c27d1c00723d533160038cc491d3001c4744eb1800e3ac247fc00711fd39c60038e7089ab001c26a4df5800e37d246ac00711a935160038d449a0b001c68242ff800e0bfa3fdc0070ff51ff600387fc81c3001c070403b800e00ea7d0c007218930b612f865a97eb2fd45fbc63117ed2fd66168bf49f370f0413882db11a13e063188b4496a718ac5a94f7f9e9a2fba58ece8116a91d9e3b38c228b070e4c0568b1d037e112c2c14c1d8c563072731ce6307cb18cc1f24f7d815a0aaa7b9c0ad037d2fde3158bf69c7f18ac61b4c2d8c5a30b2281c0350a052fe66038bf9185d0cce00383328ab3156471f47858f0a17b27a4c4031ded3cfe08a8164824304840b242558086095279ac6cd07a93cce30b90949e471b341c683d49e3304ac3144f178b5229e2787c4e50f413b862ab8ee0967b165c59e4f0d8936107a765c3971d96430a472c2f9082122260dd8d55036d001e00388e50c562222208c39308213bfe0e581f29d1b16a449c4de380c2378a731cc2d0c5e28525adc63116b527ce31989f296bb3a345ae4aa98d0e) (q (ReplayFast.packedGroup 6 0xde431589a9061e31b22cfd0c7100a1dd403cc95300f225da299c0f506390c46188862b15c50c4653a812715be1a8c40187c91016164c1888981130e25f419fc4e5065b181400e841d0c3a0cfc2f74311824e2b7c0a786a310061f2418885ef15de10744974311977e2f045cf860318aa18e45e3430f861e3d846bf430f9afe3d4c4c641e98d12263a0ebca2f00f22dca0eaca091495054e1cb8706824f01cc0938fb30e3a0cb44f5860506f22b34351891903aa2c4c0a98c550c722ba20eace410c563ba45874153851a18142d288030f92202c2c9880522aa367c99d8ef506220c3c589841d12c6453c30e85330c7a075411c874524d243f4989875902a6075c3718d6303d20b92196c71d024e3ecc0088891159a1a8c40291550fd22a8c69b8b210c622c0419c82f90822086c112832d0c1e3e842cf471d824e2c7c3158b26824f049c7318127159a1a8c401895b0e3a3ecc4b389890e3a18145668c55124a181456686a3100630f427185a522821e5a4c4c62f1405256e7d9898912b6181409385a5159a1a8c4018769100a455457c862b14d225840cd8a6695f318ac4c5c62f145d256e4c481270c56256a4c4c127159a1a8c3a088030ed22734657819b171924be3158ba6824f01cc1c985a5159a049c38e8fb306f226243028a7518aa24bc31c898a94eb18ac5e44989959a1a8c4018967925629d44c38af917951c7656686a310061f244c48bcd17ce1074299853509c613b42d48bd518f22bb439f834d02ca3f9a093c3930b4a2b343518b311f660de40938605163a1c744b18639125e259a58ec80522aa200c534d12b187a0494271842a824f2c745668126925f24bc6bf412792561a8c4018769168a066c0938a68968b18ac6564127900a45544018a21024e44aa4e5c9cb195a066c5c54b3187262b34351880522aa0be47d983790022288410d8307854e0ab41838f5693a732d44e9819b17252c7631589ca95f323c4093879695e318ac4b64aef8c562f7a09bc683026d016e1b5805a95d71aac89442b98d920ae226fc0f709bd14be34b852e8f8703943e145c5893a17123fcc0f50ff11a7e07a869e8da303b43684ae189b243b2010c0370041047e1ab811e95bb13dc7434adb821e3ab2506c4991419096e035825a866f03bc19b4acb83a23ce2562c38b1d511c7e020871e958710e46d745c1839617020bfc17f172d2ae60798d1c910f072c44345c5839617123fcc49b0ff11a7e0e58f908ac31a7c2b04a099d962e323a0c6a910061da43198741141124be7a9892e95472c844a0c63313d9049e026876906163d6c093474192aa27b4519819b13f91a7e73a8ebd0ada288a197c5730ab626da11ac683065e08d22c1c22911c90cee1fc83f716b103a604480e886370e4419d42359d0e04de18d8137046a39c2233c14f1f0a1a7a1a4cc6f029e26b211dc3f10b05049e093823a857f16944a0423b8ed2053c34f834903f60afc11d874108c618242778466951318e47674a8182ce3d4c27c85ea94ff290c2ab8a2e923b0acc1b248c991922472536cab914ba2a7c5338a950c0a3c3a50dc62b143528762bd8aa286730e4c0548338828b28740a24827993a16bc4134a61939a18bc4a94a1194222c92038c0cb019203341dd807093cf431c407863b1c760f04508863313cd27ae53089eb0c5627b2530c62f0c662c8252dc05f0075226e863880f0c76200c3b48693072e245444d8ec1078209e411081ef2209287e1c9892894372b8c58c8b2512da008c56940b397b202cc5c24a138ebe1da48864641873e3b3c32087e68713156c2b38c6c80b70dd434481a3072204e41c4867d00b528465f28cef149e2e44449c2771229190632086e1a18e203c31d8ecf0956224c71d81cb0dc1228e349830b114527ce208890093e315cc2b389a8905b04ac2b5882c93d316843669116932b13fc1e5499186da0bdc791498f872224da4c6cf271f5205ec804496ba28a203c31d88050eea0e6c1db8ec925b125a6364812292cb376c547495b8c5e29224a4c62d13411ce68a2880f0c7620143ba839b076e308496c87dd22e207bc31087388b2b165435f493f871a369a48ecd531979237e6578a2f16e63e5454f45cf89f6173a450cd81184d1a1634386ab09ea1a12431c79d00752126029837e8da73d1c63041459c6a31f209bc145026d12462ec81dd07a5123e24786d309211546607855118051e767c7842a8ec71a342d791128e3b18ac54f46e5934e1b92374c1e301c104de09b803a8dcb389450346d997ca08b45e446b5931a2c122e5c4d9082222dc06b8063132d167e1f88125075116161bb8f348af30adc3704345a256004218ec16f1b6d089e039821f9c7e30ba02dc31d00b50436364810c83d744e40e6410d89b2167c2fe407380e6087c08681eb158a155c2b882270c56287a0f5c57903d616141a28ac30746451440190cb1dc63eec60e458596a62d3a0f5caf303d629dc2c241eb95e2451440190cb0d1a2bbc2d78dc90c66444c31b879d13d1043610f80731efe01cc10f810d0e3a1d8c7a681ea868b0e8c8a28803219620143ba8c2318223b8c6078c1b0b3613ec56d41eb874645c431b83130dca1c142d49145101a189440190cb100a19b42e581eb0b36169c3748ee310922ffc4c88bf102de14520f5c705074645c4255914510061da43498313068a) (ReplayFast.packedGroup 6 0x18b4564885f151d007631581670d26054c352880f0c7620143ba91550616034410d862f060e28945218a2f09ca27e400e889a860f18b41c98f7d12522d7a11ac13b062108963158225194a15b460742258ab6308c6bd8c3082cf054c03c89690d26059c35288050eea089403940b39af602ca112c62b0c5e075c53f8a4313f2245444d86210c46258a0b3c39302763eb2091c6b70245056e1c88689107224dc1d98e2f0079054e03c815302b61a4c2828bbb0d462014336816717a6262434986a310061f244058593125e18ac1878bde82cf1414315830682b7049409c86930d4a20148aa815a82a7054c2d080790d260c2411283910376065c11a813d17761a8c59a8167100a0c4c1c3413d872221f409e422580f2054c1128969177508963498309046a1a8c402915512d2089211acbd3046a0c462d08393038202a45e989fb122e3d3a11ac235177d0c263498125027604e44478a6e860f2efc5e48ba71bbe2eca11ac631175905a627a8e930849054e40b862b11761b6203cc07902a605a4956896e82d3054c03c8e55046a054c0b48079065e26620b4c0790ad615cc0a98c0502d208d60a9869309e616947d9842b00220494447416980f215cc2af8c1302a7054c57880790ae6054c302415d8c56344a0a9c15302ba18bc315895282bb01e42b981531cc5056e315912b14e5054e0ad823502a5056e03c81531f662cea0a9c07902a6056c0b4815d12b905a60a986930d4a20148aa8f7d0c5625220adc6930d4a20148aa85a502b605a4315896082d31a1c89581250bd619ec152415b82b62a9c4af415b8d261a944029155225604945818dbe82a701e42b98226824f035c75888b680f301e40a98b2113d60be403c8153024e08a42088d98824f0e4c03c815315ca25bc1bc801102d22c6c0ad81271b3a086c4168b0882d32cb439c8ad682a701e40a9816913d608d6364868904520a9417c86ab08220ecc766416980f2286a0a9c15300f227aa0a9c07907260de450d81270c560cfc58341279cd62112041c3d9158501e603c8169024e08d40a983910d1225645bf83b308aa020a0a9c1530c6629144aa89e50e0d054e4e68cd902a62e3211ac1690dc9049e0b4869300f21a8c4029155024e004489581250f7608d4515832c846b255470e8a2682d305a41c982f90d2601e4351880f0c7620143ba823504521044494871c846b0e4c34980790d4620148aa80111442086c0ad416980f22f8417c839317ce05a41148411120905a6008815b0616086c34d4167966a09dc500407980f218ac372862f14922a24527407982ce08a4315807905f210443168c611512316a0b3c62b00f20e4c1bc815b043603440b48dc080f301e4315816704520be44f941678d261a8c4029155130a3874539415b86f2053a03cc079103218ac6428a89191501e60ad8235218e20143ba8167024e34f431580790336224c1cb8707148508d637281678c56059c34986a3101e18ec4018769100a1dd4114838f146e0c247ad828d125222a43208b9082cf18ac4638229063628dc11a890082b7056c0b38a24844b2efc5008a2b14dd059e0ad81270dca1a4c351880f0c7620143ba91550c562e0c8958125161a01e40b3819b8c5e27e20b3c893072e44ec521415b8d261a8c402915502b618ac54a912b024a2f4c49e415b82b6059c315839306f205a634986a3100a1dd417c814f11a2086c13880d12186299a0b3c62b1292056c31583790d0e0e4c34986a3101a18940a7821b01a22a0c5478b41156239ac49b415b824e059c0ad89850c6225fa0b3c4f307261a4c351880522aa0de4460814f1096086c112862b14e60cac0928add11fd056e488839306f2053c10d84f30d261a8c40686251016164440291550c562e9c539832b024a0ea458683f117b2131c650817b0891053e17c8306824f0c440938169164218c458085831281049e5668169024e059c512819b02b62b343518d8d10061f243b4814f0bde089c20e89d283371a8c288880482cf0c44114838f159a05a409386a3100a203c3ba863b0c7a059c4948b7682cf049c0b48349159a1a8c402866d02ce26643e989cc82cf049c0b48311159a1a8c31e88030ed2066c0a7816686932b3435188030f921da44058593190e26b46378c05191a0d2420e861b08ce14d43608c9482cf08a438e8aa90822059c1348fda8e3b2e343188b628c7b20145668bc30a232f9c5e68be10c0213943d08b3e862305a409383111546004434986a3100a45543a0832d990e38744e6431182d200440938acd0d462014336831116122bd44b78b11164204ac27283f90a210c461bc82f902d20044185883304360e4c1834169865a2b34351880502d2049c4f582290cda0be430283110c562c3c6ef841115fd18163158af2865b049c0b4832c867f29746ed896c865b0c443158a5d193625b2188c62b160d0c3e2728693065905a60b4830f0622431c40187c90ed2202c2c988050eea1a4c039862b13960cfc0eb416982d20e3c17c82290622431c407863b100a1dd449484110c0718ac2cfc62d16bd05a61878311218e2014349812702d218ac53688a30b3d05a609383791cd239ac1878339072605a42d387c501ae265c45b416986f2101c8428bf50c560fd44b289a082cf059c0b4803501b60a2a187c127144a0c3c093822905f2104449e430f824e))))) (q (q (q (ReplayFast.packedGroup 6 0x52e26c8dba810f0dcc043801d15b1021e0a583730766053c04381e882970dcc0a7801d15b20dd4218814b19ca112413884dd14b1052e1b9801d04e610c41b9814f003a2b641ba8455039e08a41c782f9055a02b4169814b03a9073e1b98396829707b41e1877f21960dec3c186d50f021dd434c83131c0e23147c68ec11dc6210c1a38197039e16a40a581a10e5249a41108639104a24cc65c445586e600746c9443186e610c2224cb9d13ba2cbc0f6877321850ae632682b8888b07b43c24431803a34bc5f441d583aa2caa1f5c6330ac1053e1c8814e84ef2e3c13b8a4c87a725cc2fe414f86e6053c1cb42fb972a2e720a7c22905f6053a196c62b19a106467cf8f9d03210cae196832a87330e6464483f507f2317a1ccc3f707f231021cbc01d14a90e263558594870f427c797843921390d2607f82ac85a70b4c4e74345a5be332a18dc5d106350cfe417842886370c6c849432d904e333c2d58cb68657209c670431b93663b9c55d85ab19750c4631589ce861f2abc35242e387d6151a139c8f319c509860e281c704c2471c13942bf857e2fbc1714309a212204c01b8dd085ff395c514856912ad0bb60c78d70859b3c6c839843920dd075e0eb82cc85b310dc77741eb8ab236fc0f542cfa08205e47e642cda1161e7c79342c79e1240ac21c9028858b0184206429581ce45da13fd0191eca0a5481742799c9a32e4649854f186d08ee39d88751dda30aa112c0ed03ed087616c82c708620b32100ccb1199216e4678418b88c2062c2628f2483d707ac2b78555137107ae4e3855d1955075e0eb8f25086e3c820ebc43b088907563158b2282cf059c84241a3897e17620c5cdb108623c7a0b4c0df24b5059e7938435211505762b9855b1369054e5bd88cb0b9231142fd413989ea05a41f083d2826f104455482c51b95034617a8b8a80f31a446a0405b84f20e6200ec0d100f2168400e805b15460e4c05684d910722b840de865d116d034602d801d1b3501e600e805b1636034409b8b0100b6007403c8b2102a604e43198bd313d9054e00e805b00f244cc5848011154635343a14137803a016c3188b2081a3016c00e8b110d222c6c2ab86a3100a19b457a80d116121f4c59040d180b600745888af5163601e409d80d116022f4c55140d18d22155c351880b0b22131c7708b15167a0fc485e8b2680b7007402d810d02b9016e00e89eb01a2016c03c813917a5034609b801d02a618ac0684153826e016c00e862b13d629745838d4d0cbd04de02d801d00f20bb44f540d198d22c1a02dc15d003b034403c805b0d26059c352880f0c7620143ba8153003a04dc5c68a4b072e430c14983c0826f01e400e815302ce034409b86930d4a20143ba86331056216c42b8a4513fa158c1cb90c314ae279c3f382b10dc104de1c8813912b2169c6dc813681a3059c0a9801d00f200440b680d10d261a94407863b100a1dd40ea86930d4a20143ba88030ed20c2c8ac80d1009a3d6c319821d10b627f41cb8c7721863b043718347039e0ac413f86dd0e9a180456d8ef482cf1b940a9c01d0d2601e4352880522aa062c5e98079003a054c34986a5100a45540c5877502ce2adc0cb8c7716c6054c34986a5100a1dd403c8167003a45540c58ab7032e31dc3188b8c82cf01e40b391330a4a00740a986930d4a201440187690eea0a340b681d718ae30fc2b181a316c5075e00e8d8300f2059c89985250d26054c35288030ed220143ba828d003a05b468486310ac62e340d1c313072e31dc8618ec10eca07ac100418b824a04e41a241678d26054c3528803219600740b38c5718ce35ec62541678c623d1c6578d7b19b1054e00e818b003a01e40b39133178623341c9869317b6158c35188050eea054c5db80ad107a2fac33384e717aa173c2e682ff167e23441d18eda82cf00745e6816703172f84318810d176d059e1c9801d0d2601e45ed85570d46054c5db80ad05da0b3c5e14153803a18c45f040b3910a0824092823a803b054c00e86930d4a200c86588050eea18ac31789f902ce293a00ec0b302a600740c5807882cf059c861418b8d261a944029155226604347be862b05f61a4c352880321962a545588a67157e158c48a81678c42210a0a9c6e500f20bec0a9415b89e63bda0a9c6e500f200740599133021a054c3158bd917a221945df4153872604f434985cf0b9a0bfc208821b0d4a20148aa862b144229ca059c91302a602ca09ec095012204f20a9c6c90d261a9440190cb0b4217dc2d480c318b904f64d582a8816701e400e9133016624842b1893c8167256403c82fb0726244c863880f0c7620143ba862d0c562a3c068821b1252180a00ec153016601e400e8307027a1a4c352880321960892059c0b3003a0e4403c81390b4206ec0ad801d072202cc03c81390b4206ec64f893b02ce2db41ba818a816701e40a9801d05f61a4c35288050eea18ac05981d6826f2b7409b81a281671a4c35288032196284454480b282cf01e417d801d82ce0074183c62b0712154200ec01d02ce1a4c35288050cda0c1c3158a9f15922a545418ddf151e0be42e543078c5e1a4c352880522aa18ac0b388030f92202c2c983071efa28947318a2f061e2922183c62d0d261a94315816710061f244058593127a2fd4623830f18b500763158167003a2ac454f8a9509ca) (q (ReplayFast.packedGroup 6 0x68c6df807f2082059c734838909ca04bc0164167867a35c413582651ee241941239024825f39a41c49041067a04bc3f7886b210a0d84845816707b2170c84a865304de1bbc08a8d1e825f410456885a51c8206d484585d10476424c3288f33065500b66df90411f5238dc287859b07d2422c804802d025e26340b78d71036e3f6a097c99d13ae10744dd402d9f5200b46b8826b04ca3dc48328ebb008e2472016cfa920120cf4793898d00823a3c37586ed239a061c8df87ab005a0eac7ed8eb91fe2042430a81a5106e04ba0dbceb9036d068e03f84e5034604940f5831b1cd2166c1c483e9211606d43f782bf210a0ae40ea816700a6076a0eaca87182a30a43e38b54836b0cf43ce833f06ba075473d82f305be1bba0d1c1eb06361314845859b07d101fe1258dbf04b23c9c033825320ca0934734824100fe0a341c982ad034606b40da90091fe21f1435f84f70116424432789352129068e7d483bb048a166c287407f849636fc12c8f27049a4094021825320ca03bc121824106ca068c3f7886b06c2059c03f86f30eba3164108905e83473c9c07785a5028204d41d68fa111d22354720908f068e068c14290951a56417a1a3c5d1068d0d967939025008641947d483bb0a1e166c1f4908b050a417c73c82b10e8e0d940b384391ee21d2c84843bb96a216947a7842b0ba20eb472084f9068f424c11d89b11be20d1a125c4e507760be427f824b1ae2161a27fc1eb05f24194146831b0486090479380ef0a36166c19c83e909fe075483e82b505ca1d6492f85010fde42140b3804500fd1406120839311aa3714280451b86360e4c2cd8244877709640f5831b04820eec4bd44c596a23ea426282be877707ac2cc83e921160eb415f84c51f520eec3f7902502ce222461744c5898a272420e89d4848b28647ed8245038e4022288ca071c06290a287c5d1212626c454d812b106231ec64b8c82871319dc1c442459fb63c9c19e8d8b1f5209140838d5c89ef071c0e28fdb1d723fc2272c38d06da278a26ec2df033a21220d1c4311cce068a1f4cc99069a0d841f483ca81af035c45b83f1089620a2262cdd7150d0596090911b02c912fe2d281411bc60ea21c4c67f0d061ad219fceb907120cfa25ec3f915150fee2b48dac875b037447f840502820eb21e3c3fb1c290cfe2cb84f5067d06c60d886c68777017c118438f8b462b52182c26b04ca1042169c035063e09045824255a2aa1dd419140ab803a01ce043807304aa02ac056838d0d960bf447187ff236e0f32055c073097a02aa0edc4bf05bd02ae12a807303b644cc1c680ab12161b2c03887ff05be0c0c1e891f5053902ae0a080aa83b71d9c1c6807304aa0c140ed8125159a0b4c31584c483b7169c0dd81db1d361f42182c38d00e6169c12a813b0376076c1c783bb179e3a6c16b837f09160f1a169c2d30c5e0c121a7c2f7069d131600886330c5227f21e6c263079909560398255015a169c7bd84c50f360bdc46844c580e6095405685a7071a0bdc471819906ee35da25fc10119810fae339880684ab1b2c03984bf0b4e0e341de83031e9a278c1f583d102d209449b48b9b04f6098c13687c51b4234c46ff82551bb907060e08ea2897f01cc25ec83909b222741818b9b1f721fec0528028869f0e341bb83d486470b747b58efa84a30d3c19181ba80e701cc365830312b229dc7c9890f007a09ec0b4936880e709447a68bef080e256419c838d027a01cc03882df097e1e44411858f04c612f49c58f58897f01c427081691e6109464ac82fd1f723b7c7a6838d027a01c40b4826305fa3ee42d0838d1eb20944562436385fa3ee41ca8f5484a31c9470b420987f2082209cc5970271037627b8f48817b1aac884803d03c60b2458583c90cfa02f433983bb04a60d8a006cea501ba4da40068251232602e2247c3931f59119e9508f7888c303d46d5443587b628320e0c4351d21045e0e081171d650b4e16985570ae226da22acdc914761d8a229c63711290fee1fd83f71811109e3b5841e812f024c04b842688930e344c144319d62265204fc0eb013d0fbe45288a086df0e341b783d4872f0db41e6438f8b4a24fa11dc5d12126422c8488f27087208ea1c4c1e108490dd617b827a86d3114c40842e1856a0efc170435f8d920e22104c56704110d1e0b28bec80670f8c1994031806200cc3054305860a28d21a1ccc306cd0cd60648dbc866743e445c43138a9a3222182c3050ae2155c4a6430592a2157c51642d39952157c4e2413380ba0bba043c133010e225c52a41e9849607a416f42bf98e2323c20e8c0685730e645fc4277941633c2139c27719d908a6644856519b504ce0998897010d07b67b18f6d1daa3da47ae83431ee9053e0218e4a8267021c0a78f45026507a673d835e8267021c0f48959029e04cc350831906e61b2426c88ad185a1dc4126835e8267021c0f486a112b20c640a7868906d60cd41c88133115a169c8d5833304521df432b81ec8453099415f41ed87de123a0f4c087029e3d140f4407999de33ac03c8cb283d3256404381e9021a0dac3a741e992b2043404383730a361a8c40288030cda432c19a81250dca28940f4850f131607b2110c305057107b66778caf19b20bd45c641e98c5618cc5228a5714660bd44fe41d590ee2c2c21441cf82ba3e920a7c369010d) (ReplayFast.packedGroup 6 0x41040008007207e022c81c814d08de11d46f0903c829b001c81f849b1fea03e47b2904109f203243fc87b50f66487c67380d91f2e0334004841f0a4a14ac7e681831e7d033607c8f65013f038c04e408b9fea03e47b28007207e038c23d804b0ff234343d9407d9fde004e3a8903c800703e4785903b09f2038c022807d0dd61bd492f8521000e40fc8d887f70a4a3fd407d9031093601b427c80e3135e134481e85dd10e63fbc04581c51c72193482240018002001c81f90430bbe4102000d043000240ec0018f651fea02240368007207e13e42308013000e40fc24e84f9013e3c2c07f9031056240bc0ac87b50f66487c90a8ce7019a40f41ee84751e26348c22b852d02373fbc2bb89e11f990336003903f01c6032c066814d203226fc14680a0819b11bc23d845d07c240e204fc007207e127427c80e3013e1ed423e84ca813f00fc27c925f0a1d004e8228013206203fc7858ff500da13e4003903f0192027c30987b50f62497c06687d914d619142e2816d02ea05ec29284f6819b13e4064921f24be108c0ef8a6b0a4a3f340b6817b09ed027e7fa8089000e40fc27c8460802702240368007207e13e415b84611fe9000e000903b2086000c81e80f91e16001c81f904309f2027c0099038813f12740228722802740f40478ff501f640c40368007207e13e4009902f05621182009c05d01f2001c81f8013013e0a840ed409f9e16053c80c40038006004e37a85210025000e003903f093a13e4071800309a1004e27c8007207e127404f40039fea03e4785806d000e40fc24e84f901c61ed43d8921f019a221c001873d002605b40ba8fef083e149475c40cd81f640c406682b705624114817811b085a00e439a411b81f23c2c003820b207d0006003903f2086127400081b7207a0f9c08d8f6501f203ec7859031056e056482287b508ba497c105c4870a05046e8218007207e127408d87010a42056208dd043000206dc81e83e7018a140478580ff20623fd415b82b1208a40bc22e846f2212053406c859920323e5c08d820b14b51406003903f093a13e40ac87b524be1dba0dbc007207e127427c85010f6a1ecc92f8ce7036e40c407d80ff1eca3fd4785803f0a1f375482041b7800e40fc15b850f1eca192c0db90388a1f03e47859045000e40fc3c3850398ea40e2280c4f9000e40fc07184cb08ea3d9407d8c7320610006003903f208612740008f6501f205647858ff5000e40fc27c80e3000613fe0c090408007019c3da87b124be221c001807c82b313e4003903f013f038c26840019fea0224003903f2086127427c80cb02b2149427f888700ce000478580ff20620d3481e809f051a0a641489019137e40ba27fc4f9000e40fc07187b1099611d4260c34d2079056682181cb0112001c81f849d09f2038c27f86bd09821ec42bb84cb08de11d40ac44ff89f2001c2fd88e089f3001c81f9041087a40e421b82e7a07606de06685d482b3152481e411d888210ec81c87872075001e00381038ca2411202fc6ed19ce18d2003d041000e40e40819031056e0404785806701fa3d9401f80891fea038c2208dd50dd6017c82184ab03961af202fc0e30206040407e8f651fea001c81c8f0b007e11046ea811d0dda339c81881591fde1f0c04d817f205e0a347cb805f03b505663768ce70dd6001c81c810320620adc0808f0b00ce03f47b2803f01123fd407181590d7a071c7e6809d08ee40f40cac58b13c1056625484a520762dbc81e411d8dda339c08e9030800f040c81882b702023c2c03380fd1eca00fc0448ff501c6382c70690e1207612a4820843b1baa1bac37691b115721af46739037039607140e390431fde3f34003811d82b24062003c11d0202031400381950dbe3ae43508357036e3312003c11d018a001c292853f0a72107c1eb8834800f047408080c9018a0b9c08f835b198a0f8c10790f9000e162428144f79e7e3e5a262cff51e1605d40bd87791f2d06fe0df827110d90dd61c983b50736201440787750c763f041e082db032e38b446843019a9a229a13ec087152909ee0f08ec482e305c41b4400d8cfa19cc1ba827b1d4a0ecc006826906010986130827c87ff2f4c09282dd0ebe455490e87811f361f721f4c39b015a0fa43c091550eea0b744208efa87d34b6416d8fc10822065c3c443bb8d9611221d5c36d17110e1e4268cf2867f16a425187de825f0e1c19f812e873f021c00843658b163d0a1b0ce2101390d1e25886e8811b02344044345868a0d1c78084371e050d1e21c843b202d0d168098efd0886405219fc4430876426a014c4810051094e1358f290c2e094c785432b8ff60244014431b821215ec56542f39d921b8a15fc83b05b90ae6185839f1c11092e1258c0f11ba236460b894b16920ae415f8c14858f18ec50f42bf873636cc41b8633219e24e437180f30396251215ccb49061a305c4a58ba1182a089c3528c510c66201410d8a0f06da1dd41c58e23111a3d62125c08714f9091e1638f07088610dc782424588e226bc1ed83fe847703d4268423180da023c250922681630acc05841eb822a0f8c41a413380c604ca0b3c167119232ca0edc20b010e08c20eac6c91dc906de29c853f21f106d624c84710e11068e29e8c9e82df011403e802701da3fe20b3c8c9068904be79584371e5901fe0658800805b))) (q (ReplayFast.packedGroup 6 0x1c000840907c240f40448f131eca1e640d6846d1fea3fbc67d81c520861f3c6f2903e81074104292806f2076018401c800700020b7c0c18ff51f9a150c0e38083081237941f0903f207a10dc3e791bd1e25020e0e3904100de40ec003846f010640fc3fc8e310f9d020e01c808708de16a40e3904100de40ec092848b08fe3d9481e8f4d01ce1c9c55a8083153244ac3af90cb01862f72041c4a107ba1c6c8f3921519ce08c422c80a1055e09d41468287205d01be01c806580c21d2201cc007007240fc820808300ca01ba052c5250a5206ac25d904280cb00e481f80652081020e000843d088640e478585170a3204ec26e406f8276264a032c5e51fe900e6000806f010640e401c903d07b61f2c6f29043207614140039041086601947fa403980de12b40418d49085e00e401288d4810701bc00087cb207601b4820851900c2001c7058e0d1be201fc2708de51f46125c2599043207a411429387c50cb235548188f65056e0224785808b04ca3fd47e69019038e03a2037c06f20764384041409f85320da2041ce0b1c1a3bdc33b868309e6343a037c0dd208201bc81c8ef71a9213cc041406f9fea41042828007091611fc7b2903d07ba01bc0458f0b08760224032852504f6410a045c183014d022621d808880df11fc81e8ff5208211bc28280011f9a022c09d843b00dd022e29583dd000e01947898e4920861e642bb84b10bae43f40ee81cd1fdd02261ac8a6a8107113c81d8433049614ac2938fcd208607846994007800e3fd2037c19d1e15012607584cd013900a62219040802711ec3854007800e3e5c0be9040800f13fc785816d00023baa001c087028d00060098f6501f640c400190431fea001c81f85e3093a13e40008dfb0e6d00060098f65005203ec81880f90006410c7fa81cb000e40fc2f1800101c6032434f81f3077e05b481b8357098900a6003903f0006410c7fa85e301f2038c7e681751f161ccc92f809e8007012481c800101063fd403784f9000e40fc071800301fe03e48188f6508f6192c37e870108da148454b9045005240dc1df81f50bca4102001c0031fde012481c800101063fd403784f9000e40fc0718f0b019a05bc02286190dd61bc40f88f65030e11b407d81f3206217741df8335206e15dc08f81a102163f32001c049207200040418ff500de19e434184f9000e40fc07180cb1c16022478580cd00ce05bc30c925f1eca03ec00180a3014a40c42338d69205e40f424c8e7e8113012481c8ff509f2001c81f80e301fe03e48188f6508f6192c04486ff0e021d742908a97208a00a481b83bf03850126820814f029a3c2c07c8f650002020c7fa806f000e40fc3e787370a42022c02483df07c240ec81e84750ff1022e003903f029e3fd4000808300de17940a68f0b01f23d9407f903101161c0a037c1c9038e40dc08f8fcc809303e47b280010cf21a0c0628e0b1c1a012402390191f2e0464037414f9fea020c00086810cf203247058e0d02da05dc0908fcc829b3fd4003903f00ee03340a68fcd038e053c8204157a07a023c55c414d8002020c08f903702b23fd2066c08300021a0433c80c91c1638340b6812102e9022e00080cb051a0a641489019205e08341424089800219e434180cb1c160a3414881568107001c81f8525011240e404180cd1e16009c37586f12362473423687f7207614f48208fcd011640dc0e98ff50bca1ac2066c083011240e4003903f01c603e40668f651fea40ec29e90411f9a17940a686fd08da3e2a041c0831fea033481d853d208205dc7e640cd811240e407c8f650096001c81f847b0a4a1fdc3ca8ce70199020e29280892072001c81f8f0b02f640ec022808282f714f4167415788ce40ba0a7c5e5029e027e78584f926310226003903f0112126c81d849f0f0e4112044c089000219e4341809f1bce151a04fc00106ae45d2045cff5038e149427c8007207e038c0ab86f9067a00141d983bd011502267fa903702b23c2c07f8057033241040ac8f0b01fe40c41df82b50392027c7b280890a4a000427c8007207e032406285e502f605b40be81771f2e3f3429e8779207637d403683d7084d05ee04488bd052905660e4809f1eca13e4003903f007e41042f28dd5029f1bc423686b0813f001c81f80f901f63c2c8188ff5077e07241279040811717940c088b11ba90006003903f0002004c7b2809f2072053c0458e0b1c1a127c24d8499208a40ec81e85370a76121c57e408ba082022c7858ff50302001c81f85e51346053c292809f20723fd40458f0b0002001c81f80c51c163834002804100863e5c80c815920761b447e6853f0a7207aa0acc14f0a4a3fd40458f0b2082000427c80e30a7a3f340e3894e829f41040458f0b1fea060427c9319000e40fc0a7903b093641040458f0b1fea1bd42908468829f027c81c800107be1f9204fd04101163c2c0098f651fea0604003903f0bca03ec818800109f2000c0b786f10dea11b429081b5207a056405f8225077a0efc81b83b9075e0d32009cff501163c2c01f9041000213e4003903f0bca37540c086ed0de2339c23687f51fde053c81c809f08de11d4009414f81163c2c820803f09f237543768ce7029b001c325903e811703e47b28007207e022c81c847b20823fd42f284f901c6192c380852109a5022e17380f91eca) (q (ReplayFast.packedGroup 6 0x10f428587170a3e00e4200407b813240e47fa80051f2e410403e8fef0212001c3d386cf038a214481f807b03c2028204cc3ed00c63d94002805d07c21214215840e80fb01f481f904100c63d9404c9043096e162c3d69039000a3e5c285804f013a3f347fa85e50a65027604c81952085026603e903f2082001c2ef8ff5039603d40f987370a42005c309407d80c63d9403e9043090612b48208ff5085a17840028f97000e0f5c1f083e7207240ec28584330a4e02da03ec4830b1607741b2803722d5018e82080051f2e011c7fa80e700c6004c821807d1fde162c86d90390a1606547e6831d0bba0cc203ecff500c6410c0028f970026410408481c50142078403d86cf1f0602bc81c873121b646ec3c5407b8e66032a031c44b00f600147cb80472082001c0008e0b01ce072c2f087f3002607cc23780c30e6640e490f8a5f00c640ea03dcf0b01ca007a031c4b5069a1524270891b06bd007e820903d000a3e5c7858041000e007c6f4903e803f41047858001095a007c27080051f2e0104003846f090611fc7b29039088201f200fc5dd208200147cb8f0b0082001c03d86eb0de246c4239801f207211042858a5f013215d200fcf0b003e406400380010cb213643289031208a03bc15b83a10de61d7491982e51eca0a346ab401f800a000403184d709b20274203801f0f7e3ec2074d019053240c432c8012813b1224270859d080d01261f082050a91005e21b8b6f2075004e81f80eb000a3e5c02380072082012481c843d0a16192c00986fb002e04c2024d041207e03ac0028f97008e01241ef80e9207a11d424c809d0e02148426785df1cee410a074cb6f0093410481f80051f2e011c81d84370936012423a903d07c23fd424d80051f2e011c21b804908ea40f423780eb000e179453d87b708da07cc3fa81cb1fde0d9482140e3800a1eec5b240d9886e4102066c0051f2e398438d8ce708f20362057c0051f2e04240039041015e1e9c78580c32071032e0008fa3095a00147cb8729034a032c8188d4505920df2065c0051f2e04240e28729034215dc0008fa30192411400380f303e641042ee90db207200147cb8109095a001c05087a70bc21c3c82191b10ba64404292903b095235e2064c00705960b5c818808b206d030e1f0805704cd02be0028f97038a3e2481f80a101da33ec0bf90432072230c86d903b0aee10ec55940a1838a00147cb81091f9a028478580ed0e3e05fc3949039034215dc86d40a1800a063c7e68f970212001c05390390f4e1c3c8e68f87039a026681d852519bd022e07989088107297c6f587a680a7001c0008719077e0b847b281f7051a39cc0ab872e8097149c8204029800e07840418fcc801301146ea40059c1a382c00480051eca000402c8029000a3d9400481b31c1638345bf4029854a02ba002c0090bba012c81c80051e163fd4045903f005203940038a6b00a61bc4821846d1dfd022e0458fef035e3fd40028f0b009640e403080092082024c07285dd000e000404c8203207610ec53586ed0de2339c23681f319f60724821903709621c943fe902f0f8640c204cc03f01ca382c706846f013a439437e904308da33ea045cff5000a3c2c0259039013200242d085dd000e065c3fa81bd0e661adc92f8a6b1dca410421d8081a1c240ea002c00503aa0022002c04b2072029c09d800500ca40ea002c04b2072022c7e68007001217740408ff51f161cc4673873323ce071c053813b208214ac0aa8005013a11bc2034089a08a0adc818404b809602060738ff4809741041f880090b42382c70680811f9a012c0448f0b0006060c5bd8a8107120e72044cfef00121774003844114d61bc423687f51fe9012e0408fcd07e200247058e0d035e3fd4044903b08660f64025847b207e02847858aad21ca410a050c00303062dec75c404b8096001c03e870b1e16141400140899fea02047e6804b001217740038e0b1c1a0224237809d0dfa11b40f981cb0392410c81b853d0976068c08f835b1bf902267fa8093009600242ee80070002030c04e86f70dfa19a423681f3017e072c0e49043206e12ec6b487250ff640f445f8db481030204292852b2076002402585dd000e028404e80890df9028623b84c08103002402580a10f321bf4040809d207611bc061c47711ee40f2050c0090bba001c044c46d01073e2c7fa408187b210cc02585dd000e3c5420f8f13207e02fc254903d208a3fd47c587030e62339c32a809d206211bc14882d1205d01f653580e5102901be32a903080a703d4003803f14d61bb43788ce708da027469387f508de01f2001c11500a6060c00140398c1a4062004c0392082002481c806f1e1611045ee8191008a2fbc3ab8125000e021c04087270de61d747a88ae701062ad418190310c6603bc17540838616284c895406f807241040c8806f207e00040048bef03063fd40418de50c660c142b04083a0822fbc3ab903920863cf42f08bc5032202ac61483f9190101be8208ff50bca002481c843d00722fbc0c18fcd00de40ec78a849b243e1ed411d406fa082002481c843d1fea17942098c29184a16346114009807200243ab904080131494037903b2082020c78580a108de022481f8ff5093610ec3fc87b5243e497c20f80091ba90226003848b08fe3d94044903c814301bc81d843b0072) (ReplayFast.packedGroup 6 0x13c18d8fee809f024c040800b2082178400b903d0946072c0478007000201b4132826b203240c407980530f4640dc15b825d2089012629285270053106481d40259eca40c417c874a8017005c81e80051f2e410c820800b0942129481d9045004a00a478580411baa1bac8e680492072230c1ef8fcd014a3982024d043002e40f400584a1207612948228025208200147cb80291e1601046ea86f108da1bb423580bf092e000428583db07fa11dc2268f65156602447f781dd01920382014d043002e40f400584a12076126481f8005005240e43f58047800a3e5c820850b002e40f40038fcd031e041c6b880751ec900968208005000204747858d3f1a3614f4012818f05bd00a602480a6801741048218047208a002c08e8f0b005240fc00980631ec900a602390452082002c08e8f0b00ae01ec81b81c92086005c81e808f000a00040149039014e063c0f088c30bf240ec81782bb00da21743ae826504d6406411f90308053011c8229041001604747859043002e40f4219903b010634fc7b285250a7a03347e6400b808e411403d9037039241048218017207a023c0028f970002002c785804101da375404d86f1056a0aec23690310bf2014401481dd1eca17947f7829f207e05fc3a590388017011c822807b206e015c005806f056a01f2005d0412086005c81e80051f2e002c036903b011640fc0098f65011a40e42858471009d022e036903b00d23f3429e9041000a3e5c461844f207235b428588d680af03d4079805680df011c822807b206e41040e48017207a023c35e872f000e022c3e78057a062195481f40518392001c009808b00dd011e03d9037039241048218017207a023c0028f97000e18dc1618051207202647b2804701ce004c02b809b1e16029c0c788c3207601b41ee8edd128e094c397808b2061026e033809c80af00147cb80991eca039c028903900f640dc16181c92082410c00b903d011e015c78580670876489c81d871f11863f3202bc0991eca00147cb80e700a240e403d9037058607248218017207a023c000805705be063c461903b00da4bcc673826501d21db204cc0512072410482180011c16383404c80a11e16018c04d40a180ba110c21d903f2076122c101409980f640dc16181c92082005c81e808f000a3e5c04c8f0b00ce0104076809da30a375204cc051207201ec81b82c32082410c00280011c163834046903b00da026404dd03f09621d2c245839321ca138204cc1c9002e40f404780070f49023646182ec80a301ec81b82c30392410400b903d011e00147cb80070a1600247858051001601b481d807501063d92027c017207a0f6c0028f97009e001c1fe8cff0f1d01d623b854a80a3005c81e808f208201ec81b81c90586002478580051f2e0144219903b01063d94073847700ea4bca041d043000a35c43f580d280a3005c81e808f208201ec81b81c905860024785805101e601f6135903080a3005c81e808f03920b0c0048f0b07b600147cb850b009e001c91392f3128e1b3c3c691e10e5e0ff423784771eca01445b6828d01161e9c81880151a8e373c817400980ce11040769185001101ee8209043002e40f40028f970002078c03d84b11a0a40bc03e9039009e142c1ed80831e16019c22080ed00121bac376925f0cd211ac1fe84771eca02443fd9045011a105c0e281c70235020e0028f97208201f481c850b2086005c81e80070002020c82284810ff63d9404984770a9604247f74083800a01f482181e3000201ec2588d050106357c3fe4083802e40f48178627207200147cb80011c1638348188265203207f465186750ea63d940828d1708de007c270407da08601ec03e8f0b03c600042588d05205e099413590192062040c07980171a5640f203ed04303c6000403d84b11a0a40bc8208017207a023c0028f97000e03b403e843b023a40ec822841911860af42928e831f9901f607680051f2e010482181e3000201ec2588d05205e41046ea86ed19ce01f47b2809b0f8609fc12f903080fb1bb43d586eb24c6497c07680051f2e010403381e3000212c4682902f072a005c81e800701221d2c3fd83470ffa0a3482288bf055e40c46e7808d0502328c00a81c50f5101ee82080051f2e001c81f85e500f63c2c02089a280f7005c81e9043207e03d482080131eca018c03d903b00ee000404887fb00fa094c210921f0f6a29ea03ec0131eca410c81f80f520821794031807b207601b4028800101221fec8228017207a023c81884df056e079c3dc921f0eba3c4c1748525077a07548a5407b800202443fd904503c6005c81e84bb1a0a40bc21a85d52071018e8208005087a10dc6b8903920760126461818e8073176c55c8754804f12442e8401f854a2db200bc00500c63d9400f8051002e009c81c84870091009e00b83e7096a01f47f78027208607440028f970212018c7b29041000e142c3d3870f0e2e061c29181a10aee10bc241903f087a177c2ba85250699005e0139043208240ec293801f000a3e5c03e8fef0212018c7b28007010640e407180c3207e005c125401f804e410c2258f0b003e03b47fa4027800a3e5c82080631eca01ec2439039090640fc03e8fef0212001c3d3845b0de2009c7858265000a018c7b2807b090e40e47cb807d1fde04242378483207e001c82087a7009e)))) (q (q (ReplayFast.packedGroup 6 0x1c4a05dc0550175032602a8710818f01548c340b7816e39a2062c8390ff63542061c3f7097902fe3178cc6817b332c3158cd2816f003c6b7405f80be3a3a04dc0ad1db1024618889d8811b049400b4025804a035c3f08a5080ab01540468a411255023640280870eea0244315808c81231844438408d8022181c45740618536376202bc97925b1015645a808710f201844308057024a2f4c02a407f8b3606f2030c6331261015e57d860680ab23bc318893080a32d0c307403d882a067a019c7bb09e60e4c2d29133006612fc028803d0286049400686870062211404d801d00aa0ecc56c907d1e3a110c3e2907a80ab015c5d48c3b18522bdc15c8a8680a30b7c07c81bc807b44cc00684f3019e1aac3398a17061200f48ba877b1dd6151405e87fb124500ce17c87bb035a0e4c1568135005e0aa4019800d2266026c10d8c530286065c00e82710e6a2b64028907e806729dc36582fd1f5500be97e82ac801b003401780318d963e4a017c6ad075500360068263001a13cc2d28d110d0e1a840179133009e43e40198661006223a2027c055017100368998393005e013c27982f9054e0ab46b880610d5e02e41bf836d0f7a00f46e6800c80c31a8427986870cc2085430583e30751013e027802f00c219842dd802f00c2013c350868701190186027806109e61abc1ce40618d4213cc2a38de71101013e1c98867005e1a84279868702be226403080b5009e0f8c205803b042a2aa2027c6ab009e0f846e8404f817249fc01e402fa26601fc027831f06320e4c017814111d101fe599804f80fe02fc18f8321009e024401d83df1da235c420186a109e602dc0d68519027215042a381631ece030a05bc321009e02fc18f8eb11b8a02da028c38705f61fb402840b7817e0c7c190804f012200ec1ef839309e602dc2d281ba80ff19f434382a4809f13cc027816102a61c52027c31f07260bbc18c8321009e19f435084f30d0e04f411582f907be0aa42a38dcb0696099403f80c383ae2fd2027c39309e6168c02782ef11b621ea05fc31f072604ca05bc3211da62cdc8b540b59ae20d2416f40b181de0acc88280b081670fd41fd405d881a017415640af9de63d2c2968f40814f110c16c40a184d2062a04ec09d014e25a405040a7860e09e204ec09d0ada155c125409d87de18ac04e40a5810215b404e40a1839e18ac19780570abe092a04ecd4f0101026e043837880fb3534289405781023ed402b897d06e6014c4ce899b00e60ed44b8880518a21dd410d807c80af266c04e8057133a0ed4407863b013625c46d992d9154a20da04ec99d010e014c6288970813718ac04040998ade15a400940978d221a8c40686250fc6368c2d989a50c8a190c08985e6812716941d6405580aa07a2047c0432669023627e82e28117025c21840898d92052a041cb17045101c6062807081032d3c0408227010613945d3407d8d963d6413887dd072a01f2041cc31185e1a34352880f0c7620143ba8c5104360e6c41b92d905e609c416d8a9d142902060438a8280fb0db4324407b9b222ac2012c66d0fae009203acb4d170a2d745c380ab00f625d403a8e810ab6168c56a8b7080eb021c5c28b8716ba299403e812517a601d203ec8d30c66086c47289f680f72d345c2808714ca2e1c2b9863313ee2d7417c807b0436104203dc63313ee353446940758c6627da037c70512ed018e319862b12a9015e04380539b222582028c0110c722b1a027c0dd10c5012e0cb8b388093136c66040478d0e2dfc26c8b7b11562b841a68d71043901061c585a7015a06f41bb82f71c1e2342014c2551009009627380b2803f376c64540178b4e0e4c05681bf1551004e63e8c81000e02aa005c62100130e6c8674007990200245de8c8316d236cc1cd89390396433c1da880f0c760f0447a8007095623e42bc400996d231fc640868f0d4a2014004877522aa001c511830d1286086c7ac827107020e541cb4009810e2a4a003c63318f900161c8813e80033fd4003800b0396000481f80f50bc607cc39980090002004c7b280052072005c237805d0405005e000800b207e178c07a8017207a128c0e5800702a10026000903f2076036400b903d07ba487c000903f00823c32002c001001640fc2f18017207a128c0e5800708e2001421e9040800b03d426587af0f6d00060148017207a009481c800b0946072c04780051f2e41040048f0b00963fbc000857713c2011a000d041009e1f340028f97002e40f400580252072023c25181cb00520024785850b0bc20f6c00380011c16383402485c10aea1f6c2199215003d012629285270091013e00b903d011e009481c800b0946072c01480091e160f6c0008e0b1c1a46c43348a5f003f115c81d846f08ee1f2c00f8f64809704242bd8f830dae3c42024c6e720750106025800a805319643288088804b01047e680051f2e002c0148e6123ce1ccc0038025016a3e2c2ee8017207a00040668f6509161d2c27082f909660222012c00b00823f3401480051f2e041c00b903d0946072c0478007199a031c073802480531494296802880830124785804f1fde076404980ed000a3e5c0208017207a002c25181cb011e001c0009335055e03842599045056e1964818404f9e1600147cb8017207a28740054049802e40f400584a3000a3e5c82085e10092) (q (ReplayFast.packedGroup 6 0xac66383b5103a3144402812504361dd400b8c4c808b00fc51c80bf007f00ac01cc4e500e500de14b8f8c80570cb46644027901e18ec40287751d2e4b6455289bc801f3d1c6358c608007021c55f4001806e003401c8027001e01543438e6f1c7a0adc0228e650002397c2198e5d04ca101c6f6846f1c0a0202000c00f008a3994080803f001a00ac2578e5d04ca1b9c02a8e3d1bda003c12c800103f605b433586710d761a1c3378525178a000c6c7854506823be472c81e31a0a0a9c714801d051e29341fc8a28808b003401c8437087a397c0158e5c807f00e400786b90d661a1c5f785530a4a0f4c05b4039801e09b47344027804e00de136800e8057003c3438f98804f19447328e690056009c72f402b8f0e397421e800c804f10dc006400f8056003c3f5803e801f00dc013800d001e10ec221803909b23a7a01fc02b1932009c006800f08821a1c01b803f09b2101c6ca802b1ba6071c08b86511d320adc0bc80ef097619ac29285c919aa3a2425280dd011e384c1268df2807f01543598044806f009c006800f087600ac02a866b0d661a1c3378757006e151c01f80458cb61e1c042403f8cd6009c34387570cde00ac006800f087600dc2a3819117de00fc3e5819301fa18cc02c8560807f009c006800f0cd61a1c3ab866f005610ec01b854709620464220803f0baa35ca01fc027001a003c015843b006e110433586870eae19bc2a381910c6615840228ac100ba397201bc1190d0e2fbc3ab853d1aea061472f400f804e00dc01f8d01001e017c26c811919fa061468c405f807e3404013800d00561a1c2038d2108661fac692403f804e00340158149007e34842198d251932015468a8037004e05243288d39056e01a401584b10cd6017c2ee85c909b2341c66a80f302ee071c69484a501cd017e013800d029200fc6908d190d0e064407483990c66158402ec0ad00b3015435d92a8808b015435d80590fe100fe01b80270cd61a1c337840709b21d5c08c854700ca33f201bc027001a0154359865b1a5a10dc21e8d250f0e3482013cd31005601543438027006e393c7488407133e0f7c461846f1ab20b146538da11afa046c6ff403780aa393c0138b6f0056009c006843f1d6e19447618eaf094a00dc29e8da1056e39a41318dff0192377201bcc990055009e0068687004e00da01cc00d0d0e00de2038038804f003401c8ea3001a10e4237802b00aa1ae4335866f1d6e393c25884d908fe122c0778eaf1ab200fc01385471ece15dc1b08a8480571ae433586870cde03dc08a800d013200dc2a08039080e11fc245846f09b20f2c3ab8ea31d5e356425383dd02ce18cc01586f70cd218ac22c4039831a070201bc6b90d6617dc07b86e7023a03dc08a805d0ca2027c02f8e91008a026425790ff07ce0cfc01b866b00ce19bc2a282571c3e039493f8e7d00723772072c16d01ca072c6ee405f801a19ac343866f08822fbc3ab81190a8a06146b9405d822a03dc02a86bb0d0e101c24583df058a329c02e811f022635646be805f1bb9047e6ff81191ac90476006811501ee130c02a86bb0d0e393c21d81171c8a101c1ef875b02e6136402e811281333afc02a8e53001a045407b8687088210ec74a8ea7080e122c3ad846f09b2356c04c8e00813f03dc08a80551c7a1a1c734800d088210ec72e8e5f080e1d6c23784d9010237b404cc099013d0466343811882370a640b841158d7219ac35986870cde045469885450bee1d5a08ac11b1a62003e02a8d150d761a1c344811d0a4a003c67e81151bee347c67c82ad1a160a6417f800c823b1a1c2a9411b9a321ae43598687030a34c42fb8cfd0233003c292875681ef046407b8eb7001a0154359865b023a03dc335866f087e046c748411d81ee0154359865b1a7e34c420d800c823334c407bc6b30d7219ac343866f0be603dc0a485450ead03de02a811d02320c9407b8d14823b34b435986b90be6015432d866b0d0e19bc0068757010a046e3c3854082331acc35c85f3023234d408e87b708da340468c811b030a341c67e81cb1f1104762ef849d0d0e13442678443087a11bc4e0411b8d0e2fba08cc4430019045e02a8d150882390a089c00d0d0e03a411b40819cba122c6a5407d828a0c4a02ac26b00a9000e2928687000602da02ac2691a321964732800d088639a2012c565004900161178004804b16bc012400d801a04345fa400d8102087c5fb83e50c56309c0558087002211bc06b88050cda45540568393001a30143a1807d108d003661c88e7015600341258c330aae0152085c74310be01f6284807c820f0e6c19140e98ace03a2081c0871705018e5128ddb00c6298207fc4d51219006e111801a81f72b4c5338b7d16d625dc349885281f30e3408b8f7a80bb329c02e40f593e2233c586815c81db035c18740eb995a03b41c380d7100a45540438aa101d60be43188c490822086c4a18b7481db02ac1c340eb946218cc65640e98ada004a06bc6a50d1e1a441da8cb70d4a1a3c1da8ceb0d4a1a3c35483b5186a159c3198c91001a294a027c67d009e37ba04bc0d70371015602a80968073015401c408f80aa023a073c0550f45039602a833681c7015438640e180aa096a06ec055124d036602a8d6a81af015423140d380aa0a8a067c05525e5006e02a801a819b015423240cb80aa) (ReplayFast.packedGroup 6 0x98405180ad05420a7408892912506491c19582f1121e031c25182d4804b1b341d58045002e240a002c03f0b4200145f18b8f19e2009459183a3011e0e3412a881b181600fc0028f1717c500fe0028be314aa023c01f809119b62e3c1868cf100a600544418c89006632c467a84e5164500fe0028f4d17c50016047803f077a33c45c78277061a001465882010d2e361436382db103645543ba8943137a086c138828f153a2932002c03f00ae336c5c7830d077a09dc00a8cf1000a29341c38695103645543ba8943052e26f202bcb8f077a09dc04d810d12f500fe52a803f00a62f8c3558cf100ce001201fccf11962015c5c7869700a62f8c0438abd07360c3402c86c710361dd401f4059810e2af4186805317c60e6c34b859b0aee24b42d485bf00b245543ba8329064e26f41c18109009a07f40cb81a108521ca427180cd2676182467640598b7e16f40298be30736177434b8087157a24b43c0881b07860f0436280f3056e039c069816d0e56016460f812b013e322202cc5a90e7e021c55e805317c60e6c2cd8577032e3c4421282bf1bf20e4c13940579962014c5f18087157a336c3ea807d06f62c8c40d830b0eea2e3c01fc099070500965f1899117c61b341c685a1007e0fac139836d0cfa12e47154005920600cc5c780570d421f5466d80ad07fe2af418c836b000a273c0418025088a005426186ab09f601647238127041e01b202bcb23171e021c3ea8cdb157a015c2d78ee31b0e384440d882104360a6c3ba82c71499015e55e85250faa0ef400a85f50b3613ec2d4842900ae240a03ec7d519b632c41bd88210c7601f489d89ce80fb336c3ea8cb106f6208431d881b0eea45541b58abd07820f0c0f78b8f02d61f744a18099051e00545268393196213b466d837b10361f5c2d9823d217e065c03e85a5226901f666d8cb106f6207c312881b0cda16cc64487c100fa171c096850d048a179a02bcabd032e2e3c5f1805707fe494414d8a4c813f33c45a88f3b024a2af404f875f05ba2e3a04fcf3b157a487404f8cb1148e17245c7819714f205ac5f1409fa1962d4434b8073071a06bc13b81b0804b0094644409b87fe240a02bc05702d502665c7915505ba250c2cd8125032e32fc5268775061a0a5c4de8cf0811f021c55e408d8a2e0b12042c0a71fcd020639f808a80eb250c16e821b01190006000816480e700041af407180020cca037c001130501b6000813680d30004090406780020a92032c0011989017e00090d680b3000447e405580020852020c0010f8900de00090f880570f1c006401d806600340ae82350149005e00e800d06e600ac00b8f4d006e01cc0208b2513a2228c645404180e62984346807313e20104402880d0c4a200c86587d700a600544298b0711f61e5c092805900aa004a02cc073160e0e3402088050eea16840dd8197253603ea029c001077500de7a6802b00e6003401b857301ea25b409288b2806f01cc00b8037149e01cc02f403780a6359c00a80731e9a005c0159145100a200c8aa87750f9227ac3cb8a21024a2c3401b85310b7201ba01bca2f006e2dca029c01713d60034039802b002e3d346b38015119e014c020880d0c4a200c3b490cb100a1f5c349830b1eb6016402a8c6280bf18bc67740558b5e1c1402a4059a2aa28843ba8cdd148600dc03a40558b5e3b8c6e4876316c236a41d383a51ebe132407180d3020a1cac0d285810afe187c278845880a701cc020880522aa0b743cb807315a501068a28b28807f00044f44017805600fc03982f700a6010420888cf043601541db8075228a200c865801680ab01cc4788b2480a70034015803f00e6014c5928cdd18c21a4c2b684c70d4e444c402866d1e9a16a4630800d13a202cc6458033147e059a029c001005600fc039868d0d963d3422488cf002a1a9c40190cb0f92005c58c89c310a614c40098033194900fe1b1803e808b0004366838b0136435c0568fc31d424a2c1e782ee807f01cc0008cef113a1b341c582fd06be0a9406a8f31002a01c40b480c51a863184228826d05a900ae1b980731c3600341b98073157e00441da8803219600ac03d800106060e2c01f86cb157e1154316801515d62a3a015c373005500fe2b9856d00a6161403d402b8d9601cc55f8a5d05fa241c6a8845314cd005e000838d0d960bf422a8983002b02f401f802b003a0054317805916fa016402a8017008a0166315801480ab27d401f8a05005636cc06b880f0c764b64079884f1006432c6cb81cb00120adc00a863f0175005601580d7101e18ec40190cb1016164c4028775067a1a3401f805500be281442789f51b664b640048d9703960adc07984ab00b2033c71991bb002a081c0d08ec680bf00ac06b8633100a455401f8bd1010e2df4555805d92860c340134055998e01542d2803f189e021c5ea839317020fa400840558002015428382a500ba021c01580d7100a19b48aa8a6300ea042c5b3405d80aa2d6c5be40558056035c407863b1006432c4058593100a1dd48aa833d0d1a01746d992d90012365c07981cb05b60adc255805904e22a7410d894300a9017601f8bd480ab021c02a4059873626f41c28665062e0c540d0872d0e56147406580d30c8e01b430e4055805600fc5558a7106ea2a32022c087155500fe05e8087007e2aac5be8045002f))) (q (ReplayFast.packedGroup 6 0x7c20286ab0b4a020401b806d084a065c00e804b000e021c00c8b830c5e1b943bb8a4e8033012c003801701ae203c31d88050eea45540438be10022336452589cd1286276c1478dd88003005c06b88032196012c00380270a4a007c720800d083a0004006855b216100060018017001e007c20284030b4a035c405859107e200342ad90bb09861494720841d113e37d422380f1003201dc34880070042164c19e8167093a13d439f868518f22bb4038803b0bfe084c22f81f912c6187406082c104de08e41b8919f000203640424021801e000c00f840307e2005c34586a1091a027401080090046005c06b88032196012c00385a92296009c00b80d710061f2440585930b220cf400690bb083a453c2618663088e14d408784ef046601dc0a4835d04c6091c097804301c100260258007179203ac6598caf0c7200245b940238042005c350809d003e0fc406b88032196202c2c8800d0096001c01184c32176009e5ef8ceb01a2335a011c023001e000c00b86a1013a007c201848d2126005c006835504da02bc85884392171008e010800f0006005c350809d003e100c24686730cee1014043800710d2059c39f8c7915da00ec62287bd08be0904060802313f600b2011c017001a0d441aa826304da07b41238345059a1c640974021801e000c00b801f0806123433b8405001a27ec26c822105be008404481d68043003c00380170d42003431b88390b521e4c03c401f8006003c0ad800f003e00840138ace8043007c001800f0b4a00840118493004f112c0018ad109ea00542718007002e035c40287d702ce15f2011c00f000606cc34e402180062b4433d85a50081007e0018d89001e005c00685a500361b2426c8ae11156011c02484951ae206cc1a68ef101420ea40628839006a090418f86770685006e445800e8017001c00b80d7100a4554043800a801f006c010800309ea1aac2d2808712b200cc17c833900ce2b443df81390116069c2ec80df05162a7410d800e803b000c27a800d000e15b42b9809d13f6054c4e1401b802a000c00b80d70096021c0038959120e00cc00e86d3003618b45f080271719006e00b80d7001a001c01e8c468027086c00b804b04c6013a005c03912862e0a001c01b007e001c0018985107e27444bb839b0055000e00f80031bb6004c01f800b0006001c1c985a116d627fc01480ec8027004c00fc003000e007a009c03f0036000c6ed8023002500fe0058083002d006e028800b007e01340928bd300a2005c0068053007e013406b880306e2001c02b83f500361a346304057880e421200dc00707ea2d7c001812d0252002c146800707e60fd428488eb1dea07fc00d4053807e035c402866d22aa000c00383271286199c28683f516bd01460038c8b11f601445df89ff00571a34005828d219e24e451e86e30956072c015405180160e2c713400b8016005a013c80522aa0172005c0d7100a1dd48aa80070006018c63180391e9a250c18686e50016009a026c65f0007021c003800302060be42e589068007000c025cedf06da005a001c087000e299c0038003010e001c539868d010e01ec003839b045a01342b186a713de1c846109171100a203c2d485b70b6a00540f787750c76166c96c82b710de2a7c05d8b790526012a026c00704f9008e0038b6b0ec2008c4d4403d9006432c40287d7007a16e485f861f1b49011600b80d71006432c402877522aa021c0038075157e29cc17a8a9e801f001c483800f18a2167c5c6403983362e32005c00b137900c6364807c800f18c4022800700a600e41c9803300622ee45d78bb5076a200c865804d108a2ec42d986c3176d01363558bb7002a16e43614031804a00c2022c05318d60ed4407863b1006432c0298007007200cc146862b11da312c5b18d971d2e4b6400485bf0b7a00ae0798044800f02ac043800701ae201410d86310c564554029801112862d8a003c09101ae20143368053001a00ac00a82090ec2013407480070c62310c3908b58809b024406b88050cda0034015801504121d84043803900a60e4c3ba91550b4218c45458c43020e2d62015c03900a60e4c0398057009a00340748407010e035c402833d051a0be419c802b20d202d404790851e6e095c02840578072014c1c98073001a03a42038371210a00ae048804d0ec200e40298393001a166c04380d7100a1dd48aa80c30056041c19d405181624122026c03900a6101c1c9807300de003407483f901ae20143f4866d00a2143427484eb0a2a013419e908504ae193c82490ab00d607ec02b4091810600e2047c3b119d101461fc805081070db406a4053807202ac06b880500a6020c10d8d4d10b1020e472803880fb035c407863b25b2340c0044053810e364201cc03900a5016626480ba80a7014c8aa801701ae18cc04389a70c562e0c52b805d13f9015e160809680a720140764045856e02ea01ec8030f92432c40287d71b4a16e401e82c322b500f6276852f229e00f485f403f8ace0032012c025071a1ab435586af002a00fc17b8411054e01141b783d107aa05a43cd85f11a8606ec0c486da808b00fc1c682f7055a02a405a803f071a0bdc15392eb0d5a0a341de829d050601ac159826107a2491c9418353018d00fe356834f04ca02e41e686af0d561ab4146838d077a03e41e4824904a2) (q (ReplayFast.packedGroup 4 0x36000801100062c3400b800d0486002c010800f01261f44169826304310046001801706e204ec5a881231b8d00360018017001e007c202800b0012000401080d7100a45542d2800d05ba04945868fb10d920b4c044887f03ca03fa006c00f09b2005c0258087000e29cc0188abe8017006c0004009800e00e2000c0090c5e001c000891f0016290a000c00f002e035c402877522aa012c0438007001a00045398075140d000600680010b52001c00b80d71006432c6cb8a4f0096003c001803300890036001800713f20e4c548800b801e02b41c980030066005c00f8405080637d4000802105f21744208802f0d5601fc0d480648013001c007800d010e004466c856d0012292c1808b8c801300340038cd90ada021c008804b17c22e344b58cee8003012c003800f0006005c06b880f0c760004019838f001600245f08cd9149601844e640098c5e001c001800f002e00041c788cf0066006400a804b01ae203c31d880d0c4a20143ba800d010e277c42a8a07148629244fc85110d1e0c342f485ed078a016c2d685b100b100060008008803300040108003001e007c202801701ae20143ba85a5010e001c35584f5084a02040cb803700da237c0108003001e13d435585a5003e1014040803700da001c01c800f000613d400b838f0042) (ReplayFast.packedGroup 3 0x618ac00040038022003c0018007001a0024005839b000900463188000800b0ffc1cf400180020012007c00118c900360008be8801700045cc4009800233da003c00100061b2c012805f1205000e52a8001801e001c1c980ad0002234412f82aa8003003c0008007000608d4010800900262392004c0070042003c001801f080610140048055011a123a004c09511fd001e0008021001e000c00f8403080a005c0058df50022001c1448211050e460410b80db01be3a741b3866100d1001e004801701ae20148aa8087000e003409282dd1c35)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43101 : (runProg 6 (evenMask 217) (s43101,get4 s43101 0) p43101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h80 h84 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s43101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R Z7437 u80 80),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z5237,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,(R Z5665 u100 100),Z1738,Z1738⟩,⟨(R u57 Z2509 57),Z6390,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4324 u100 100),(R Z7741 u28 28),(R Z165 u20 20)⟩,⟨Z1047,(R Z5356 u100 100),Z1047,Z1047⟩,⟨Z1952,(R Z5772 u124 124),Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z6592,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4590,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1225 84),(R Z5460 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z6788 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z564,Z4828,Z564,Z564⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5562 u93 93) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6168,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3615,(R Z7049 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3886,Z7515,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5266 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,(R (R Z5686 u100 100) u127 127),Z1788,Z1788⟩,⟨(R u54 Z2723 54),(R Z6436 u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4390 u93 93),Z7798,(R Z271 u14 14)⟩,⟨Z1108,(R Z5385 u115 115),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5794 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z6636,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4654 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5495 u114 114) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨Z3428,(R Z6841 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z621 u14 14),(R Z4853 u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1564,(R Z5589 u100 100),Z1564,Z1564⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6218 u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3654,Z7110,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4026 u114 114),(R (R Z7593 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5291 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,(R Z5715 u124 124),Z1833,Z1833⟩,⟨Z2840,Z6500,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),Z4432,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z5819 u117 117),Z2024,Z2024⟩,⟨Z3231,(R Z6692 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4718 u117 117) u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1358,(R (R Z5519 u93 93) u124 124),Z1358,Z1358⟩,⟨(R Z2236 u108 108),(R Z6044 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3500,(R Z6865 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4882 u127 127),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5612 u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6284,Z2423,Z2423⟩,⟨Z3710,(R Z7184 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4247 u124 124),Z7653,(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5742 u114 114) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6544 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4485 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z5435,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u100 100),(R (R Z5846 u115 115) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3328,Z6743,Z3328,Z3328⟩⟩,⟨⟨Z538,(R Z4793 u114 114),Z538,Z538⟩,⟨Z1390,(R (R Z5537 u93 93) u115 115),Z1390,Z1390⟩,⟨Z2253,Z6104,Z2253,Z2253⟩,⟨Z3564,(R Z6940 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R Z5204 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R (R Z5639 u114 114) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z6340 u80 80),Z2461,Z2461⟩,⟨Z3759,Z7265,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5243 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R (R Z5671 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2524 57),Z6408,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R Z7749 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5362 u100 100) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1961,(R (R Z5777 u114 114) u124 124),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6606,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨Z2145,(R Z5972 u80 80),Z2145,Z2145⟩,⟨Z3386,(R Z6802 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z586,(R Z4834 u117 117),Z586,Z586⟩,⟨(R u126 Z1539 126),(R (R Z5571 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,Z6184,Z2334,Z2334⟩,⟨Z3620,(R Z7075 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3931,(R Z7548 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z5275 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5691 u100 100) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2738,(R Z6454 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4399 u93 93) u114 114),(R Z7812 u108 108),(R u78 Z290 78)⟩,⟨(R Z1126 u118 118),Z5390,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),(R Z5798 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6644,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z450,(R Z4672 u127 127),Z450,Z450⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5502 u115 115) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6006,Z2196,Z2196⟩,⟨Z3445,(R Z6847 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z632 78),(R Z4862 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1574,(R (R Z5596 u100 100) u124 124),Z1574,Z1574⟩,⟨Z2401,(R Z6236 u80 80),Z2401,Z2401⟩,⟨Z3663,(R (R Z7133 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R Z7608 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R (R Z5298 u114 114) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1844 u52 52),(R Z5720 u115 115),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2849 u56 56),Z6512,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4453 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5418 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R (R Z5826 u114 114) u124 124),Z2048,Z2048⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6714,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z493,(R Z4772 u100 100),Z493,Z493⟩,⟨(R Z1365 u28 28),(R (R Z5523 u93 93) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u108 108),Z6060,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3517,Z6875,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R Z4888 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5619 u114 114),Z1637,Z1637⟩,⟨Z2428,(R Z6304 u80 80),Z2428,Z2428⟩,⟨Z3716,Z7208,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4272,(R Z7708 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5335 u93 93) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1921 u117 117),Z5753,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6554 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4498 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5442 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩,⟨⟨Z544,(R Z4801 u100 100),Z544,Z544⟩,⟨(R u84 Z1422 84),(R Z5544 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2257,Z6120,Z2257,Z2257⟩,⟨Z3572,(R Z6967 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z775,(R Z5210 u100 100),Z775,Z775⟩,⟨(R u65 Z1700 65),(R (R Z5648 u117 117) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6358,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3776,Z7275,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7468 u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5250 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5675 u100 100) u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2625,Z6416,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4356 u117 117),(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5369 u117 117),Z1079,Z1079⟩,⟨(R Z1974 u118 118),(R (R Z5782 u115 115) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),(R Z6614 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4631 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R Z5477 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2160 u58 58),Z5980,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,Z6813,Z3413,Z3413⟩⟩,⟨⟨(R Z596 u108 108),(R Z4841 u100 100),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2345,(R Z6196 u28 28),Z2345,Z2345⟩,⟨Z3641,Z7088,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3982,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R Z5280 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1819,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6468,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4408 u93 93) u117 117),(R Z7827 u108 108),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R Z5397 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5805 u114 114) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),(R Z6660 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4687 u114 114) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,(R (R Z5509 u93 93) u100 100),Z1326,Z1326⟩,⟨Z2212,(R Z6014 u108 108),Z2212,Z2212⟩,⟨Z3470,Z6853,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z686 78),Z4868,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1600 u93 93),Z5601,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2405,Z6252,Z2405,Z2405⟩,⟨Z3689,Z7151,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,Z7617,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R (R Z5303 u115 115) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,(R Z5730 u124 124),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6520 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4464 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),(R (R Z5833 u117 117) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩,⟨⟨Z512,Z4777,Z512,Z512⟩,⟨Z1374,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1374,Z1374⟩,⟨Z2245,Z6072,Z2245,Z2245⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4893 u114 114) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u80 80),(R Z5626 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2448 u127 127),(R Z6316 u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3729,(R Z7234 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4291 u114 114),(R Z7719 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5344,Z1023,Z1023⟩,⟨Z1925,(R Z5759 u124 124),Z1925,Z1925⟩,⟨(R u121 Z2953 121),(R Z6568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4548 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R Z5447 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2100 57),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,Z6759,Z3355,Z3355⟩⟩,⟨⟨Z548,(R (R Z4814 u93 93) u100 100),Z548,Z548⟩,⟨(R u84 Z1428 84),(R Z5552 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,Z6136,Z2261,Z2261⟩,⟨Z3579,(R (R Z6997 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z779 u14 14),(R Z5222 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,(R Z5655 u100 100),Z1712,Z1712⟩,⟨Z2488,Z6368,Z2488,Z2488⟩,⟨Z3789,(R (R Z7358 u28 28) u108 108),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5256 u100 100) u124 124),Z859,Z859⟩,⟨Z1770,(R Z5680 u100 100),Z1770,Z1770⟩,⟨Z2633,Z6424,Z2633,Z2633⟩⟩,⟨⟨Z247,(R Z4371 u93 93),(R Z7772 u108 108),Z247⟩,⟨Z1088,(R Z5380 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5789,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6626,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4646 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5488 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,(R Z5990 u28 28),Z2180,Z2180⟩,⟨Z3422,Z6834,Z3422,Z3422⟩⟩,⟨⟨Z612,(R (R Z4845 u100 100) u117 117),Z612,Z612⟩,⟨Z1555,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1555,Z1555⟩,⟨(R u126 Z2382 126),Z6206,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3647,Z7099,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4014,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5286 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1825,Z1825⟩,⟨Z2836,Z6484,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4418 u93 93) u127 127),(R Z7843 u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z5403 u114 114) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5812 u117 117) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z6676 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4702 u115 115) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z5514 u93 93),Z1339,Z1339⟩,⟨Z2228,Z6026,Z2228,Z2228⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4874 u124 124),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1604 u127 127),(R Z5607 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2413,Z6268,Z2413,Z2413⟩,⟨Z3694,Z7162,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4238 u117 117),(R Z7629 u108 108),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5312 u124 124) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1894,(R Z5736 u124 124),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4477 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R (R Z5429 u93 93) u124 124),Z1177,Z1177⟩,⟨(R u120 Z2070 120),(R (R Z5839 u114 114) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3322,(R Z6733 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z4783 u127 127),Z519,Z519⟩,⟨Z1384,(R Z5532 u93 93),Z1384,Z1384⟩,⟨Z2249,(R Z6086 u108 108),Z2249,Z2249⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4899 u117 117) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5632 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),(R Z6328 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3750,(R Z7252 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z156,(R Z4307 u124 124),(R Z7735 u28 28),Z156⟩,⟨Z1038,(R Z5351 u127 127),Z1038,Z1038⟩,⟨(R u54 Z1934 54),(R Z5766 u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2957 121),Z6580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4563,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5453 u100 100) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2119 121),Z5954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R (R Z6783 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z555,(R (R Z4822 u93 93) u117 117),Z555,Z555⟩,⟨(R Z1443 u124 124),(R (R Z5558 u93 93) u127 127),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2308,Z6148,Z2308,Z2308⟩,⟨Z3609,Z7041,Z3609,Z3609⟩⟩,⟨⟨Z811,(R (R Z5229 u93 93) u114 114),Z811,Z811⟩,⟨Z1726,(R (R Z5661 u100 100) u124 124),Z1726,Z1726⟩,⟨(R Z2504 u80 80),Z6380,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3824,(R Z7418 u80 80),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R (R Z7440 u80 80) u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z5238,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R (R Z5666 u100 100) u114 114),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z166 u20 20),Z4328,(R Z7743 u28 28),(R Z166 u20 20)⟩,⟨Z1049,(R (R Z5357 u100 100) u114 114),Z1049,Z1049⟩,⟨Z1954,(R Z5773 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4594,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5463 u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2131,Z5964,Z2131,Z2131⟩,⟨Z3382,(R (R Z6789 u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z574,Z4830,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5565 u93 93) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6172,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3616,Z7052,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3895,(R Z7518 u108 108),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5270,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,(R (R Z5687 u100 100) u114 114),Z1790,Z1790⟩,⟨(R u54 Z2726 54),Z6440,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4392 u93 93),(R Z7799 u108 108),(R u78 Z287 78)⟩,⟨Z1114,(R Z5386 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5795 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6638 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4658 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5497 u114 114) u124 124),Z1288,Z1288⟩,⟨(R Z2188 u108 108),Z6000,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3430,(R Z6842 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z623 u14 14),(R Z4857 u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1566,(R Z5590 u100 100),Z1566,Z1566⟩,⟨(R u126 Z2391 126),(R Z6220 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3656,Z7120,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u115 115),(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z5292 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,(R Z5716 u127 127),Z1836,Z1836⟩,⟨Z2842,Z6502,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),Z4437,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5413 u117 117) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5821 u124 124),Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6698 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4720 u117 117) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1361,(R (R Z5520 u93 93) u127 127),Z1361,Z1361⟩,⟨(R Z2237 u108 108),Z6048,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3501,Z6866,Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z4883 u114 114),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5613 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6292,Z2425,Z2425⟩,⟨Z3712,(R (R Z7192 u28 28) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u124 124),(R Z7689 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5332 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1918 u117 117),(R (R Z5743 u115 115) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6548 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R Z4486 u100 100),Z334,Z334⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5437 u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2083,(R (R Z5848 u117 117) u124 124),Z2083,Z2083⟩,⟨Z3333,(R Z6744 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z540,(R Z4795 u117 117),Z540,Z540⟩,⟨Z1391,(R (R Z5538 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2254,(R Z6112 u80 80),Z2254,Z2254⟩,⟨Z3566,(R (R Z6942 u80 80) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R Z5207 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z6348 u80 80),Z2463,Z2463⟩,⟨Z3760,(R Z7268 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R Z7461 u80 80),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z5246 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5672 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z6410 u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5363,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1963,(R (R Z5778 u114 114) u127 127),Z1963,Z1963⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5471 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z593 u80 80),(R Z4837 u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u126 Z1541 126),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6188,Z2336,Z2336⟩,⟨Z3633,(R Z7076 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3939,(R Z7557 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z5277,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5692 u100 100) u127 127),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6456 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4402 u93 93) u115 115),(R Z7814 u108 108),(R u78 Z291 78)⟩,⟨(R Z1127 u118 118),(R Z5391 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),(R Z5800 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6652,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z456,(R (R Z4675 u114 114) u115 115),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5504 u117 117) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨Z3446,Z6849,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),(R Z4863 u115 115),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1577,(R (R Z5597 u100 100) u127 127),Z1577,Z1577⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3666,Z7145,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),Z7612,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5299 u114 114) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,(R Z5721 u117 117),Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z6514,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4455 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R (R Z5827 u114 114) u127 127),Z2052,Z2052⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6716 u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z496,Z4774,Z496,Z496⟩,⟨Z1370,(R (R Z5524 u93 93) u100 100),Z1370,Z1370⟩,⟨Z2241,(R Z6062 u28 28),Z2241,Z2241⟩,⟨Z3519,(R Z6878 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4889 u114 114) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u80 80),(R Z5620 u115 115),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2434,(R Z6308 u80 80),Z2434,Z2434⟩,⟨Z3722,(R Z7211 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4278,Z7712,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5336 u93 93) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1922 u117 117),Z5754,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2949 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4529 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5444 u100 100),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2093 57),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R Z6754 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4803,Z545,Z545⟩,⟨Z1423,(R (R Z5545 u93 93) u114 114),Z1423,Z1423⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨Z3574,Z6985,Z3574,Z3574⟩⟩,⟨⟨Z776,(R Z5216 u114 114),Z776,Z776⟩,⟨(R u65 Z1701 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2479 u64 64),Z6360,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3780,(R Z7283 u108 108),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R Z7469 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5251 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5676 u100 100) u117 117),Z1765,Z1765⟩,⟨Z2629,Z6418,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4362 u124 124),(R (R Z7763 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),Z5375,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1975 u118 118),(R (R Z5784 u117 117) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),(R Z6616 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4633 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R Z5480 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5984,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,(R Z6814 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4842 u100 100),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2346,Z6200,Z2346,Z2346⟩,⟨Z3642,Z7095,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,Z7581,(R u65 Z30 65)⟩,⟨Z917,(R Z5281 u117 117),Z917,Z917⟩,⟨Z1820,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1820,Z1820⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6472,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4414 u93 93) u124 124),(R Z7829 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5399 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5806 u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),Z6664,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4688 u114 114) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,(R Z5510 u93 93),Z1336,Z1336⟩,⟨Z2213,(R Z6016 u108 108),Z2213,Z2213⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z695 78),Z4869,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5602 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2407,(R Z6256 u28 28),Z2407,Z2407⟩,⟨Z3690,Z7153,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4226,(R Z7619 u108 108),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5306 u115 115) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1885,(R Z5731 u127 127),Z1885,Z1885⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6522,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4466 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5425 u93 93) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u56 56),(R (R Z5834 u117 117) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4778 u114 114),Z514,Z514⟩,⟨Z1375,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1375,Z1375⟩,⟨Z2246,Z6076,Z2246,Z2246⟩,⟨Z3525,Z6889,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4894 u115 115) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u80 80),(R Z5627 u115 115),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2449,(R Z6318 u80 80),Z2449,Z2449⟩,⟨Z3732,Z7241,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4298 u117 117),(R Z7723 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z5346 u114 114),Z1025,Z1025⟩,⟨(R u54 Z1927 54),(R Z5760 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2954 121),Z6570,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4554,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5448 u100 100) u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2112 121),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R Z6760 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z550,(R Z4818 u93 93),Z550,Z550⟩,⟨(R u84 Z1431 84),(R (R Z5553 u93 93) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2262,Z6138,Z2262,Z2262⟩,⟨Z3589,Z7002,Z3589,Z3589⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5223 u93 93) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1714,(R Z5656 u100 100),Z1714,Z1714⟩,⟨(R Z2501 u108 108),Z6370,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3818,(R Z7404 u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7494,(R u1 Z18 1)⟩,⟨Z864,(R (R Z5257 u100 100) u127 127),Z864,Z864⟩,⟨Z1771,(R (R Z5681 u100 100) u114 114),Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z6428,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4372 u93 93),Z7777,(R Z268 u14 14)⟩,⟨(R u54 Z1089 54),Z5382,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1984 7),(R Z5790 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6628,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4648 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5490 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u108 108),(R Z5992 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3424,(R Z6835 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z615,(R (R Z4847 u100 100) u124 124),Z615,Z615⟩,⟨Z1557,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1557,Z1557⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6208,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3649,Z7101,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5287 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1827,Z1827⟩,⟨Z2837,Z6492,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4420 u93 93) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1143 7),(R (R Z5404 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5816 u124 124) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z6680,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4706 u115 115) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1340,(R (R Z5515 u93 93) u114 114),Z1340,Z1340⟩,⟨Z2232,Z6028,Z2232,Z2232⟩,⟨Z3491,Z6862,Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4875 u127 127),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5608,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2415,Z6272,Z2415,Z2415⟩,⟨Z3696,(R Z7163 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4239 u117 117),(R Z7643 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5315 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1895,(R (R Z5738 u114 114) u115 115),Z1895,Z1895⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6536 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5430 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2071,(R (R Z5841 u114 114) u124 124),Z2071,Z2071⟩,⟨Z3324,(R Z6738 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z526,(R Z4787 u100 100),Z526,Z526⟩,⟨Z1386,(R Z5534 u93 93),Z1386,Z1386⟩,⟨Z2250,Z6090,Z2250,Z2250⟩,⟨Z3548,Z6910,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4900 u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5634 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u127 127),(R Z6332 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3752,(R (R Z7253 u28 28) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4308 u124 124),(R Z7736 u28 28),(R Z162 u20 20)⟩,⟨Z1041,(R Z5353 u100 100),Z1041,Z1041⟩,⟨Z1937,(R Z5767 u127 127),Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4565 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5455,Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z5956,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,(R Z6785 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z557,(R (R Z4825 u93 93) u127 127),Z557,Z557⟩,⟨Z1458,(R Z5559 u93 93),Z1458,Z1458⟩,⟨Z2310,Z6152,Z2310,Z2310⟩,⟨Z3610,(R Z7043 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5230 u93 93) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R (R Z5662 u100 100) u127 127),Z1729,Z1729⟩,⟨(R (R Z2505 u80 80) u108 108),Z6382,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3830,(R (R Z7419 u80 80) u108 108),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R (R Z7446 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z5239,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R (R Z5668 u100 100) u117 117),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6400,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u84 Z184 84),Z4332,(R (R Z7744 u28 28) u108 108),(R u84 Z184 84)⟩,⟨(R Z1072 u117 117),(R (R Z5359 u100 100) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1955,(R (R Z5774 u114 114) u115 115),Z1955,Z1955⟩,⟨(R u121 Z2964 121),Z6602,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,Z4595,Z387,Z387⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5466,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨Z3384,Z6799,Z3384,Z3384⟩⟩,⟨⟨Z575,(R Z4832 u114 114),Z575,Z575⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5566 u93 93) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2323,(R Z6176 u80 80),Z2323,Z2323⟩,⟨Z3618,(R Z7070 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,(R (R Z7527 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5271 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R Z5688 u100 100) u115 115),Z1791,Z1791⟩,⟨(R u54 Z2729 54),Z6448,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4394 u93 93),Z7800,(R u78 Z288 78)⟩,⟨Z1119,(R Z5388 u124 124),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z5796 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6640 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4666 u124 124),Z440,Z440⟩,⟨Z1296,(R (R Z5498 u114 114) u127 127),Z1296,Z1296⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨Z3441,(R Z6843 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z625,Z4859,Z625,Z625⟩,⟨Z1571,(R Z5591 u100 100),Z1571,Z1571⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6224,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3658,Z7122,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u124 124),(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R Z969 u115 115),(R Z5294 u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1839 u52 52),Z5717,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2843,Z6506,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),Z4444,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,(R Z5822 u127 127),Z2035,Z2035⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6700 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4730 u124 124) u127 127),Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R Z5521 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u108 108),Z6052,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3503,(R Z6870 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z4885 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5615 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2426,(R Z6296 u80 80),Z2426,Z2426⟩,⟨Z3713,(R Z7195 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4249 u127 127),(R (R Z7693 u28 28) u108 108),Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5333 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1919,(R (R Z5748 u117 117) u124 124),Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6550 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4490 u100 100) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5439 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5852 u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z6749 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z541,(R Z4797 u124 124),Z541,Z541⟩,⟨Z1392,(R (R Z5541 u93 93) u127 127),Z1392,Z1392⟩,⟨Z2255,Z6114,Z2255,Z2255⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z754 u80 80),(R Z5208 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5642 u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6352,Z2472,Z2472⟩,⟨Z3762,Z7273,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R Z7463 u80 80),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z5248 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5673 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u54 Z2579 54),(R Z6412 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4348 u114 114),(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5365,Z1076,Z1076⟩,⟨Z1965,(R (R Z5779 u115 115) u117 117),Z1965,Z1965⟩,⟨(R u57 Z3019 57),Z6610,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4624,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),Z5473,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5976,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z6810,Z3390,Z3390⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4839 u100 100),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨Z3635,(R (R Z7078 u80 80) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,(R Z7561 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z5278,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R (R Z5694 u100 100) u114 114) u117 117),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6460,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4405 u93 93) u117 117),(R Z7823 u108 108),(R u78 Z293 78)⟩,⟨(R Z1128 u118 118),(R Z5393 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5802 u114 114) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),Z6656,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z460,(R (R Z4685 u114 114) u124 124),Z460,Z460⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5505 u117 117) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨Z3447,Z6851,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z683 78),(R Z4864 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1578,Z5598,Z1578,Z1578⟩,⟨Z2403,Z6244,Z2403,Z2403⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4218,Z7613,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5301 u114 114) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1873,(R Z5726 u114 114),Z1873,Z1873⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6516,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4456 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5420 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),(R (R Z5828 u115 115) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3306 126),(R Z6721 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,Z4775,Z499,Z499⟩,⟨Z1372,(R (R Z5525 u93 93) u100 100),Z1372,Z1372⟩,⟨Z2243,(R Z6064 u28 28),Z2243,Z2243⟩,⟨Z3521,(R Z6880 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4890 u114 114) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z5621 u117 117),Z1654,Z1654⟩,⟨Z2438,(R (R Z6312 u28 28) u80 80),Z2438,Z2438⟩,⟨Z3725,(R Z7217 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4286,Z7713,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5340 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1923 u117 117),(R Z5755 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6560 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4537 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5445 u100 100),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z6756,Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z4807 u114 114),Z546,Z546⟩,⟨(R u84 Z1425 84),(R (R Z5550 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2259,Z6128,Z2259,Z2259⟩,⟨Z3575,(R Z6988 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z777,(R Z5218 u117 117),Z777,Z777⟩,⟨(R u65 Z1703 65),(R (R Z5652 u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3784,Z7313,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7470 u80 80) u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5252 u100 100) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R (R Z5678 u100 100) u124 124),Z1767,Z1767⟩,⟨Z2630,Z6420,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4364 u124 124),(R (R Z7765 u28 28) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5376 u114 114),Z1082,Z1082⟩,⟨(R Z1976 u118 118),(R (R Z5785 u117 117) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),Z6618,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4636 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z5484 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5986,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,Z6831,Z3417,Z3417⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4843 u100 100) u114 114),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1553,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6202,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u100 100),(R Z7584 u108 108),(R u65 Z31 65)⟩,⟨Z928,(R Z5283 u124 124),Z928,Z928⟩,⟨Z1822,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6476,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4415 u93 93) u124 124),(R Z7837 u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5401 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5807 u115 115) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z6672,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4693 u115 115) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1337,(R Z5511 u93 93),Z1337,Z1337⟩,⟨Z2214,Z6018,Z2214,Z2214⟩,⟨Z3472,Z6858,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z696 78),(R Z4870 u114 114),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5603 u115 115),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2409,Z6260,Z2409,Z2409⟩,⟨Z3691,(R Z7154 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4229 u114 114),(R Z7623 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z5308 u117 117) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R Z5732 u114 114),Z1888,Z1888⟩,⟨(R u120 Z2914 120),Z6524,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4467 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5426 u93 93) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R (R Z5837 u124 124) u127 127),Z2058,Z2058⟩,⟨Z3320,(R Z6727 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z515,(R Z4780 u117 117),Z515,Z515⟩,⟨Z1377,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1377,Z1377⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨Z3545,Z6893,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4896 u115 115) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u80 80),(R Z5628 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2450 u127 127),(R Z6320 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3733,(R Z7244 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4300 u117 117),(R Z7727 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R Z5347 u115 115),Z1027,Z1027⟩,⟨Z1928,Z5761,Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6572,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4561,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R (R Z5450 u100 100) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z6761,Z3359,Z3359⟩⟩,⟨⟨Z551,(R Z4819 u93 93),Z551,Z551⟩,⟨(R u84 Z1434 84),(R (R Z5554 u93 93) u115 115),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2264,Z6142,Z2264,Z2264⟩,⟨Z3591,(R Z7005 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z782 u14 14),(R Z5227 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1723,(R (R Z5657 u100 100) u114 114),Z1723,Z1723⟩,⟨(R (R Z2502 u80 80) u108 108),Z6372,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3821,(R (R Z7413 u28 28) u80 80),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R Z7497 u108 108),(R u65 Z19 65)⟩,⟨Z873,(R Z5262 u114 114),Z873,Z873⟩,⟨Z1773,(R (R Z5683 u100 100) u117 117),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z6432,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4384 u93 93),(R Z7778 u108 108),(R Z269 u14 14)⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5791 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4650 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5492 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u108 108),Z5994,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3425,(R Z6839 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z618,(R (R Z4848 u100 100) u127 127),Z618,Z618⟩,⟨Z1558,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3651,Z7106,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z4022,(R Z7591 u28 28),Z35⟩,⟨(R Z942 u20 20),(R Z5288 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,(R Z5711 u114 114),Z1829,Z1829⟩,⟨Z2838,(R Z6494 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4421 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5817 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3209 126),Z6688,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z482,(R (R Z4707 u115 115) u127 127),Z482,Z482⟩,⟨Z1341,(R (R Z5516 u93 93) u115 115),Z1341,Z1341⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨Z3495,Z6863,Z3495,Z3495⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4876,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨Z2418,Z6276,Z2418,Z2418⟩,⟨Z3707,(R Z7167 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u117 117),(R Z7644 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5321 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,(R (R Z5739 u114 114) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6538 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4479 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z5431 u100 100),Z1184,Z1184⟩,⟨(R u120 Z2072 120),(R (R Z5842 u114 114) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩,⟨⟨Z529,Z4789,Z529,Z529⟩,⟨Z1388,(R Z5535 u93 93),Z1388,Z1388⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨Z3550,(R Z6913 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4903 u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5636 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R (R Z6334 u80 80) u108 108),Z2454,Z2454⟩,⟨Z3754,Z7258,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z163,(R Z4316 u93 93),(R (R Z7737 u28 28) u108 108),Z163⟩,⟨Z1044,(R Z5354 u100 100),Z1044,Z1044⟩,⟨(R u54 Z1940 54),(R Z5768 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2960 121),(R Z6586 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4582 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1223 120),Z5456,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,(R Z6786 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z559,(R Z4826 u100 100),Z559,Z559⟩,⟨Z1461,(R (R Z5560 u93 93) u114 114),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6154 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5231 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R Z5663 u100 100),Z1734,Z1734⟩,⟨(R (R Z2506 u80 80) u108 108),Z6384,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3833,(R (R Z7430 u80 80) u108 108),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7448 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R Z5241 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5670 u100 100) u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2522 57),Z6404,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z189 u100 100),Z4340,(R Z7747 u28 28),(R Z189 u100 100)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5361 u100 100) u124 124),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1957,(R (R Z5775 u114 114) u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6604,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5467 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2140,(R Z5970 u80 80),Z2140,Z2140⟩,⟨Z3385,Z6801,Z3385,Z3385⟩⟩,⟨⟨Z580,(R Z4833 u115 115),Z580,Z580⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5570 u93 93) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z6180,Z2332,Z2332⟩,⟨Z3619,(R (R Z7072 u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3923,Z7547,(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z5273 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u100 100),(R (R Z5689 u100 100) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2735,Z6452,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4396 u93 93),(R Z7808 u108 108),Z289⟩,⟨(R Z1124 u118 118),(R Z5389 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5797 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6642,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z443,(R Z4670 u127 127),Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5499 u115 115) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨Z3443,(R (R Z6844 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z629 78),Z4861,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1572,(R (R Z5592 u100 100) u114 114),Z1572,Z1572⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6232,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3661,Z7127,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u127 127),Z7605,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5296 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1842 u52 52),(R Z5719 u114 114),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2848 u56 56),Z6508,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4448 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5417 u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R (R Z5824 u114 114) u117 117),Z2041,Z2041⟩,⟨(R (R Z3234 u61 61) u64 64),Z6708,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z490,(R Z4770 u93 93),Z490,Z490⟩,⟨(R Z1364 u28 28),(R (R Z5522 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u108 108),Z6056,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3505,(R Z6874 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4887 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R Z5616 u127 127),Z1633,Z1633⟩,⟨Z2427,(R Z6300 u80 80),Z2427,Z2427⟩,⟨Z3715,(R (R Z7198 u80 80) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4260 u93 93),Z7705,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5334 u93 93) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),(R (R Z5749 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6552 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4497 u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R Z5441 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,Z6750,Z3339,Z3339⟩⟩,⟨⟨Z543,(R Z4798 u127 127),Z543,Z543⟩,⟨Z1393,(R Z5543 u93 93),Z1393,Z1393⟩,⟨Z2256,Z6116,Z2256,Z2256⟩,⟨Z3570,Z6964,Z3570,Z3570⟩⟩,⟨⟨Z768,Z5209,Z768,Z768⟩,⟨(R u65 Z1698 65),(R (R Z5643 u115 115) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6356,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3763,(R Z7274 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R (R Z7464 u80 80) u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5249 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u114 114),(R (R Z5674 u100 100) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6414,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4350 u115 115),(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5367 u114 114),Z1077,Z1077⟩,⟨(R Z1971 u118 118),(R (R Z5781 u115 115) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z6612,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4630 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R Z5475 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5978,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3412,Z6811,Z3412,Z3412⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4840 u100 100),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u126 Z1544 126),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2344,(R Z6194 u28 28),Z2344,Z2344⟩,⟨Z3637,(R Z7081 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3967 u124 124),(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨Z907,(R Z5279 u114 114),Z907,Z907⟩,⟨(R Z1817 u115 115),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6464,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z296,(R (R Z4407 u93 93) u117 117),Z7824,Z296⟩,⟨Z1129,(R Z5396 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5803 u114 114) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3198 126),(R Z6658 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4686 u114 114) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R (R Z5508 u124 124) u127 127),Z1317,Z1317⟩,⟨Z2210,Z6012,Z2210,Z2210⟩,⟨Z3469,(R Z6852 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z684 78),(R Z4866 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1579,Z5599,Z1579,Z1579⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3670,(R Z7148 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4221,(R Z7614 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R Z5302 u114 114) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,(R Z5728 u117 117),Z1876,Z1876⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6518 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4462 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5422 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),(R (R Z5831 u115 115) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3317,Z6723,Z3317,Z3317⟩⟩,⟨⟨Z503,Z4776,Z503,Z503⟩,⟨Z1373,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1373,Z1373⟩,⟨Z2244,Z6068,Z2244,Z2244⟩,⟨Z3522,Z6882,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4892 u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u80 80),Z5625,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2440,(R Z6314 u80 80),Z2440,Z2440⟩,⟨Z3727,(R Z7223 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4289 u114 114),(R Z7714 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5342,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R Z5757 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z6566 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4547 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R Z5446 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z4809 u117 117),Z547,Z547⟩,⟨Z1426,(R Z5551 u93 93),Z1426,Z1426⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3577,(R Z6992 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z778,(R Z5221 u127 127),Z778,Z778⟩,⟨(R u65 Z1704 65),(R Z5653 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,(R Z6364 u28 28),Z2482,Z2482⟩,⟨Z3786,(R Z7322 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R (R Z7479 u80 80) u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5254 u100 100) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,(R (R Z5679 u100 100) u127 127),Z1768,Z1768⟩,⟨Z2632,Z6422,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4369 u93 93),Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5378 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1977,(R (R Z5788 u124 124) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6620,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R Z5487 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,Z5988,Z2171,Z2171⟩,⟨Z3420,Z6832,Z3420,Z3420⟩⟩,⟨⟨Z599,(R (R Z4844 u100 100) u115 115),Z599,Z599⟩,⟨Z1554,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3645,(R Z7097 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4010,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨Z932,(R Z5284 u127 127),Z932,Z932⟩,⟨Z1823,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1823,Z1823⟩,⟨Z2825,(R Z6480 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4416 u93 93) u124 124),(R Z7839 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5402 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R Z5810 u115 115) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R Z6674 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z476,(R (R Z4695 u115 115) u117 117),Z476,Z476⟩,⟨Z1338,(R Z5513 u93 93),Z1338,Z1338⟩,⟨Z2226,Z6020,Z2226,Z2226⟩,⟨Z3475,(R Z6859 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4872 u117 117),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5604 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2411,Z6264,Z2411,Z2411⟩,⟨Z3692,Z7155,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4237 u117 117),(R Z7627 u108 108),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5309 u117 117) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1893,(R Z5734 u117 117),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6532,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4473 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2064 120),(R (R Z5838 u114 114) u115 115),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3321,Z6731,Z3321,Z3321⟩⟩,⟨⟨Z518,(R Z4782 u124 124),Z518,Z518⟩,⟨Z1379,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1379,Z1379⟩,⟨Z2248,Z6084,Z2248,Z2248⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4897 u115 115) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5631 u127 127),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R Z6324 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4306 u124 124),(R Z7729 u108 108),Z141⟩,⟨Z1032,(R Z5348 u117 117),Z1032,Z1032⟩,⟨Z1931,(R Z5764 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6576,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4562,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),(R (R Z5452 u100 100) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2117 121),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z6775 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z553,(R (R Z4820 u93 93) u114 114),Z553,Z553⟩,⟨(R u84 Z1437 84),(R (R Z5555 u93 93) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨Z3593,(R Z7031 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z783,(R Z5228 u93 93),Z783,Z783⟩,⟨Z1724,(R (R Z5659 u100 100) u117 117),Z1724,Z1724⟩,⟨(R (R Z2503 u80 80) u108 108),Z6376,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3823,(R Z7416 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7505,(R u65 Z20 65)⟩,⟨Z882,(R Z5264 u117 117),Z882,Z882⟩,⟨Z1787,(R (R Z5685 u100 100) u124 124),Z1787,Z1787⟩,⟨(R u54 Z2722 54),(R Z6434 u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z270,(R Z4388 u93 93),(R Z7787 u108 108),Z270⟩,⟨Z1105,(R Z5384 u114 114),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z5792 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6634,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4652 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5494 u114 114) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z5996,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3427,(R Z6840 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z620 u14 14),Z4849,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1560,(R Z5588 u100 100),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3653,Z7107,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4025 u114 114),(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨Z943,(R Z5290 u124 124),Z943,Z943⟩,⟨Z1831,(R Z5713 u117 117),Z1831,Z1831⟩,⟨Z2839,(R Z6496 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R Z4424 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5407 u114 114) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5818 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6690 u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4716 u117 117) u124 124),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1355,(R (R Z5517 u93 93) u117 117),Z1355,Z1355⟩,⟨Z2234,Z6040,Z2234,Z2234⟩,⟨Z3498,Z6864,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z703 78),(R Z4879 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1614,(R Z5611 u114 114),Z1614,Z1614⟩,⟨Z2420,(R Z6280 u108 108),Z2420,Z2420⟩,⟨Z3708,Z7181,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4246 u124 124),(R (R Z7648 u28 28) u108 108),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5323 u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1899,(R (R Z5741 u114 114) u124 124),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z6542 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4483 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,Z5434,Z1196,Z1196⟩,⟨(R u120 Z2076 120),(R (R Z5845 u115 115) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3326,Z6741,Z3326,Z3326⟩⟩,⟨⟨Z535,Z4792,Z535,Z535⟩,⟨Z1389,(R (R Z5536 u93 93) u114 114),Z1389,Z1389⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨Z3563,(R Z6939 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R Z5202 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R (R Z5638 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R (R Z6336 u80 80) u108 108),Z2459,Z2459⟩,⟨Z3756,(R Z7261 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4319,(R Z7740 u28 28),(R Z164 u20 20)⟩,⟨Z1046,(R Z5355 u100 100),Z1046,Z1046⟩,⟨Z1951,(R Z5769 u115 115),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z6588 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4584 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),(R Z5458 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z6787 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z561,Z4827,Z561,Z561⟩,⟨Z1464,(R (R Z5561 u93 93) u115 115),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6160,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5234 u93 93) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1735,(R Z5664 u100 100),Z1735,Z1735⟩,⟨Z2507,(R Z6386 u108 108),Z2507,Z2507⟩,⟨Z3835,(R (R Z7434 u28 28) u80 80),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43101 ok43101)
