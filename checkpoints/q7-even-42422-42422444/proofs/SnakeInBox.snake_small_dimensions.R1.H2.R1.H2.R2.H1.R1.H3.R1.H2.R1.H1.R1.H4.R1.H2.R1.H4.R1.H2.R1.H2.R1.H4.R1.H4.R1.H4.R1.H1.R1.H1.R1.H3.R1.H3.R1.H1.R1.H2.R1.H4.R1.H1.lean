import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s31398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001419) (lf 57349) (lf 57349)) (node (lf 828759099600830600) (lf 14631206964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852101) (lf 15301689444) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153058410315284664) (lf 134704133767248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731789) (lf 8412553050711841521688) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 1008923976489680950) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 1035953265735155812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7010555462912068419604) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 9150666008041444212760) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184565) (lf 1080983769819512890) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603336999258325028) (lf 1130494776001740822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 12752191550) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 8855401020266358947884) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 1080969471202246720) (lf 141300197744817) (lf 141300197744817)) (node (lf 202317723467824) (lf 134701315194918) (lf 202317723467824) (lf 202317723467824)) (lf 3219847))) (node (node (node (lf 1597587) (lf 1080981565829988363) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 1026943872423198772) (lf 11544125602) (lf 11544125602)) (node (lf 1663170) (lf 1144034166481862742) (lf 1663170) (lf 1663170)) (node (lf 1153058959936815292) (lf 7010438362724686807048) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013707411) (lf 9371810764144247308312) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1117015865104990262) (lf 12550856883) (lf 12550856883)) (node (lf 5973286937) (lf 1130480481410842632) (lf 5973286937) (lf 5973286937)) (node (lf 3178785) (lf 104463671476246) (lf 3178785) (lf 3178785))) (node (node (lf 1532059) (lf 7896026213243641315372) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 9150666026733141884986) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13208400238163494748198) (lf 1130494776270176282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178833) (lf 7674737355146901635140) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 8855464070661142249516) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 1008923977697640520) (lf 14161584323) (lf 14161584323)) (node (lf 679987) (lf 138001058758704) (lf 679987) (lf 679987)) (lf 83569997447179))) (node (node (node (lf 13221601413) (lf 7084324427007554584600) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 8486340043499488362550) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 9372062999808240975958) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17249018081) (lf 108860778528776) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516071190661) (lf 136349643374616) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 7379562422871689527354) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862875) (lf 1130512367248523272) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 130852622024736) (lf 3244331) (lf 3244331))) (node (node (lf 103364831690900) (lf 9150422824656682041388) (lf 103364831690900) (lf 103364831690900)) (node (lf 35738356244535) (lf 12885770304) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545428901930) (lf 1130496975696117792) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391845) (lf 15972810840) (lf 3391845) (lf 3391845))) (node (node (lf 15369347237) (lf 100067638165556) (lf 15369347237) (lf 15369347237)) (node (lf 125357748953282) (lf 9150611991234194735176) (lf 125357748953282) (lf 125357748953282)) (node (lf 1728691) (lf 138003608961118) (lf 1728691) (lf 1728691)) (lf 1080962874132037643))) (node (node (node (lf 109961364447364) (lf 9371756720948718764056) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 136354072559722) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7305676342096147333132) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 123155503726616) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 14631256122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 1130507969470382092) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 12349423658) (lf 3506485) (lf 3506485))) (node (node (lf 35736342700049) (lf 8486403088396713525292) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117047) (lf 1080983770222166080) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076833871) (lf 1130500274499485732) (lf 61030076833871) (lf 61030076833871)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 105565196386356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497987) (lf 136353804124246) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114800375) (lf 134703328460868) (lf 17114800375) (lf 17114800375)) (lf 119859250151435)))) (node (node (node (node (lf 548869) (lf 1835019) (lf 548869) (lf 548869)) (node (lf 101166882275464) (lf 12080463924) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912455614661) (lf 15435907174) (lf 114912455614661) (lf 114912455614661)) (node (lf 2089211) (lf 1130534362313244752) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 9150422813661565763608) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 9150548930943806783542) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 1144039658134257764) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178773) (lf 7231979442191768993812) (lf 3178773) (lf 3178773))) (node (node (lf 6789122479188201341064) (lf 7084360466799689891884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 123157785428026) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522881) (lf 13557497930) (lf 3522881) (lf 3522881))) (node (node (lf 3422871587) (lf 1026940573351444524) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545760) (lf 9372026958916594040896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507191877809) (lf 1130534359494672422) (lf 132507191877809) (lf 132507191877809)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 15033253899) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1035926877456089140) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1117015867252473942) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 7453250292487068925960) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 8486403077401597247512) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1130488177992351752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 130851950936086) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 819749697295401004) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 7896107289032050409536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805726941351) (lf 1130507970409906202) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 936856480538820676) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275589) (lf 8855473077860397006892) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 9371909869724328706120) (lf 15235342531) (lf 15235342531)) (node (lf 2007267) (lf 1103496269726875696) (lf 2007267) (lf 2007267)) (lf 810742494416699403))) (node (node (node (lf 7231862348606289805445) (lf 1008900884731887640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 9371783759039157452854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15034097864) (lf 131956429504624) (lf 15034097864) (lf 15034097864)) (node (lf 17248821441) (lf 130851011411976) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238247673875) (lf 8412679151501408124952) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 1008911882130030650) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603743) (lf 134699301928968) (lf 17114603743) (lf 17114603743)) (node (lf 3391789) (lf 855774095059959844) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 7896071249239915102252) (lf 1319067) (lf 1319067)) (node (lf 69823350956087) (lf 981902379396546624) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177901) (lf 1130511269347491872) (lf 16175177901) (lf 16175177901)) (lf 3539301)) (node (node (lf 99517413499013) (lf 819754095341912116) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357547602052) (lf 9371981927318366765128) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007221) (lf 1130511271360757822) (lf 2007221) (lf 2007221)) (lf 12214255627))) (node (node (node (lf 614411) (lf 100065759117336) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 9150485880549023481910) (lf 62126769446959) (lf 62126769446959)) (node (lf 680005) (lf 1144050659424714872) (lf 680005) (lf 680005)) (node (lf 3178761) (lf 96766418878476) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 8486529178191163850776) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 12483117114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 882798991359115306) (lf 3424567) (lf 3424567))) (node (node (lf 1297071879269580816) (lf 117659287601196) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 17114325179) (lf 123158188081216) (lf 17114325179) (lf 17114325179)) (node (lf 69826438291535) (lf 1130512369127571492) (lf 69826438291535) (lf 69826438291535)) (lf 3391859)) (node (node (lf 127005875298467) (lf 8412580087702768582708) (lf 127005875298467) (lf 127005875298467)) (node (lf 117661167575234) (lf 15436824678) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114783975) (lf 1130514570432561222) (lf 17114783975) (lf 17114783975)) (lf 1080966172666970119)))) (node (node (node (node (lf 286739) (lf 16107044871) (lf 286739) (lf 286739)) (node (lf 58827026571307) (lf 8412679166894570913844) (lf 58827026571307) (lf 58827026571307)) (node (lf 114362699792580) (lf 16107044970) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056429) (lf 16443490398) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 7896071238244798824472) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1035947773277290550) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 1117019159479009382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277079) (lf 7010483406417541988374) (lf 3277079) (lf 3277079))) (node (node (lf 828750302635278472) (lf 981883686356418604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576115755) (lf 8855464078357723643962) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820014244) (lf 134700241453078) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211591) (lf 15973417070) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1144034163663290412) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 15034024008) (lf 1597507) (lf 1597507)) (node (lf 1085498367919390896) (lf 1130512369530224682) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 1080989262411497483) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1144013269855191092) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 9371972927815693402198) (lf 5302214727) (lf 5302214727)) (node (lf 9445881521099734106302) (lf 101164197281800) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3556941843) (lf 9371846792941266337816) (lf 3556941843) (lf 3556941843)) (node (lf 169328347856916) (lf 9150620988537844842550) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331803290) (lf 1130494775062216712) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407))) (node (node (lf 10805797005) (lf 7084387488397454164012) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 8855337980866691924032) (lf 1548475) (lf 1548475)) (node (lf 1108016365720846502) (lf 1130517866014703642) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 936857580050448454) (lf 3424599) (lf 3424599))) (node (node (lf 11611185315) (lf 1116987273641803820) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 1026943873765376072) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 16845766704) (lf 2023651) (lf 2023651)) (lf 11543085067))) (node (node (node (lf 581639) (lf 9150359763266782461976) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 981890284097372214) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 125358956167268) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 8781325796003048243212) (lf 3195139) (lf 3195139))) (node (node (lf 10256632912558071889926) (lf 9150548914451132366872) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437260579116744491030) (lf 8855301948771138011194) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025113761) (lf 1130534357481406472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 101166210547750) (lf 3211569) (lf 3211569))) (node (node (lf 1269911) (lf 864785693569187884) (lf 1269911) (lf 1269911)) (node (lf 69823216705583) (lf 963875880487796800) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129856929895) (lf 134700912541728) (lf 62129856929895) (lf 62129856929895)) (lf 3359083)) (node (node (lf 8412526040113556504708) (lf 7379535397975390371892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9372026963314640552008) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147479) (lf 134702925807678) (lf 8121147479) (lf 8121147479)) (lf 1080963973643681799))) (node (node (node (lf 9887652990688889487364) (lf 8855256894083166552088) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446929) (lf 15033876534) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973254165) (lf 126458870448230) (lf 5973254165) (lf 5973254165)) (node (lf 3326217) (lf 8191246158425383026700) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 9371972893730832941080) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 981902378993893434) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 11409227818) (lf 3391803) (lf 3391803))) (node (node (lf 12953329817) (lf 126455380754476) (lf 12953329817) (lf 12953329817)) (node (lf 35738356162593) (lf 1026926275271098432) (lf 35738356162593) (lf 35738356162593)) (node (lf 16108085478) (lf 16845668388) (lf 16108085478) (lf 16108085478)) (lf 3375481)) (node (node (lf 11208532105) (lf 9371810779537410097204) (lf 11208532105) (lf 11208532105)) (node (lf 126458200121538) (lf 17047437438) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781943) (lf 16443293766) (lf 16577781943) (lf 16577781943)) (lf 963875879145439243)))) (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1035947773143072820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699776136) (lf 139654083887216) (lf 114362699776136) (lf 114362699776136)) (node (lf 2105533) (lf 16846274670) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 8486367048604578218008) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1144034164334379062) (lf 12282405043) (lf 12282405043)) (node (lf 5973401625) (lf 1117024657037197418) (lf 5973401625) (lf 5973401625)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395))) (node (node (lf 155032951603210) (lf 6863008545114027376684) (lf 155032951603210) (lf 155032951603210)) (node (lf 1414164371814563866) (lf 8855473085556978401338) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65428391780391) (lf 16845553686) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 114361960628286) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 1117015864433901612) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 131954818023496) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947)) (lf 10200743943))) (node (node (node (lf 11074084997) (lf 131948912394251) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 102266795671606) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1080981565830152278) (lf 7449731143) (lf 7449731143)) (node (lf 17249067249) (lf 882780299661443080) (lf 17249067249) (lf 17249067249))) (node (node (lf 10268876947) (lf 125354526933016) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 1144014369366818870) (lf 101716973740181) (lf 101716973740181)) (node (lf 192420910907470) (lf 1130507969201946632) (lf 192420910907470) (lf 192420910907470)) (node (lf 3309863) (lf 101165807894560) (lf 3309863) (lf 3309863))) (node (node (lf 10805747853) (lf 1008908582655574060) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 14631305280) (lf 12685058221) (lf 12685058221)) (node (lf 9076870067985174806694) (lf 16845586458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 13556711498) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 9372062976718496792620) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560517) (lf 1117015866312949832) (lf 6778560517) (lf 6778560517)) (node (lf 2056403) (lf 138001864130628) (lf 2056403) (lf 2056403)) (lf 12080021511))) (node (node (node (lf 9740205138888510980100) (lf 98966247473176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 864791191127326774) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 126458467795046) (lf 5839151123) (lf 5839151123)) (node (lf 3285391) (lf 90169349013516) (lf 3285391) (lf 3285391))) (node (node (lf 12282175639) (lf 119856968843288) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 1008916280176607290) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709957996704) (lf 1130493675819008012) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 11140792358) (lf 3375413) (lf 3375413))) (node (node (lf 1826967) (lf 109962706092076) (lf 1826967) (lf 1826967)) (node (lf 106115691405495) (lf 123159933616192) (lf 106115691405495) (lf 106115691405495)) (node (lf 69826572574823) (lf 16845635616) (lf 69826572574823) (lf 69826572574823)) (lf 3285391)) (node (node (lf 10846928735012479320070) (lf 837768493851426868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 125358687682646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800631) (lf 16845881406) (lf 8523800631) (lf 8523800631)) (lf 864793387331960843))) (node (node (node (lf 385035) (lf 102264782405656) (lf 385035) (lf 385035)) (node (lf 91882494649641645491191824) (lf 131953610063926) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 139653010145386) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 7010438369321756573716) (lf 3260685) (lf 3260685))) (node (node (lf 10330573011789929414664) (lf 9371981900930087698456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639129) (lf 9371909862027747311674) (lf 12416639129) (lf 12416639129)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 104465416306736) (lf 3244351) (lf 3244351))) (node (node (lf 15100813465) (lf 139649520484396) (lf 15100813465) (lf 15100813465)) (node (lf 175926222913568) (lf 1035933474525855808) (lf 175926222913568) (lf 175926222913568)) (node (lf 1974385) (lf 138001058676774) (lf 1974385) (lf 1974385)) (lf 3473785)) (node (node (lf 12416589989) (lf 8486403092794760036404) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 16107962480) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924214) (lf 1130525565817438282) (lf 25233924214) (lf 25233924214)) (lf 13422362631))))) (node (node (node (node (node (lf 90117) (lf 1785863) (lf 90117) (lf 90117)) (node (lf 101166882275492) (lf 15033860148) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120437257) (lf 131956697071716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153058410315284664) (lf 1130525566220091472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3288473613) (lf 8486340027006813945880) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 8412679167994082541622) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151174) (lf 8855473108646722584676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 855785094202769428) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 9372026936926361485336) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 1144034164602814522) (lf 12416622745) (lf 12416622745)) (node (lf 195719848296484) (lf 1130496975025029142) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408193) (lf 1071961177267748926) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 9150548925446248644652) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 1116998268758081600) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192107217) (lf 1130525563401519142) (lf 132507192107217) (lf 132507192107217)) (lf 3416479))) (node (node (node (lf 1597603) (lf 1144031961552699403) (lf 1597603) (lf 1597603)) (node (lf 12483657899) (lf 1117015864970772532) (lf 12483657899) (lf 12483657899)) (node (lf 1786059) (lf 1026943874704900182) (lf 1786059) (lf 1786059)) (node (lf 2089087) (lf 82472499068936) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 8120901657) (lf 1130484879457419272) (lf 8120901657) (lf 8120901657)) (node (lf 3211553) (lf 891795195497594902) (lf 3211553) (lf 3211553))) (node (node (lf 1794203) (lf 981884785868062764) (lf 1794203) (lf 1794203)) (node (lf 9224227824150620029082) (lf 9372026955618059157562) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526599) (lf 1130496975293464602) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 891820484265033796) (lf 3244369) (lf 3244369))) (node (node (lf 29140078338053) (lf 9150611975841031946284) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235326147) (lf 8412679177889687191624) (lf 15235326147) (lf 15235326147)) (node (lf 1666396739890462770) (lf 1130507971886301232) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080947480969019403))) (node (node (node (lf 11074183301) (lf 7379472332187444281368) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 837769593363054646) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540187664) (lf 125359359737956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018049) (lf 936823495189987336) (lf 17249018049) (lf 17249018049))) (node (node (lf 12147925125) (lf 139648178307096) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 105565599039546) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321435) (lf 1130514566271811592) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 828755800930730020) (lf 3260715) (lf 3260715))) (node (node (lf 103364831690892) (lf 9371783753541599313964) (lf 103364831690892) (lf 103364831690892)) (node (lf 35738356244527) (lf 131954281152576) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630361895557480490) (lf 1130500274231050272) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424613)) (node (node (lf 12148056197) (lf 7896026217641687826484) (lf 12148056197) (lf 12148056197)) (node (lf 109964384813188) (lf 9371972920119112007752) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224480056518695862450) (lf 2007224) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144013269854748683))) (node (node (node (lf 106507) (lf 6863008534118911098904) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1008916279908171830) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 139652607492202) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198226) (lf 1080987066072694808) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 15033909306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 16442818572) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 855777393594843178) (lf 3522869) (lf 3522869))) (node (node (lf 1297071879269580816) (lf 8855337969871575646252) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 17114341567) (lf 1144034165005467712) (lf 17114341567) (lf 17114341567)) (node (lf 61030076833839) (lf 138001058660388) (lf 61030076833839) (lf 61030076833839)) (lf 3482023)) (node (node (lf 12282290339) (lf 7896071253637961613364) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 139652339056726) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712130791) (lf 1130525565414785092) (lf 16712130791) (lf 16712130791)) (lf 1026922976333217803)))) (node (node (node (node (lf 286727) (lf 15301640203) (lf 286727) (lf 286727)) (node (lf 101166882259080) (lf 131953475846196) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514274869385) (lf 131956831289446) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056411) (lf 2007128) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 9371783742546483036184) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9371909859828724056118) (lf 3959857203) (lf 3959857203)) (node (lf 999917328870719638) (lf 9150666049822886068324) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195157) (lf 855765298966937620) (lf 3195157) (lf 3195157))) (node (node (lf 720660063086346376) (lf 7379508371979579588652) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 1080987068354396218) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 1130512368188047382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 114361558040656) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 1035947772606201900) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595480224) (lf 9372062987713613070400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419117745) (lf 1130500274902138922) (lf 141303419117745) (lf 141303419117745)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 139653010145291) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1144037465016746070) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 7010555456314998652936) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7748434236364146507923) (lf 900803495471939608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 9371972910223507357750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 1103469878763061256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 828755800259641370) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 8855256905078282829868) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 981894682815037504) (lf 12953559227) (lf 12953559227)) (node (lf 131407143297191) (lf 1130511268944838682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 114362363281476) (lf 3539285) (lf 3539285))) (node (node (lf 10773132750418740527108) (lf 9150620983040286703660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1080983770759037000) (lf 14161633475) (lf 14161633475)) (node (lf 2007251) (lf 134701986283568) (lf 2007251) (lf 2007251)) (lf 837764092583575559))) (node (node (node (lf 73735) (lf 8412490000317058220056) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 7379562420672666271798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107839688) (lf 136354476015736) (lf 16107839688) (lf 16107839688)) (node (lf 9482770504547611443392) (lf 6124994649384040972300) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 47830433718291) (lf 8486466127796380549144) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 8412580091001303466042) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 137997836812296) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457325) (lf 104464611000356) (lf 3457325) (lf 3457325))) (node (node (lf 1319063) (lf 981890283426283564) (lf 1319063) (lf 1319063)) (node (lf 69823350956079) (lf 1008923977160769600) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906676909) (lf 1130512368859136032) (lf 15906676909) (lf 15906676909)) (lf 3359079)) (node (node (lf 125906229502117) (lf 8855256909476329340980) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357748953220) (lf 1080973869248757832) (lf 125357748953220) (lf 125357748953220)) (node (lf 2023543) (lf 1130512370872401982) (lf 2023543) (lf 2023543)) (lf 119858981683211))) (node (node (node (lf 1155085) (lf 7896026202248525037592) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 9371846809433940754486) (lf 35737416605713) (lf 35737416605713)) (node (lf 679957) (lf 125359358820452) (lf 679957) (lf 679957)) (node (lf 3211529) (lf 101164465717260) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 1026904285038542872) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913024067) (lf 1103469879568367636) (lf 6913024067) (lf 6913024067)) (node (lf 3473719) (lf 107763548586026) (lf 3473719) (lf 3473719))) (node (node (lf 1319065) (lf 14631141420) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 1080987068757049408) (lf 17114325175) (lf 17114325175)) (node (lf 69826438291503) (lf 1130514568150859812) (lf 69826438291503) (lf 69826438291503)) (lf 3424627)) (node (node (lf 126456052375714) (lf 8486367063997741006900) (lf 126456052375714) (lf 126456052375714)) (node (lf 126457260597442) (lf 1785962) (lf 126457260597442) (lf 126457260597442)) (node (lf 17114783959) (lf 1130517868967493702) (lf 17114783959) (lf 17114783959)) (lf 1080966172666970123)))) (node (node (node (node (lf 548883) (lf 16107044875) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 8855401024664405458996) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 16643981418) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056381) (lf 16846143582) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 981890282084106264) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 119858982109238) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 1144040757645885542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 87970996813846) (lf 3293463) (lf 3293463))) (node (node (lf 828750302635262088) (lf 8486313016404165951532) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576050203) (lf 9150611983537613340730) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 137998776336406) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 882809986475393086) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 1026943871886327852) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 125357748158536) (lf 4765294659) (lf 4765294659)) (node (lf 9445818464107209818288) (lf 1130514568553513002) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 774702701744422923))) (node (node (node (lf 4630814725) (lf 1144039658134208523) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 9372026952319524274228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1035945569153761366) (lf 6375989323) (lf 6375989323)) (node (lf 9445881521099733975230) (lf 855758701897170952) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3556974613) (lf 117657945423896) (lf 3556974613) (lf 3556974613)) (node (lf 1387137825643986964) (lf 9371981917422762115126) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126020317460381850) (lf 1130496974085505032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 10335485978) (lf 3211559) (lf 3211559))) (node (node (lf 12684894363) (lf 7379535393577343860780) (lf 12684894363) (lf 12684894363)) (node (lf 12953559221) (lf 9150485886046581620800) (lf 12953559221) (lf 12953559221)) (node (lf 1071983720075411622) (lf 137999044771866) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490135) (lf 114362497499206) (lf 3490135) (lf 3490135))) (node (node (lf 12148056227) (lf 1144008871808679980) (lf 12148056227) (lf 12148056227)) (node (lf 4899512387) (lf 1035951073020133448) (lf 4899512387) (lf 4899512387)) (node (lf 2023635) (lf 1103512762401538096) (lf 2023635) (lf 2023635)) (lf 1026915279751708679))) (node (node (node (lf 1122313) (lf 9371720692151699734552) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1008911881861595190) (lf 3288719399) (lf 3288719399)) (node (lf 712787) (lf 1080989269525135460) (lf 712787) (lf 712787)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 10256777027746147745798) (lf 9371909843336049639448) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512784544503578662) (lf 9150449853951027707962) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490593) (lf 1130485979237498892) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244337) (lf 12349390886) (lf 3244337) (lf 3244337))) (node (node (lf 1564827) (lf 8855301941074556616748) (lf 1564827) (lf 1564827)) (node (lf 69823216672815) (lf 8855401031261475225664) (lf 69823216672815) (lf 69823216672815)) (node (lf 69826572574827) (lf 137999447425056) (lf 69826572574827) (lf 69826572574827)) (lf 3391851)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9372062992111659581512) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 138001460691006) (lf 8121147447) (lf 8121147447)) (lf 1080963973643681803))) (node (node (node (lf 11610988677) (lf 9150404799263056248856) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 125356540198966) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 565269) (lf 1080990369439416422) (lf 565269) (lf 565269)) (node (lf 3178765) (lf 111060070252556) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 1035911484293300248) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 1008923976758116410) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 134700107235348) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 101166881636400) (lf 3440955) (lf 3440955))) (node (node (lf 15100813465) (lf 11543593004) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028272) (lf 8855464081656258527296) (lf 175926223028272) (lf 175926223028272)) (node (lf 17047617775) (lf 1130534359360454692) (lf 17047617775) (lf 17047617775)) (lf 3408249)) (node (node (lf 12416589991) (lf 109963242962996) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 15302656100) (lf 1646665) (lf 1646665)) (node (lf 16577650871) (lf 16845946950) (lf 16577650871) (lf 16577650871)) (lf 119859652853767)))) (node (node (node (node (lf 1335429) (lf 17046683659) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 119858847891508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 139654620758136) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 7010429355525432049672) (lf 2007277) (lf 2007277))) (node (node (lf 5570224147) (lf 864774698452910104) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 1026943872557416502) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 1144046255204073578) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 101165136805910) (lf 3195163) (lf 3195163))) (node (node (lf 155035032051722) (lf 7084369473998944649260) (lf 155035032051722) (lf 155035032051722)) (node (lf 1414162721943142426) (lf 9371981919621785370682) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808136231) (lf 1130534358420930582) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 12751405118) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 1144037462198173740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570650179) (lf 136352864600136) (lf 5570650179) (lf 5570650179)) (node (lf 974899) (lf 16443064362) (lf 974899) (lf 974899)) (lf 1026904284635267079))) (node (node (node (lf 13221568645) (lf 139646433312779) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 981886985562439734) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1144031961552863318) (lf 7449862223) (lf 7449862223)) (node (lf 17249067233) (lf 107761266884616) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 9150666024534118629430) (lf 99517816152213) (lf 99517816152213)) (node (lf 192422991355982) (lf 1103489669972656136) (lf 192422991355982) (lf 192422991355982)) (node (lf 3326247) (lf 1071957877122252832) (lf 3326247) (lf 3326247))) (node (node (lf 12684894349) (lf 8486340038001930223660) (lf 12684894349) (lf 12684894349)) (node (lf 1548469) (lf 15033958464) (lf 1548469) (lf 1548469)) (node (lf 61030076604459) (lf 1130534358689366042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 13959364688) (lf 3342687) (lf 3342687))) (node (node (lf 125906229436579) (lf 6863008549512073887796) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 1144037464077221960) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056371) (lf 138001998348358) (lf 2056371) (lf 2056371)) (lf 12080021515))) (node (node (node (lf 9740205143287027277830) (lf 7896017195049270280216) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 8855301946572114755638) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1080990369036763238) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 8781388846397831544844) (lf 3293443) (lf 3293443))) (node (node (lf 14429659287) (lf 1144034162321113112) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 8486403096093294919738) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668512) (lf 1130494775330652172) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797))) (node (node (lf 1827007) (lf 7896107278036934131756) (lf 1827007) (lf 1827007)) (node (lf 12953575611) (lf 1026940574693621824) (lf 12953575611) (lf 12953575611)) (node (lf 62129856897103) (lf 1130534359092019232) (lf 62129856897103) (lf 62129856897103)) (lf 3375473)) (node (node (lf 10847144907794593103878) (lf 8855274923874838855732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 126458199326806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798679) (lf 1130534361105285182) (lf 7986798679) (lf 7986798679)) (lf 12482723847))) (node (node (node (lf 647175) (lf 7896044216647034552344) (lf 647175) (lf 647175)) (node (lf 11216124835161333678096) (lf 136351656640566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 1117024664016584816) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 82473304375316) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 1080947480969691160) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 123159933567034) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1103469879702585366) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 11811881008) (lf 3277119) (lf 3277119))) (node (node (lf 15101075617) (lf 1008923975818592300) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 8855473088855513284672) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856716849) (lf 1130507971215212582) (lf 62129856716849) (lf 62129856716849)) (lf 3506553)) (node (node (lf 11879620745) (lf 8855337974269622157364) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852103) (lf 16644833400) (lf 48933703852103) (lf 48933703852103)) (node (lf 206716307161176) (lf 16443326538) (lf 206716307161176) (lf 206716307161176)) (lf 13422362635))))) (node (node (node (node (node (lf 155653) (lf 1785867) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 125356405981236) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 136354743648356) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905708437688) (lf 16443375696) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5435957261) (lf 837753100688637976) (lf 5435957261) (lf 5435957261)) (node (lf 131954281685164) (lf 8486466144289054965814) (lf 131954281685164) (lf 131954281685164)) (node (lf 103367511432038939215151126) (lf 1080989262411546724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 101165002588180) (lf 3293455) (lf 3293455))) (node (node (lf 101715094446217) (lf 9372062965723380514840) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1026943872825851962) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681093) (lf 1130500273559961622) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440961) (lf 108863999901766) (lf 3440961) (lf 3440961))) (node (node (lf 3422855203) (lf 9371909854331165917228) (lf 3422855203) (lf 3422855203)) (node (lf 7121298999747529801888) (lf 1144019866924957760) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192107185) (lf 16443031590) (lf 132507192107185) (lf 132507192107185)) (lf 3359103))) (node (node (node (lf 106663500726404) (lf 14630600715) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 8855464075059188760628) (lf 102266125508770) (lf 102266125508770)) (node (lf 14631395522) (lf 123159664476246) (lf 14631395522) (lf 14631395522)) (node (lf 69826438225983) (lf 7010483398720960593928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 7896107267041817853976) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1026920777712959542) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 1103464381204840456) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 114359276273686) (lf 3244321) (lf 3244321))) (node (node (lf 12550627475) (lf 1008906383632285740) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9372062984415078187066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 127008828350631) (lf 1130500273828397082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 108864805060676) (lf 3342673) (lf 3342673))) (node (node (lf 55528894341157) (lf 9371972904725949218860) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 8855401035659521736776) (lf 13624729795) (lf 13624729795)) (node (lf 2023669) (lf 1130512369932877872) (lf 2023669) (lf 2023669)) (lf 1116976278524854279))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 8855274924974350483510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 126458871365734) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952545) (lf 114358336749576) (lf 17248952545) (lf 17248952545))) (node (node (lf 810731505810817156) (lf 981902376712192024) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 7896071256936496496698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 1103496267042521096) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309867) (lf 93469494558756) (lf 3309867) (lf 3309867))) (node (node (lf 103364428988556) (lf 7379562415175108132908) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823350956091) (lf 136352327729216) (lf 69823350956091) (lf 69823350956091)) (node (lf 13355938164155175485482) (lf 138001058627616) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457381)) (node (node (lf 15369412773) (lf 981884786404933684) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 1035937872572366920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040053) (lf 2056376) (lf 2040053) (lf 2040053)) (lf 864791188308672519))) (node (node (node (lf 221195) (lf 7084369463003828371480) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 8486403093894271664182) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1117024663613931632) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3547567) (lf 8191120057635816423436) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1117015863091724312) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 125356808634426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 1130534357749841932) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8781505956480817807402) (lf 3359031) (lf 3359031))) (node (node (lf 158331889188880) (lf 9150485875051465343020) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325111) (lf 1026943873228505152) (lf 12819325111) (lf 12819325111)) (node (lf 69826438324303) (lf 1130507971080994852) (lf 69826438324303) (lf 69826438324303)) (lf 3539313)) (node (node (lf 15503515811) (lf 981890283963154484) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 1835226) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130775) (lf 16443277380) (lf 16712130775) (lf 16712130775)) (lf 102261695397895)))) (node (node (node (node (lf 548871) (lf 15435874315) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056379) (lf 2056280) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 7379562404179991855128) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 123159933534262) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553951382) (lf 9372026978707803340900) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 9932832788) (lf 3162391) (lf 3162391))) (node (node (lf 828750302635278484) (lf 98967589650476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9150449853405433594008) (lf 1144037463137697850) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1099004218327990436) (lf 1130514567211335702) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 1507416) (lf 3195205) (lf 3195205))) (node (node (lf 3422904355) (lf 119858311020588) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933327044768) (lf 117661166649416) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153054011731837136) (lf 138001058709546) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 1035953265466703879) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 9371981916323250487348) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1026938369899003990) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884026638398) (lf 792708307113869320) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1035927976967716918) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 1130491476527284232) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 7453250302382673575962) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868947) (lf 9150404810258172526636) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107381) (lf 1008916280579260480) (lf 12685107381) (lf 12685107381)) (node (lf 135805189808295) (lf 1130512368456482842) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 13154058308) (lf 3359063) (lf 3359063))) (node (node (lf 10773348927599370608674) (lf 9371981911925203976236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235375299) (lf 1117012567778066504) (lf 15235375299) (lf 15235375299)) (node (lf 2007219) (lf 1130525564072607792) (lf 2007219) (lf 2007219)) (lf 837764092583575563))) (node (node (node (lf 188423) (lf 8486276976612030644248) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16107962577) (lf 139653010899070) (lf 16107962577) (lf 16107962577)) (node (lf 3162371) (lf 6272568601973985820684) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 963853890255241240) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8486367067296275890234) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070935) (lf 1130525561388253192) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 11006574628) (lf 3522861) (lf 3522861))) (node (node (lf 1564833) (lf 1008911881190506540) (lf 1564833) (lf 1564833)) (node (lf 34638576148527) (lf 8412679173491640680512) (lf 34638576148527) (lf 34638576148527)) (node (lf 131957302001836) (lf 1130514567882424352) (lf 131957302001836) (lf 131957302001836)) (lf 3424615)) (node (node (lf 125905692565637) (lf 9371765743541136310324) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1144024264971468872) (lf 1630279) (lf 1630279)) (node (lf 8523817079) (lf 1130514569895690302) (lf 8523817079) (lf 8523817079)) (lf 1026920777309929479))) (node (node (node (lf 9887652990688889487364) (lf 8412535036313332006936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446957) (lf 117659958689846) (lf 62126769446957) (lf 62126769446957)) (node (lf 729157) (lf 1080989269927788644) (lf 729157) (lf 729157)) (node (lf 3227913) (lf 104463000387596) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 8855464059666025971736) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719541) (lf 136351925076026) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181459523) (lf 1130491477332590612) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 909820589123387434) (lf 3522871) (lf 3522871))) (node (node (lf 1581217) (lf 15033794604) (lf 1581217) (lf 1581217)) (node (lf 1144019871287689398) (lf 1117015865776078912) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 140203907735783) (lf 1130525563267301412) (lf 140203907735783) (lf 140203907735783)) (lf 3473779)) (node (node (lf 11879637157) (lf 864790091615698996) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575462789314) (lf 16107913328) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114783927) (lf 134703462678598) (lf 17114783927) (lf 17114783927)) (lf 1144016568389681163)))) (node (node (node (node (lf 548899) (lf 16643981319) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 9371909858729212428340) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514207752328) (lf 17046683754) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105589) (lf 1130534363252768862) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 1008911879848329240) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1080983769551077430) (lf 3691405331) (lf 3691405331)) (node (lf 5973401673) (lf 9150666050922397696102) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 792716003695263766) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 8855247897879028072492) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 9371972912422530613306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808365607) (lf 1130525562327777302) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 107764890763326) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 123156845903916) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 126457259802696) (lf 5033730115) (lf 5033730115)) (node (lf 1153054011731607728) (lf 1130517867088445482) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 837753097467133963))) (node (node (node (lf 9463472261) (lf 1080990361923141639) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 7084387493895012302902) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 9445881521099197104318) (lf 7305793433487435923464) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3556941829) (lf 14630977560) (lf 3556941829) (lf 3556941829)) (node (lf 169328347742228) (lf 1080963973644107830) (lf 169328347742228) (lf 169328347742228)) (node (lf 1826911) (lf 1130500272620437512) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7453250305681208459296) (lf 3227943) (lf 3227943))) (node (node (lf 10403094669) (lf 102266124582956) (lf 10403094669) (lf 10403094669)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 1108012517094375590) (lf 1130525562596212762) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211615) (lf 13288276038) (lf 3211615) (lf 3211615))) (node (node (lf 15369281699) (lf 9150666019036560490540) (lf 15369281699) (lf 15369281699)) (node (lf 6778560579) (lf 123158724952136) (lf 6778560579) (lf 6778560579)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603)) (lf 94565113888779))) (node (node (node (lf 9739988966106397196292) (lf 7084360455804573614104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 8412580088802280210486) (lf 4228259887) (lf 4228259887)) (node (lf 679955) (lf 1117018066544164964) (lf 679955) (lf 679955)) (node (lf 3227907) (lf 7453178237092054122508) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044238889312274) (lf 123159933288472) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437512784544503578646) (lf 9371810782835944980538) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 855775194571587622) (lf 3260721) (lf 3260721))) (node (node (lf 1826971) (lf 9150449846254446313516) (lf 1826971) (lf 1826971)) (node (lf 11732417495893935570990) (lf 9150548936441364922432) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 62129856929871) (lf 1130525562998865952) (lf 62129856929871) (lf 62129856929871)) (lf 3441003)) (node (node (lf 56628540137507) (lf 1008908583192444980) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 14631485526) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679)) (lf 1144014369366392839))) (node (node (node (lf 11543879812) (lf 9371765728147973521432) (lf 11543879812) (lf 11543879812)) (node (lf 11216124835161333678124) (lf 126456051843126) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531272257321074708) (lf 1144040764222718054) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3195149) (lf 9395961868) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 8855473066865280729112) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719513) (lf 963872581952913466) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007363) (lf 16442884116) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 12349472816) (lf 3473723) (lf 3473723))) (node (node (lf 15101075617) (lf 131952938975276) (lf 15101075617) (lf 15101075617)) (node (lf 175926223028256) (lf 9150611986836148224064) (lf 175926223028256) (lf 175926223028256)) (node (lf 139654084813030) (lf 1130496976098770982) (lf 139654084813030) (lf 139654084813030)) (lf 3424633)) (node (node (lf 11879637129) (lf 981894682009731124) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 15436873830) (lf 44535120453701) (lf 44535120453701)) (node (lf 2039929) (lf 1130534361642156102) (lf 2039929) (lf 2039929)) (lf 1144019866924613639)))) (node (node (node (node (lf 1597573) (lf 1026938369496236043) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1080983769416859700) (lf 102815948431523) (lf 102815948431523)) (node (lf 1486230763019452426) (lf 1035947775424774230) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007229) (lf 81372987424776) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 8855301930079440338968) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 123157516992566) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 1144050653250650218) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 12349259798) (lf 3244315) (lf 3244315))) (node (node (lf 1270046982567772170) (lf 7379517379178834346028) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11584834533905444192282) (lf 1080966172667363386) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400242012121219142) (lf 1130491477735243802) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260747) (lf 1071961172301512766) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 8486529189186280128556) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 139651399532616) (lf 13356277955) (lf 13356277955)) (node (lf 811091) (lf 16845717546) (lf 811091) (lf 811091)) (lf 1026904284635267083))) (node (node (node (lf 10000375941) (lf 6715389545532692463640) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1008908583326662710) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150666042126304673878) (lf 1712209) (lf 1712209)) (node (lf 17249067201) (lf 7674737322161552801800) (lf 17249067201) (lf 17249067201))) (node (node (lf 12147925139) (lf 10201415704) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 9372026953419035902006) (lf 103916265447589) (lf 103916265447589)) (node (lf 1576329145188270158) (lf 1130511267736879112) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3162411) (lf 10738139168) (lf 3162411) (lf 3162411))) (node (node (lf 12684796045) (lf 837764095804915756) (lf 12684796045) (lf 12684796045)) (node (lf 1548461) (lf 125357211287616) (lf 1548461) (lf 1548461)) (node (lf 1630363545429098570) (lf 1130493677161185312) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 130855843250256) (lf 3514795) (lf 3514795))) (node (node (lf 12148121765) (lf 7084369478396991160372) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795)) (lf 119858847449099))) (node (node (node (lf 13490004101) (lf 8486313005409049673752) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 1144040763820064870) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 8191102043237306908684) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 1026943870544150552) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 9371846811632964010042) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564843680) (lf 1130496974353940492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424565) (lf 96768432144426) (lf 3424565) (lf 3424565))) (node (node (lf 999903581619568790) (lf 981894681472860204) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 140200686117051) (lf 1035947773948379200) (lf 140200686117051) (lf 140200686117051)) (node (lf 69826572574799) (lf 1130494776941264932) (lf 69826572574799) (lf 69826572574799)) (lf 3408241)) (node (node (lf 10847144912192639614982) (lf 9371783757939645825076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 14362165334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798647) (lf 1103490773510832196) (lf 7986798647) (lf 7986798647)) (lf 12482723851))) (node (node (node (lf 9961593105863934033926) (lf 981886983549173784) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12953460909) (lf 139650191573046) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470535) (lf 1144046261780856944) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 87970862596116) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 1116976278525526040) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 1026940574290968634) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542276) (lf 1130491477466808342) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309887) (lf 882809992917844030) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454617) (lf 8412679162496524402732) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 9150620994035402981440) (lf 106115691389089) (lf 106115691389089)) (node (lf 202317723713616) (lf 1130512369261789222) (lf 202317723713616) (lf 202317723713616)) (lf 3539321)) (node (node (lf 12416491657) (lf 9371846808334429126708) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 17047486590) (lf 44535120453641) (lf 44535120453641)) (node (lf 25233924184) (lf 16845979722) (lf 25233924184) (lf 25233924184)) (lf 119860189790219))))) (node (node (node (node (node (lf 286725) (lf 1835015) (lf 286725) (lf 286725)) (node (lf 101166211170440) (lf 126455917625396) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852041) (lf 139653278580836) (lf 48933703852041) (lf 48933703852041)) (node (lf 140754200461496) (lf 16846028880) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214731785) (lf 8855274908481676066840) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8855401025763917086774) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1117018059967381604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 12349243412) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349897) (lf 6862999537914772619308) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 1035951072080609338) (lf 12953526425) (lf 12953526425)) (node (lf 125909316706469) (lf 138001058545686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 111063023157322) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 123159933452332) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 9150666030031676768320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141303419363505) (lf 16845684774) (lf 141303419363505) (lf 141303419363505)) (lf 3383707))) (node (node (node (lf 872488965) (lf 139652607492107) (lf 872488965) (lf 872488965)) (node (lf 12483649698) (lf 9371972909123995729972) (lf 12483649698) (lf 12483649698)) (node (lf 14631395522) (lf 1080987070233444438) (lf 14631395522) (lf 14631395522)) (node (lf 1720444884563640414) (lf 87970057289736) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161207443) (lf 1008916277894905880) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8855464076158700388406) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1130485978969063432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 10067050518) (lf 3277089) (lf 3277089))) (node (node (lf 14698111123) (lf 8412535047308448284716) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 109964048269376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805726941383) (lf 138001058578458) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 111063828348996) (lf 3391829) (lf 3391829))) (node (node (lf 55528357404677) (lf 1035922479409578028) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161600707) (lf 9150548940839411433544) (lf 14161600707) (lf 14161600707)) (node (lf 2056437) (lf 1130514568956166192) (lf 2056437) (lf 2056437)) (lf 1116976278524854283))) (node (node (node (lf 13221798021) (lf 7895981166252251250712) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9150422830154240180278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430984) (lf 15034171498) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952513) (lf 9127526408) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1008923974476415000) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 981890284365807674) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 1130517864806744072) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 96768029491236) (lf 3375405) (lf 3375405))) (node (node (lf 103364831641740) (lf 105564659515436) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738356211759) (lf 139650862661696) (lf 35738356211759) (lf 35738356211759)) (node (lf 16175177957) (lf 1130507970812559392) (lf 16175177957) (lf 16175177957)) (lf 3506533)) (node (node (lf 15369281669) (lf 8412535051706494795828) (lf 15369281669) (lf 15369281669)) (node (lf 1026930679425286276) (lf 8855473093253559795784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269)) (lf 864791188308672523))) (node (node (node (lf 352267) (lf 7379517368183718068248) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 8855337975369133785142) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973368901) (lf 1144046261378203760) (lf 5973368901) (lf 5973368901)) (node (lf 3383707) (lf 93467883945996) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 1144037460855996440) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 126456320278586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806339) (lf 1103464382010146836) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7453367404769078444074) (lf 3408183) (lf 3408183))) (node (node (lf 158333969637392) (lf 9371846803936382615596) (lf 158333969637392) (lf 158333969637392)) (node (lf 140200551866551) (lf 1035951072483262528) (lf 140200551866551) (lf 140200551866551)) (node (lf 69826438324271) (lf 1130511269615927332) (lf 69826438324271) (lf 69826438324271)) (lf 3359091)) (node (node (lf 15503646887) (lf 1008911881727377460) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 15302606948) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743)) (lf 102261695397899)))) (node (node (node (node (lf 286731) (lf 868363) (lf 286731) (lf 286731)) (node (lf 32438747504683) (lf 139650057355316) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 139653412798566) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105595) (lf 138004682096728) (lf 2105595) (lf 2105595))) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 1026940574022533174) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 9372063007504822370404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 130851816718356) (lf 3227927) (lf 3227927))) (node (node (lf 828746454143238280) (lf 7896017206044386557996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 1026922976736215098) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 1130517865746268182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 130854232637528) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 1080983768879988780) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 14631370824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153054011731837104) (lf 1130507971483648042) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 125351439925259) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1080962874132480052) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8855464093750886432854) (lf 7449747535) (lf 7449747535)) (node (lf 9445881521099734106334) (lf 855785093397463048) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29138736029715) (lf 9150485864056349065240) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 8855473083357955145782) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126021967331868826) (lf 1130493675550572552) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309861) (lf 93468823470106) (lf 3309861) (lf 3309861))) (node (node (lf 10805797013) (lf 9371765739143089799212) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 900825485704495168) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846534) (lf 1130514567479771162) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408215) (lf 130855037943876) (lf 3408215) (lf 3408215))) (node (node (lf 10773348923200854310916) (lf 1080958476085968940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1144034165542338632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056439) (lf 16443113520) (lf 2056439) (lf 2056439)) (lf 900814488306286599))) (node (node (node (lf 319495) (lf 774702705905336344) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 7896071254737473241142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430984) (lf 1035953273251348580) (lf 131956429430984) (lf 131956429430984)) (node (lf 3187075) (lf 7305586270103599759372) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 8855401009271242670104) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 864793390150582330) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587351) (lf 16442785800) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 130852890460196) (lf 3178801) (lf 3178801))) (node (node (lf 1826977) (lf 8412580083304722071596) (lf 1826977) (lf 1826977)) (node (lf 69823216705591) (lf 8486466149786613104704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1957999) (lf 1130517866417356832) (lf 1957999) (lf 1957999)) (lf 3457383)) (node (node (lf 125906229436549) (lf 7084387492795500675124) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 9150666034429723279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147495) (lf 1130517868430622782) (lf 8121147495) (lf 8121147495)) (lf 1026920777309929483))) (node (node (node (lf 1206973497100812292) (lf 819738702179123224) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695672337) (lf 14631223350) (lf 62125695672337) (lf 62125695672337)) (node (lf 729109) (lf 1144039664711090276) (lf 729109) (lf 729109)) (node (lf 3293449) (lf 891789697939456012) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 9150611964845915668504) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 139650460008506) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 1130494775867523092) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 111062083518506) (lf 3359035) (lf 3359035))) (node (node (lf 1843361) (lf 125355869110316) (lf 1843361) (lf 1843361)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 139654084813030) (lf 16443015204) (lf 139654084813030) (lf 139654084813030)) (lf 3252619)) (node (node (lf 12416508069) (lf 8855301945472603127860) (lf 12416508069) (lf 12416508069)) (node (lf 126458200129735) (lf 16644784248) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781975) (lf 1130525565549002822) (lf 16577781975) (lf 16577781975)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1026940573888315444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699792520) (lf 136355548954736) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105581) (lf 16443621486) (lf 2105581) (lf 2105581))) (node (node (lf 5570207763) (lf 8412580072309605793816) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 1117012566570106934) (lf 3959840787) (lf 3959840787)) (node (lf 8120901719) (lf 9372063008604333998182) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 96767089967126) (lf 3490073) (lf 3490073))) (node (node (lf 1270046982567772170) (lf 9371756731943835041836) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1414164371814629402) (lf 1035930175990972474) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 56631493189671) (lf 16442900502) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 108864402407486) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 1080987067414872108) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 13422641224) (lf 5570601027) (lf 5570601027)) (node (lf 1153054011597390000) (lf 138000118513706) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 864774695634010123))) (node (node (node (lf 10000343173) (lf 131948912394247) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 7379535399074901999670) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 9371981935014948159574) (lf 6375989319) (lf 6375989319)) (node (lf 17249067257) (lf 7674728314962298044424) (lf 17249067257) (lf 17249067257))) (node (node (lf 10182836929063844724740) (lf 15033630744) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 1116992771199942710) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364418639) (lf 138001058430984) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 792721501253402656) (lf 3260711) (lf 3260711))) (node (node (lf 12684845205) (lf 981886984891351084) (lf 12684845205) (lf 12684845205)) (node (lf 1581245) (lf 117660629778496) (lf 1581245) (lf 1581245)) (node (lf 1108016365720617126) (lf 16442933274) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 130855172161606) (lf 3277151) (lf 3277151))) (node (node (lf 99517413499043) (lf 9372026947921477763116) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778593349) (lf 1080987069293920328) (lf 6778593349) (lf 6778593349)) (node (lf 2056419) (lf 138001461477438) (lf 2056419) (lf 2056419)) (lf 1080958476085460999))) (node (node (node (lf 79791760533807327459983364) (lf 7379508360984463310872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 8486367065097252634678) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 1144039664308437092) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 84671790792716) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 1026940572009267224) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 109963645616186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668560) (lf 1130491476795719692) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309873) (lf 104464745218086) (lf 3309873) (lf 3309873))) (node (node (lf 1564823) (lf 9371810775139363586092) (lf 1564823) (lf 1564823)) (node (lf 11732696719620923932718) (lf 9371909865326282195008) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 62129856929839) (lf 16442982432) (lf 62129856929839) (lf 62129856929839)) (lf 3457387)) (node (node (lf 56628540203047) (lf 8486340042399976734772) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 15034138710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800663) (lf 16443228222) (lf 8523800663) (lf 8523800663)) (lf 864793387331960839))) (node (node (node (lf 139271) (lf 7084387477402337886232) (lf 139271) (lf 139271)) (node (lf 11216124826914795126800) (lf 12214681654) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 131956428636266) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 8781650055176219508748) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 9150620972045170425880) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184567) (lf 8855401027962940342330) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 16845537300) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 855780692129726512) (lf 3522875) (lf 3522875))) (node (node (lf 12953329817) (lf 136350985551916) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047604256) (lf 9371972915721065496640) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17047609574) (lf 1130500274633703462) (lf 17047609574) (lf 17047609574)) (lf 3449251)) (node (node (lf 12416508041) (lf 1008916279773954100) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 1835114) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161176) (lf 1130517869235929162) (lf 206716307161176) (lf 206716307161176)) (lf 1144019866924613643)))) (node (node (node (node (lf 1335443) (lf 117654858416139) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 1144034164200161332) (lf 102266125508770) (lf 102266125508770)) (node (lf 12175328513094792527882) (lf 119861129592918) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941693) (lf 6493929528659879837704) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1080987068085960758) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 855766398478565398) (lf 3277083) (lf 3277083))) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 105015911211163) (lf 1144016568390074426) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219110) (lf 1130493676758532122) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 130854635290686) (lf 3342667) (lf 3342667))) (node (node (lf 55528357404707) (lf 1026915280154820652) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713411) (lf 981902379933417544) (lf 13624713411) (lf 13624713411)) (node (lf 811059) (lf 1130534359763107882) (lf 811059) (lf 811059)) (lf 83569997447175))) (node (node (node (lf 11074117765) (lf 6862963498122637312024) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 8412553067204515938358) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 9372026971011221946454) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 891787498916200456) (lf 17249018097) (lf 17249018097))) (node (node (lf 12147957909) (lf 131951596797976) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 9372062982216054931510) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195735) (lf 1103490769484300296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 1071944679627096096) (lf 3195179) (lf 3195179))) (node (node (lf 87971266199692) (lf 8855274919476792344620) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098538) (lf 1130494776672829472) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375461) (lf 14898937944) (lf 3375461) (lf 3375461))) (node (node (lf 11611185285) (lf 7379517383576880857140) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 1026930673317609544) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859763) (lf 16845832280) (lf 1859763) (lf 1859763)) (lf 1026919677798285323))) (node (node (node (lf 13490135177) (lf 810731502924365848) (lf 13490135177) (lf 13490135177)) (node (lf 4228243495) (lf 9371810780636921724982) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 131956025983082) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 828755799320117260) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 1035951069798907928) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 117660227125306) (lf 105015642742935) (lf 105015642742935)) (node (lf 140752589553824) (lf 1130500272888872972) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473717) (lf 101166478983210) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 1008916279237083180) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 119859653197888) (lf 12953575607) (lf 12953575607)) (node (lf 69826438324327) (lf 1130496975964553252) (lf 69826438324327) (lf 69826438324327)) (lf 3441009)) (node (node (lf 10847144912193109417990) (lf 7379562419573154644020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 131955757547606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 1103496271069052996) (lf 7986667575) (lf 7986667575)) (lf 963872580610506763))) (node (node (node (lf 1140957193) (lf 1008908581313396760) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 981902378725457974) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 1144050659827368056) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 7453250299084138692628) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 1143997876692402200) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288703129) (lf 119859250544698) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848542244) (lf 1130493676490096662) (lf 195719848542244) (lf 195719848542244)) (node (lf 3350935) (lf 104465953390654) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 963864885371519020) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 9371981922920320254016) (lf 106115691323553) (lf 106115691323553)) (node (lf 202317723713584) (lf 1130514568285077542) (lf 202317723713584) (lf 202317723713584)) (lf 3187075)) (node (node (lf 12416589961) (lf 117659824472116) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 126459138850916) (lf 48933166964745) (lf 48933166964745)) (node (lf 140754200477940) (lf 1130534361910591562) (lf 140754200477940) (lf 140754200477940)) (lf 123158724673543))))))
set_option maxRecDepth 524288 in
private def p31398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d629d8399083d0b762bd88f51206157c47d407b8d3240ac67f814d1b8a09740338ffb1fd6183430481ef05ba07dc1b6836f02b6055c03d90171fb2335c6698cd9201a328280bcd431ac232d48068d049fb3019c1168083202d01ee305807b086a10ec21c8fd9205b3e346f7502b99fe3fec814cfeb1b39409e34780d0a04b10ec0a78d98a047015400280d084f309e403e502180da09cc33a8f7d8f021b4267fccff03de33fc7e786990c26183c306860902b6055c0a9814d071e0db416581f11a0e3df46d0501fa02201f27bed0151ef940763b7868e96f718245c48b810abe2dea80dc6110c1e163a808c68f0ede1a027beccb7009a095c0448d451a4e404407580990d063df406842798d0a09e436bc65d0dad406600483d8a02f095c30582731fbe1b3c005804d00a2193c6818d0b0d7a3e3410c853b1a19405603280671a45403e01f8074a00f1dfc3464cff9f9e1a640ad8157029a3674033825d200e358467f8d3d1ada023421d901301d6358c0fb8caea00f1a647e78d9d04ba019c0a6815702b6401c6a18d051b5a10ec806900f1969404e0268e08a01f07dc6d0500d809a00ac04380eb1fb7015403e8fdb0cd1401e34c8fcf200e36740c1825d00ce05340ab815b0c261844123860d0c1618242db85af0456403480782dd06da07ac1b782730a5e1b3c7c6864f0d7a086429d8d0d009a3f62806c60b011a40342118d4ca023341c6e0804d087601f2807c60b201a108c6de469f8eb21a7a806c60b0a762632803c01b0c2618447e7824700e9359e6b38caf07f235a27ecc25d00ce369c6b58d4d1bf208ac046843b1fbd3f3e30690088d33184c308860d1fb23f3c34c90072017091c804c193044d401e34c90031b8d0f1620483c4a00b144c1ef50038c1a18241bd900185ba0db27f6cf8704e51a666c490011b6a400c7ec86990476367c12c8067009e1834304815b1c2a1d8403e86810cae1ad47f082cb1fd9400e8008db5029a356c3068609010e33440ab90031fdb3fb41b650038b7616bc0ff82e6a0033f3c6b98d8903023f6411481531a7601948008fff011a05346ad50018ec2056c70a4fff84a6013c306860900fa3f7c340836f0cae0db435a82cb03b13f3e34c8fd904521834304823d0482367c6da806704a2056c0ab814d1c2a346c6ad8761009a023403e86810cae1ad47e78d891fbe3f841b782cb06d93f3e34c8fd9047a367c03382411b6a09440ad8e150ec2055c68d804d029a356c046807d0cfa193c367822904e61834304836f1f9e0db2672c77f0d611a666728fd91ff605346ad808100c6184c30886991b3e09340ad81571c2a346c80080eb1ffd400602687611bce01f412c81ed1b113ffe0fd8cd09ffb1e0434d469999ca3f647fd814d1ab602040318229047235cc01781531a7601b4339864f0d32055c68d809902313fee30986110c1a092c1278ff98322089a7fbc77f0e1d1c7608c807d0d3619663c0867e801b046434d869f0ca6196433f871d00fa003420e4ff58c9e19a402a4e0980fa379e33e864f0d4205921e8c08d009e058c35086a50d4e193c32b86590cfa1ac433686d500fa076c02d805504f6144c1e8843f005a37d47048f6d1bcd3fce34887590d6d3fc606880550d1a1dfc3344fd982a605347ec4fef8f0e1d9a7f6c37b1b8d3fae30682229fd300d403a4fe78cba1ae27f2c7890ea71e0c3a94fe38d7201f432e86849fc3061c0ec4fdf84e63f7603e86cf1fb71dfc33e4fd98c263f5e0a18141007a01d23b0c60b086e10cc6fa8f8d1bfd198633087609fab12d426e4fd38b9a199c3144fd1838a3e2a7acc5cd1eb13f3e16e8dc69f9b18242bb4fcb8aee163a376c6390ada18c2332c6650dd9198e331877a9f933ed4333c6670f093f1e2e6862a9f4f3e9c3774fc585163f0e2fd8fc185623efe3b986db8f061b6a7dec5c91f79197e3ba865f0e0a0dca333c6670ee217ea7dec29905850bde2f385c50c860bdc30146018b8a18fc3004fbb8b8a18fc2ff4fb98b9a17ea7dbc6670e013ed62ec862a9f67199c38083749f631c04372c7870dc91b7636e83750cbe1c127d7c7850f0e1b627d6c28905613eae06682d49f53190c2e283090c051dae3b585a28d2f198c34b4fa78f0e1dc27d2c5c50bfd3e8e0bd84de9f43197c37482d48e5b1e1c3964f9f8c1a0c8c19282a704413e763bb86dc9f3709c40b083789f33189c2be8f978f0a1e1c3ad4f958bb20d241694f93803200841e14f919f0a3e3e0c882209f1b0e942134f8b8b920bf419982c08c0f19043034f8984ee3e1e358877f0d9d0c9e306832f064d3e1630683269f070cd43104f8187f63902081c10300c13dfe38a8f7d8eb21a427bdc32d05360b027bcc5b10b7a12327bbc6430c0d3dd62f186049ee717143034f718b8a178430144918c12183458f448b892216cc24544d589aa18827b7c5c9038a14427b6c4091ed70e741f54f69881e01827b3c40d07d13d9622e845f0b8216ac16081bb839e06ec012421f8326087a7b1c5f909fe3d863b987418f061d027afc5c10b660be40f382e69ebb17042d9815102a60b927adc0a3015205027acc5f90c523d5e3b88f558f0e1e127a9c5d1093a17ea613c497184d3d462e985fa9e9f15542ab807c9e9b09b42c04f4b85220d0418a4f49832607aa7a3cb4b09362cb27a2ca810936298a7a1c26d0465) (ReplayFast.packedGroup 6 0x416680b8dcc9927373421a8dda939336dc114860d1aca0abc0fe81f91972368c4e48ce1045a363c518c19104492726044908302a2342409a8cf1012603a482c90792109217e14882cb0d160c6437787870db208a4304860d1a523fac1b68d2302ae053467c8d1d1a4e193c17e837b21023494654822b01d60abc42f468b84521824306868b13920d3c1a08b852126182419f82290b7618348478f8b1462088c2d385b70c1218448488d5e93931a2c18c86ef0f0e1b64114860d1392324c1a2907d04463632649c68b067e324c0a89094a0fb169c2db861120fa0bcc17789ed055e06742859096a0fb169c2db861114b241f4157819d21112726345833f0b7616bc4e443198b7616bc18c833f0d160c6c14889c9851642540a88c93068a272484581ef20fa0bac52c49c98b7616bc84c907d1f160b944e450998c26169c2dd89ed14b20bbc160509584521834849c2231a451a2e114868b212a424c1a290991a3e349c84dc5a70b6e1844285909714b22a940d2907ca12f0bcc17789ed034a2dc2849c5a70b6e18243088ab9212e347c84d82ef2125426e30985a70b7616dc30486110582424a84bcd270452425a84ac68b045218241a78341170a425484ccd27212f07e4692822d201e335284ac5a70b7616dc30486111a3e3e2c849ca31212306942858c888d170cfc2d385bb0b6e1824308868b069e0d045c2908f1f1628c42858c891ae306946b850878c26183c843508f8c26183c84386130c1e07e4846468b82a20c4419f86130b7616bc3078c93068a1a2c84581ef03f20bac52c908d82920e2a845c1510c2616ec2d7860f21151a2e0a886130b7616bc307868b21170b9452c908782920e22345c5bb0d160bbc7c58a588d17054464985a70b6e184434589c914b20c241838ab710de17348439089834a142c5525087855e1b8c385877d094617ea345c5a70b7616dc2d7861105d60bcc17d81e713da2e0c2858b790b9a1a2c5b84c938b4e16ec2db85af0c12184455c82e505d60bec17781ef03ce3274518850b1926173c644868b834a138c7b14319862e0c6414b82910516083c344c68b0d12054c6548d27210307fc0fe8d250456347a344cd2919720544684908119c204d40988cf11a8e039c0a88d09026a33c402680d10d1a1a443bf87590d121adc8428fe1006235ec0f88d64a10308bc1168d6503f6368a345d0811a521a2c0a48d468d170544684808701d6420c02580550cd219ac3bf87810d621a2c7f08d7b210a3384117822d1aca07b46d15085826a02dc6785083804e00a4670813519e14206025806702a6055c0ad814d19f234d468e808701d6034434887590d0601f483fc433202e34ba83ec2f305fa272283dc291069e0c5a3c2c7870f0a3f1a83cc68b0f0219aa83bcd230a7634ba66eccdd04ca184c304860f0c1a41dc833836ca0ef337482b85bb0b5e41d60ab82e6a0e716dc2d786090a6a15da82bc26506fa184c307905720cf05341c750578c1218341b681e71f9933767f582650c1233741be814d02ae054c0ad85770ae640542bc905703ee14ac28c90731a06329c68a82510096419c7ee50738a3241c60268d9d04a23f74837ce1320cf10dc21990171bd1415e30585b70b5e34046ba8d3f1b0614d40268251011a3e347ee84331afd411621b843320ad3376327906f19ba05340e98feb0b6e16bc304906701060244046857719ae353c8228534a0df33740a68feb0a32419e12981d3009e16dc2d7860902b615dc2b9857902a614d480a83cd20ce3f7483584331b31419e129804f0c1215dc2b985130af23e248154cdd84ca0df235ec77f0d7933668338cd919b941b60758054a0d7182c6c98f8d1b2141a63b786b4a0cf08c41168d5ea0cb1a94831c76f0cd941660279058a0bf182c21a843920af35fc7c68d7c86fb0df4814d0171bf93ffe3c386ee9ff71834305865296f73fac6c94653844e008c2134519811a0224656437d9b623fec28c808d0ca60df46ac46538a32415c81481870d3214ec02780691b62095c308860f0c1a18241b682cb1fc21acc32986bf043209ac137858f1701146634c90290a76417c7fd9057086a01a428c8db08caf18245bc8b7b0ab22e12327c60d0c120c1c17c836c8a33061c02782570c1a18247ff807d045619f4340864f0cae1b3c35a902b1fc2146416582cd06da0dbc18482fd04f615645188c9d055e41867df85f8a05340a46ce822920ae1a6421a80691b621834113814d02fe3ffc0468d58a0bf055c68c505d8d7e3df413b4ffb80f6055c0a68ffaa0b711e460f4cd984563362081c0370205416601480549f833f042fc505780f6361a82acd7f0a3637a2829c7810ce93f767ee8276a0a3146c6f9504f8c163484697851b1f1a34b2826c67d00f9412e7aa873e9fdf168c7f7873ea093019c027818720560864823c6b30f021afa822c035081a0182821c17b071d4106027902aa07f19f43bf867281ff184c81f806101fe03ec0a0503f8c2640f601a8037028926b64d6903b8aa626a280cc435087237a232ec6b10d72193c32e86690e2e406281cc68100f9406680c8058a06f01f41ec8681206b1dbc38950338d721ce438b5031809e01446be502f82fe089a815c18703b5405e30584229ff7184c307860d0c1216ec2d782e7071e0db27ecc39909020f7a67fc60b086a10e46d38f8d1b49)) (q (ReplayFast.packedGroup 6 0x42ce21d8760a1631a9c857806f02a2054c2dd85af03a60bac0a4860b0c122a647c4862514a201e414185731ab542be0a981490096420c6a3808701d60154856c66d0ede42ae35281649f13182c304860d15320d1451d47d99a9a3e346a546fb8eb21bea03cc0eb02c501be03c8115041e05240a981510096184c304860f0c1a33f4684808704be01bc1c590a106e233a43ec834f0fed33a60a8814919fa054c684837102aa345485186090c1a01f47ef867d04521dfc7f586cf1a0609ec10985791f122b52037c15102aa345485181531a12097c0a48cfd010e012c853807d0cfa1dfc3398ce919a6009c03750a99a1e276468d4ff59fea19f2674c15102aa345485181531a12097c0a48cfd010e012c853807d0cfa1dfc334813519d200a40788054a14f019c0318d03214b08ec66950a38c1610cc21b8d0d1f1a342a03cc14902a6012c16790831a8e021c07580550cd219ac3bf87810cfa1a3433a8cf100f2094c12c8da31b1e3fac11d822900da3382678c1530292351c075808702aa3754025860b214633c404980d30902372c7c68dcd00d210cc03e50a382a605246a3808702aa3754025813519c2018c83e807ca143368c1678d048cb3005c03e86590ca11b1639c86c4a13f18346b08ff91b1541e683c8d3a8473064411c50798626367a38cc6ff0e3108ee306823b044540fe81f807c816f00a4025808700ae41e405b509d810e052469f509b812a024c69081511a0142666c583131b454006304860d200108e630682390449420607490809a2741940b14cdd9a26337284bd0630ced425604c80d0842f019c10b50938292051a848c34506e5423e342807d0866405c6a6508d8f121bc63c186f0a10f012c043816301a24074352508181e233f282bc7750e093ede1fc8d2a9f671ce432d4f8982a218240aa85731a2a189468d4d538eb21a0a689cd1319fa03d46534d1381de03b46564cdd9a26354c0758cca93b316242b946638cc61ca24e4c6090c1a0dec1b6485f8b9a17e2377cfb30ddd1dd63bb87748fcb1a1403e478f9a52054468447338e661cf43c747278f061c9a248c0e705610c6614582b0841f083c18c89d9139212446ec464f844e363a248c1510c26183c248864f211a35c2327c6130b7616bc30882eb05ca3f3c0f782f3048e3372248c6130b7616bc308836f19ba124417582e51f9e193a248c36f0c1a217c3f284909ae318347c44cdd8c12183449e89b3068a25424e4c9d91a520c6410786130c1e27246908cdd070e0e2c1798d70939334a430986090c1e18347e789c91f6e24f44d9834512a20bcc1c34fb78c2618447db49c99a52184c30889c91f6f091c0f78d269f13217c56749c98c1218344e4893c9ae3182c0a58cf9059e2a4a66ec9d91ae233740a58d1c9ae3348469485bb0b5e183467c82eb059e217c5214cdd863234944ec8d290c160dc45af49d98632083c304860d06fa054c69289d91a42013c1298cdd06da3f34165814d0a2615cc68e81df0af202347c44cdd8632083c0a98d2513b20df41b78d2104a6013c305814d02b634748398d35011a3e34697806908663f7a4ecccdd0c2618447e790570c9f07bc1234319841e0c640a98d38863334e418c85bb0b5e18240a8864f03e60bac6ec885f04fa27264d9834f1251217e304885f06820d3c5c2485f8c122ae41a28a588d170dcc344cfb70ddd193e0a883190b7616bc30482e50c9e09f44d986891251193e2dd85af05ca0c64304864f14b22e14344c34f1b6d193e2dd85af05ca0c643048db7068a0d0455c43198b7616bc3068491127a09f456783191a72054432782e510bd193e30684910b7616bc0f982eb14860d246ec45a78ae614c218cc1530631083e2d381530b4e1a2410783199a4e053468e860d0c9e07fc0ab83191109169e344820f0922169c2dd85b70c2218343458d291a4e07e468f850b161e06944ec8f8b05de2b3c3f2c34914851a2e24885bb0b5e18340a887e505ca290c843868b159d1f960a882650922169c2dd85b70b5e184430681f303f20bac2858a43161e1f9456782fd1ae227623f2c2291fd605441a483731a12363c6bd870304b20b3436d89c88d13083c24885a70b7616dc2d786110c1a1a2469c815121021f946d1908f159e0d2452182eb05de07bc4ec8d610a160694587508f8c26183c84647e58c1a184c30787e5211a2b3a842cfbf055d1f968408151092216ec2d786090c1e1844306826d163a1f941a48a4305d6079c7e547e584d6099c1148feb02a218343f387e51a12363c842822b045a35ec6b28ce1030e07f409a821b197233c4360908301d21dbc3368054a103054424886130b7616bc307860d070e0b94567885f94861a2e1a48db68d1308a43068feb02a6348c693864f029a055c84088851a3a0c6667c80eb1951083e10781531a4e083c1148feb0c16193c0a6815702a6347467c8d23210232a407588d8841f217c34583190dde1e1c380820f1b461a240fc8d6506e6426a344c68b1b6d083e42f868b1a52054468482291fd6363c10783190dde1e1c36c822b045a338409a8cf101261a24845c28b055d217e34583190dde1e1c36c82290522217c0a98feb1b1e083c4e48d7b211336dc842c1ef03e635941158da29393054c1148feb1b1e019c0a88d091b6e27241158da303fe32e40aa81491baa351c806907d8866) (ReplayFast.packedGroup 6 0x36f21a6c04b07b501be06780eb001e0d3403783cf1a5101be1a6806f01d6021c12f81de80df0d3403743cf8132421a1a6c0cf079e35ec23d8cdb001e348406780eb010e18340b181170d4e0d3418987591aea1b54111823b045209cc6bb447b801e348403280cf01d6021c3068163022e1a9c18987591aea19e4111822903d9045e04c8065022d0f3e0af800f01d6021c02586130c1e0b3c6948db70c9e019404c814308f6058c1c586a50d4e08ec3b787591b1e1954336868f0d060964069807d08ee1c3c02b801707e60f3c1c883e91b951c3e01581f91ac9033e1b780cf08f61c3a327c60d02fe061c327447b801e183430482cb06da0b3c694809901d6021c02581650d4a1dbc336868f0e2a034c1f984771ba611ec2028dcb1b9230ae1ce83e88e2b03ac043804b00b51c3e1b7860d0c12033c165836d01d6021c0078d211af6019404c8341022f045c351c69b0f021a8c0b243db805601520f6c02700d907762898576819f01bc03cc61302be003c0a1804b01d601e484a868d0efe19a434887590d6e03ac043804b0c12077c02a825304b20984003802b213e077411d85130aee367a03cc0eb010e003c0ef825304b2349411d8d2280df003c075804b1a42019404c90950d1e1dbc34e8118801f182c2dd85af0c1a05440a981550292003c03780cf00f20bac6bd8d831a7e37a46ba8feb044e08a401184271afe01a47c480eb1ace42740b190870d4e426c3ac8cef0cf204d40368cda80f3182c3048fcf00f20d4467881ec86a3019c0348211a02e364a0f6c0791f9e033c037814902aa054c0a8804b03da363c6a0808701d60d4403e868104221dbc002902686a33f3c2d786090c1e18342dc826304aa367c6c585770ae6162429584dd092636442408c2b06a22bca108c06f02923f3c6a080eb010e0f6a0f6c06f0292054c0a8804b03da1c3c84080eb1a8a351c108825b004e01f433e877f0ce601b411687148e1f07b4067806f02a6012c38780052106034412d901e83db052402980870a3207b46a1470f8292014c38790af02a61c3c676804b1fb533b612d82511b451c3e03c806f022a083c0a4815502a6054402585af0c12183c30685b903da0f6c03e825b04ba08546ed85770ae6162429584dd0926372c2408af287b7012c7fa421199ae04d467641ed822a083c0a48609010e022c6a790170422353203ccfcf00de05240aa8153009637546aa8d99010e019c12d81ed00fa19f43bf86a100f20dc46e081f31b5907b60aa8675202e37e2067c06f001e05240aa81530096182c16581ed1b0637546aa8fcf010e03ac6cc8dc100ce096c0f78d6d0056060c80680550cd21dfc387864d0cea37e47c684271bde008c1c8839f03d6005c6f18513019e0fe41ed46758c1210c421a8def1c2a0d1e295857683db01bc007814902a6012c305860d03da42746bd8d3f01d6357c6b38de91aea3fac11382290046109c6bf8069068e1e0433a806d19b608ec6bb837104aa3f7a1a3c67f0d4601f41a381629bd3003c6b38d5f00de052469f80eb02a635ec84e804b00ce096c7ed4d67804e00a466d813519dd357e305904483db182c30481ed19e310cc21d84370ec215dc29584231bd107b6037814902a6012c6b3870f0efe19a40f6802b19e2357c6a34cf183da00ac6b3870f0efe19a47e7806f0292012c6788d411abf021c8364d3d84c6367a678cd670e261dbc34081490096014c033825b211e01f404385190e2b07cc6a142118a7627646ad41ed9ace1c4c3b786810292054c02581ed03de357c6b28d3d00ce096c80241ed9ace1c4c3b786811f9e05240a98d8d03da019c8478d6483db054c0378fcf1b1a359c38a87590d221c4c3b7868105960454107814902aa18240c781eb03da405c6de80690a7642c42b9852b0af2423c6a38cf11b46021c1089070a11f012c12d8d45200b021c03e4d6986e209ea6b3c06f211e40146b381ef1b89359e02580530c1635ac7c684271ad20e441cf84811ace0f5a6afcfcf1b1a07bc6af500580de012c0a982cb211e40147e790a71b3940163058dcd1f1a109c6e580230722120480281eaa14f019c037814904b640346ac508f9f9e01bc08a820f0292054c034908f0a76363c6a082631b1a07bc8068d5ea11f0b2c037804b211e429c2898fd9216214ac6b481ef1b7542c66b981ef1b8d429e30481eb0aee063c6b9508f80d23f3c037814902a61824853857700d23f3c02585131fb214ac6e58d4b211e3642853cddb1ab6367c847c25b201933a61fc83d880df054468c400f829205540a98151009601bc0078cfd1a123454043825f214633a4853807d0d021dbc35a902f8c1a3f840ec902f1a0533a60a88153001e342412f814919fa021c03785bb0b5e074c1758115041e012c309860f071634141b887c719d1003e0a48053001e423c857c0870a32350a847c06f029205540a8804b215e097c0ef908101d633b46aa813519ae018c7f986b90e72423a7f9c60d1fc207647f8d02f1a81077e0258ff30e721ae40ec8011000e3fc2007c06f02920554025860d215e097c0ef800f1aaa03ac7f987390d723f840ec9023a05e36627f9c04b0cde1a4c81141dfa15e097c03781490096021c03f8cd7026a08ec6768d4101d2024c7f08ff301a1003e857825f00de012c30490b10eb21a0c35b81d903be003c289807d0aee))) (q (q (ReplayFast.packedGroup 6 0x182c03e867f0d021e043b786bf0e26086c29d8df91f1a109c6f78391073e146c23dcce91bc507b60078d3500ca012c305860d044e008c0bf8191084e35b46fc802b086a19ec03e85130a3619f46f7877f08f5014e35283570296055c309860b0c12183c0f6838b00a619cc3468d3f1af635dc38ac6250e291a36346860f0c26055c0a5838b0c161824306817f0302193c113909f0c4a350438ac37116c51a3621d804b00ca01f434187590e6e1a043b786b50cfa1dfc367860f0c26055c0a5838b0cf6076428d82cb0d1a144c21d860d1b96363c6d182270446008c11483f104ee11dc2ac84bc8d1b1894037860b0c122d8a339c60f0c260d5c0ab814b071610ec00786090c1a34846948d1d1a4a348c3128371044e1fdc0bf868c80a7183c309835702ae052c0f6838b0876003c03380531a4234a468e8d25030e0dc434641ed88761a94007804b0c1607b41078d210ce64054691907700fa14ec7c684270d02413c6968391073e1dbc695871319d119ce007804b0c1a089c11d802302fe3354031802700fa19ec33e85130a361dfc696847b8cd211ea0f6c43b0d4a012c032807d00a61a0c3ac87370cfa1dfc339835702ae1c3c032860d1b1e088c11d822903da3382387c62509751be630586091b1e1ade3128c5c80a710ec352804b00ca01f433f87810e361a6c1ab81570c16108c032843b00b6373429d805280b7182c304860d0c4a016a342c60b0c1a1a146a346a586ae052c0ab800f0c161834043808900fe34746a38d5b1a86335c11d90171a821a166a683cf862614ec57f4357800a000c007804b0c1a33e46808d1500ca0d5c85183cf1a06089c01186851a360984352867b011201fc8528d048d4b16bc2dc85130a36342c24683f08d0b000c0078cf9000a345430683cf1a06340411190a306ae019402586090aee15cc28983d10cf6094c13f8d048cf73f8c0ed43cf8006001468a90a31a020d5c0078cf900ca012c3048259079e346c2bb85730a26076c35c87390d0a01f41e8c089011634142c48d0e879f000c6808259000a3454851800f19f20194025860b0c12405c686853b18c61894684814d19fa021c03e867f0f021a6c38d8053883e004c08c4005800605640ad8d090b7616bc175806f000605646808357001e33e4032815b1a12097c0a78cfd010e16ec2d782eb0096182c304800503b6144c1e785771a0a346c28d8d0b1f1a343421a807d0cfa19fc3bf87810ce61afc0298d03062614ec10d43cf86ae003c67c806519fa021c684804b0c26183c132838b1ae2156c68d85610d190d5e306817f030e089c68140058096000c0ac815b1a12003c67c8d01029e33f4043800500ca097c2dd85af05d6184c304860f0d721ac439c877f0d0a1b3c1ab90a1071609ec6b885791e9e15cc68d435782b2000c0a78cfd010e003c67c80651a02056c684825f00961ae439c868500fa1ad43b786f90d8219ec30585b70b5e18240298d03030e0c4c1ab821b0aca346c2bb85730b1214d46878f8d08523432029c00f02b233e4032814f19fa021c3068223047608a40f68cd2800b019412f860b0c12183481786b90d621ad439c877f0ede1a1436786f900fa0d541898d03044e088c0118229084e09cc6868d05086a10a485440038b7616bc0638003000a0f44029833f05d60f3c19f80c7001e057416781758c1601e40ba8a8c8d23182c21a84390fb10f3e1e7800f1a71014e0298dd88d1b0984025808900fa19f4340877f0ede1b3c35a827b03b615e42a885130cad156e12986090aee15cc289857903b63e1c13d405380060f44002800f0c12053468e80530ab6094c12c82611a8635046ad8feb050215ca2adc04b0c1218346a2837b1a8602242ad8d5b0aee15cc289857904f61b4c3b786b503b640ac7f84679844e35022adc54f06f90f46001800f07a2156c694814d1a3919b60a7815b1a8d156e1e8836f00a6376223dc3eb07e601621c1c7830ed2168a029c00500061824306814d06da0b2c029825304b209846a18d411ab63fac13f857280a7012c063805307050f6e6ea814d1aa90f4600280c70b7616bc19f82cf05d63e221e7c2cf04be031c0258053029e0e0e66e90950d221d6435b8ff2819f34d40a78d1c800b000c06385bb0b5e34fc0a682eb1af60014037c60b0c1218347c4834106922c0a002c0031a7e053c6c18d5f018e05346bd85bb0b5e0bac0078d2100ca012c304860d000a36242b9857900de35d4111822900f20a046bb808904aa09e203cc60b0c1218345288b63069e2b1a037c0031a7e05346bd800f1a42182c3068313158e000c0b68d3e800b000c69f814f1b0605346bd800f1a42182c304860d0c4a00146ba805b86262c0a002c0031a7e053c6c1814d1af618941318d5f001e3484032804b0c161824306822304522d8c6bc83831aee02247ef400380de033c6c3815b01d6021c0258079079e0f6c35286a70ede1d64336868f0d6a1a0c36a805501d6012c00280d308ee03ac043804b00b60fcc001909f1b5a096481584810a260fbc6d24003800e000c043804b0c12094c13d807d03b615e42ad857307a10f6e075808702c50f3e07580871a260d3203cc0790596056c0758087001e012c4e48d271b8202641e78d63069a19a43bf868d01a611e46df43cf801e349c03280eb010e012c11c8d8d1bce096403e8433202e) (ReplayFast.packedGroup 6 0x1a921eec6090ae601ec2c48def085a37aa13cc163000601ec6f94163801e000c7e79015009609e41ee81631a76348c339825d00f909ee29d8dcc82c7058c13d43478132340a0b1c76102c609e41e680031f9e182c2d785b902be05340a783471b1e376c1ef8d0909261204389cdcd0a76307a13dc76102c60f7413c800f00063f3c80a804b04f601f43b483cd0c1616bc30485b909260574389869884f71d840b18005001e000c7e790150cfe1e0434d8119013209ec684476982b6363c12e8dda8ec3058c1ee8279001e000c7e790150096055c6c78ddb04ba01f433f87810e360f7c47a8dcc87bf003c0018fcf202a0f74025816304f2376c6c7825d00fa182c21383df073e3722389c25d1a0636642408c1f0ace3082348c07d0cfa1dfc33480588ce709e4007860b0c9e109c1ef839f1a5507b602580eb01a5058e13c90170c9e003c0018fcf202a0f74025847b00fa19fc3c0869b03da058a336c48115e1195e30586090c1a2c0a327c0031f9e003c25ec20f20ee34ea20fc53b083d058e00780031f9e40541ee804b04f211ec03e86830eb21cdc340876f0d1e19f43bf86a11b3e12f46a081170e1e366208bc00f00063f3c691804b02b2340c0759095022e0d040b144bd8296053c6818d990902189425e447b84b634f21efc67d0efe19a4025802d07f201621eec279079a405c1ab43db81d6045a13cc0050c1618242b9858904f210c421584231bed09e600286090ae616242bb85130006003c7e790150096182c13c8d9d1c0e096c1fe807d0d021dbc389842307b20e646fe4279800a000c00782791a52400c6934279800a18242b985890aee144c6ec8e07029a055c0ad83fd1ab2346413c8e12868f19b41ed4279813209e213dd0031a0d09e602580eb0902034c7bf83dc80f718241a340059b62003c0018fcf202a012c305860900f615dc289852b04f20954002814b029e41bc03e86810ede1c4c13d8e131a323f642408dfd07be0e44213427b801e000c7e7901504aa012c03e867f0f021a6c6968d911a1604761898099023900160028d5884f300146ac814d1bb101ee0018fcf00f609ec002800f202a012c32782791a76356c83c814b029e346c70a80990ec201f433f87810d36047213cc04b001e000c002807b1f9e09ec32790150c16195c13c853b0ce601f4340876f0e2611ec3b48d1d019e34bc0a58f8d084e33e46968391073e12047db83d688f719cc025860b0c4a157c23d814f1a9a3e342138d4b07220e7c1ec83f91a9111ee025860b1bf23e342138def07220e7c23d46738c161a4421d86728ed31824189860d0c162c0a13cd0151a82348c812814b00fa09e468146578c16182410786571a82053c6cc862518c5195e18986568ce710e40a786728d4b3e346fc46578c16183457f464f9f9e40543368d471a5237540a5907d1a1201f413cc0990ed100160018609000a15cc03d827906e2376213cc005000618242b9807b0c1e184c0af838b04f2193c7e7827b001e182c30686a50cae41e45634657801e000c7e790150096195a352c00f00063f3c80a804b1bb6195e7ef86090aaa15745c2464f9bb209b4304857300063f3c007860d0c9e2b3c6b8907903ce195a327c26d0c1215cc0018fcf0c1a193c56a85531b3e08ac858464f80063f3c1098d9c84f3183c309815f00061824002857300f60e2c305827916c23f3c1b890891b1d09e60018fcf0c1200142b9807b04f6183c309815f0716003c025864f202a1824306827917122b445c0856520f2376a327c3711bb6193c21a90588c9f003c0018fcf202a012c7ee40058c1e1844002858e86af40646fa84311bfd001600186090aee14ac2bc800f1f9e40540258df3000a10c4814427b99da09546c740539f9e3672002cfcf1b3a094403e867d0efe1b3c6b4827b1bb20dbc8008dc48007361c352860900a615dc289835702960014007804b0c1a000c3278d351aaa019404387d90fee36b41b8855b02fe061c3c747f78c1215cc2bb860b0b6e16bc2c485351c063e342148df88fb301f4340876f0d6a183433d902b20451e3e1138d988c9f1a9430480530aee144c1ab814b001e012c305860d0c9e3474043907f0cf2089c011817f084e19ec0348d2e8cf3405469181870cf5193e352860900a615dc289857306ae052c025860b00ca193c33c871d0cf610cc21b87d88e3b02240458d430b12353a33cc60d02fe061c33c464f80ca000c352860900a615dc28985730096182c2db85af0c1a021c29a83cd1f1a193c0bf8011030e089c83584330e391da633f87810d360462327c5790cf6076c21684330d6237dc3bf85890d9e35a46d340038d4a182402985770a260d5c0a58157000a000c025878f1a8e193c6ea8065010e41f433d46a58c12014c2b9835702ae1834352825f04a609646c782631b451a9630480530ae60d5c0ab860d1af6096c12a8d751aee098e13f822280a70d5c0ab80530437086c13082631af5086e6c4825f1bb5014e35283570296055c002800f009618340298d3b1ab6376c70a876100ca01f433e877f0cd2086c6cf8227032235cc1a680f51c1d1a36141838a8437003c69d806500961d8403e867f0f021a6c0f6c3130235014e352835702ae0014007860b00a6360c6ea8d3503da3664189821b086a10e4339d02d1bf1086e0f68d99030e003c69a80650096)) (q (ReplayFast.packedGroup 6 0x8e411d8223086a347c66a8229005e01c404080cf1a3a12d4312814b05d633e4699848d059e11e4545405b9a42097c0278d2f00d2182430683d10aee34c4289842900f608ec1138cd502fe016a03dcd2f07a234c421486090aee144c8398d21000632a42dd85b70b7201ec042808f19aa347401a814b01fd01ee12f804f0cf1004e009807a81ff05ac09c806103f602ac1f1819b0049016e042867a802716ec2d78263023a004c0a581590436016c20680fe80b7000c3098cd1199a016c659823b0285086e0ac814b023a09e410d85bb0b5e1a6213cc60f09ba000c305860919a233343128c4c823b16ec2d7811d04c70bac352411d8c1215cc306826302b20f440a5811d0437183c26e860b0c1218345468c4d069e2bea08ec15907a2183c0a584dd0b7616bc17181ff00061a8c6594013802601ee0018674802716bc83985b70a7216ec304860d002635fc6ff9055079e41cc6ff90550b5e16dc29c860b0c12056435b8df8802741cc10d85af0b6e14e41ab903100ca16ec306841f05d601ec0a78e190026083411c823b0446089c114817f023a19b46be8d011a7e09e46ae8399013200bc04080170ce601b2336c2cf1a1633f4669851b010219ea08ecd8720a21be2009c5af0b6e14e408e80131b0d01ee2dd85af083e0bac839860d00f61a1433b8222883f16bc83986130b76183c0a58159083e07fc171838900f10f3e1758d0d059e29045568ab306260d142a98d9314ae0f3c5574013859e004c1898d02823b1834336831302391a163428d988df3182c548441f8b5e16dc29c80030c1618246588cd11982107c666467784fa01e2339c6730ced1a9630586090c1a2b845f8834f14dd01c681f80708ceb1a9465c40138c1a0b3c6858d1b0cea004a336c60b0b6e16bc6c885390cda2a42352c1ff1b6d11ee2dd85af05d6000c305860d1962329c23d8cb88d3700841e4407b86261824306869b0a762c7c312807a8d371a6c70a46a38c1618341898afa8d37016c70c469983fe0b8a347c003195a023c66346859b3e16dc2d78d910a7219b437c46758cea346a33fc4450b2d19d629d8d028cdb367c28d8d748caf3fdc334464f845a24da03cc06f00f116261b88078892733fc6da447b86260b3c51d441f8c4a146c62e43df8c1618246338c5f0abe316a1eec07d068e19fa1edc2591fc10f4630489d8879f0a0411143918e220d1e3c0871a84f7012c03e867d0efe19a402c80070cf509e66ba823b19b507b603e901101a5077e305842682c72ba4577855f15cd047629d8a4282370b3c0ef411784aa097c6bb407b9b0638542db85af0c1a37bc29c80138a362c5a007c6991bb5002683186c0800b10a4025839907fa0f62001c609001e0014044808b00063494698901713b2193a001c00501160224001860b0c1a00240a6814f0026405c03d811b022e37546fc83cf1c29045e08d90170012053430586090c1a047457f8b03022e189413d41178c1a182c08e8003000a0224045801300f600240a58d1b022e2bc423c8e0e823b046c00180050112022c009807b202e00240a7814d0296182c2d785b9062634246ed8dcd0a76123482d8dd28237000c00280890116004c03d8009029e05340a58fcf0c1618246c78d031b32367c3128117184211e46cb41178012053c0a585af0b72123203dc6090ae601ec6d285891bd5004e004814f029a052c0018fcf0c1616bc30685b9079a124c009811b023a0c4c57f8af102c614ec80b811682c738542408d1a823b16e42d783cd0926182c6ea8d091bb6120480b8712823716e42d783cd0926182c3048d8f1a0636646cf84810c4a308208bcdff1bf2189432b40138b7200240a785af02960f34249814d000a022c04480031f9e182c304860d0ae60f4400981170b1242643368dac822f182c3068dcf1c060c4c33640139b1616246ca4009800a022404380031a8600248018d4480130014043901700063f3c6a080090d0a356a004c005010e182438e8572800b000c007860b02c600146968f8d00f6193a002c163000a003c0018fcf202a012c004814b029a053c23d83dd00fa19fc3c0869b0232046c1a3400982c6003c0018fcf202a012c30586090c1a00240ad815908f6004c08e8f8d022e046c34d87810cfe01f433a8c9306262c0c57f83db0aca356a08dc119023602641898d08822f000c0b1815b08f6003c7e7901500960f7c08b807c8027000c004807b023900260018fcf001209e40b1847b0d32097400290031b19002613c8003000a058c1ee800f1f9e4054025807d0d46400c0ab8699001e000c7e79015009601f433f87810e36182c352870f1f1a00240098099083e3432004c70f0d4a35143058f8d001e000c7e79015009601f4340876f0d1e19fc3c0871b0cfa1dfc3348d0703da03ac23b8009083e36f2004c04b072200241f483f300ad1c3e0b18dba8d4b000c7e78d8c8d4719fc3c0871b0d364054305811b0232004c35183131b96376c7c6841f1b991a8e34187590e6e363c6cc870f1b3d1a1e343807c8ceb346c21a8d0c823b05640ad8163001e000c7e790151a96342c08e80eb0d4511ee23d825b04ba372c03d8dda88f73f3c6c78d9100f611ea08bc6810ede1a3c33e877f0d42056c0018fcf1b1e045c6a0411d9a16364408e8dca8ce71dbc32a43dfa0d610d46cf43dd8c160f748598def0cea) (ReplayFast.packedGroup 6 0xafc02180c485c30b842da82e88d2740cc1ec468f8d861bec1aa4053809e014a006c06900191a1603190208cf7013c33d4683806e031232ec0510cb902de04a80b68d030964824467d880e3e0202cc04b00b10156025805480af012c02b41d9809e076210cc06704310466032811887b301441ec406d80c601b21ebc05107ad034e02680d2883b01a420e41178b8a045a33cc7770ed519de3bb874c8ceb1ddc39846738eee1ba2336c7770e85196e3c186c88a1b1dbc28646558ede1ab2328c77f209914263bf85088c9f1c2c384464d8e161bda31ac70b0dc518ce38586cc8c631cf4394462f8ec61d5a307c7630e9d181e3b187448a1f1e1c28746058f0e1d42301c7870e9517fe37f873a8b731bfc39245af8e721aba2d1c7590e6d16263ac86a68a171e04285455b8f021c3228cc7810d5514463b685a28a1f1d9c2d140178cb6005a286c655002d142e32880168a13193400b4175810e012c0ba43db809e0f6a25ec09901a3013406844b38bc63e92258c6090dd912be2e28606895b17147ba44938b8a3dda23dc5c70a150b162e482c4858f172416344358c1218d220fc6090c610c8e306832287bf182431743d18c1218ca1e7c60b095d0e3630584b0870b182c25943578c1612b2194c5c70a110c962e385108643171c28643138b8e143a161c5c905850b262e482c88583172416042798b8a1812131c5c50c05092e30683288477183419242398c1a0c8210dc5e31f75083e2e48f7a8007000c66541e1800632f20eec0031971076e31d862082ff03d40b241759a2601520aec7630d95045e2f285fe81ff0954046837104e5033e7be86be81031ce437e4071871a18641c2405b8dfe1c7a029cfe104263fb2009c0711b6e004c02980710b7616bc0a882e50c1e184c02d407180260524038407b80c6020c118802f00d901c6009805300e2000c66181f71afe07f46b581811b9a045c0a88d0d009a0b3c0ec86b10efe1b3c2dd85af05d6369c08a820f0c26183c306838b1a9a02341b88a3504e6084c1148b7a80e301ec0fb81491bb2183c309838b00e101f600b8fb30d7101ee0a880030c2616ec2d7860f197232d40a48255071632b403d8fcf05d6162203dc06902a2000c65a8519194e32b4026837100f6328c0738155199a10cc03e867d0efe1a840b4407b800632cc65a86130c16184409a8ca1049608b44a540538006014c0f981f5196d014e0098149000619d4009805303fe184c3078389002601c60a885bb0b5e098a029c115041e05440018cb1198632b4653804f04be01a4167805319a210d429d8cb31fd608e411d8229195e3284040802f00e1014e034804f000618341e88cc70d1e10a403e86810ede1ad402981e102fe061c1138cb280a718240ee40138006004c0298ca903ee349a029c0130006033c0098fcf0c26184407f805300f607dc0f882470626182c3068da1126e08ac6b1407b80a60c4c07f80131f9e000c03d81ef196d01ee0018cb50c26182c308860d195e091c03d405380a6004a07fc01303ea000c0f98cb6819f32e40fb8db680f30f942474013802634e2037c03b1ed1004e6ec8079029e004c0378e190b6e16bc30786110b1e14c4709860b0c1218941ef8c630aa2317203dc22b126d01e6009807b02b216ec2d782eb0c1e184c1c5807880f7183c3098013071601bc001807b196a35dc6a184931b6a36b402780ce80f7183c3098013071601bc30580ff1ab20dc403d8d8920be360c3f980ce80f7183c309838b0c1618241b8807b16be2d8c2a9901b16c101ee046804f022e019470a90b300fa01ec2c4868105961dbc35a81fd03b206046b940ff8006182c3048cd1195a1c5466640d5809e076a067c11700ca182c2dd85af0c12189403d807916c60bac08088db02c212ec03e8d530e6d01be3088013019e183411380d5004616ec2db85af0c12183c2dc814b029e15dc2b982eb00de165c29a848d1ecd01be0a58003196201bc65340d5819e1834113817f0026035407f8d7e81ab183c0098611019e1834111822702fe008c11485b70b5e18242bb857302ba056406a81750b2e14d42068f67098e11220bac003196232b428c804f06e2156a06ac51302fe008c00d8117000616dc2d7860f0c2232d46bb8d052142013c04c81e10b2e14d435c840d1ece1ce403084770d26039406a415d8c1e184c1c580230036045c03285b70b5e18440ae821b02ea165c29a840d1ece036c03041758006333421981748437008c00185b70b5e183c3088cb50b2e14d403c80e11ecd05d60018cb1195a146402783711fbd03fe0278da71a9a0dc4046855a819f18242b98577002616ec2db85af0c1e184407f814b05d6033c0ba847b006a165c29a840d00c205c403c4175829635d4681806f859e01bc0ba40cf802609e4067821a84f3184c308824b0b7616bc17580030c1632cc6c58d751a060b3c03d892303fa3362131c2eb00f1033e18980130c26182c308860d0496098c32780ce84c7000c305860d0c9e328210dc3130c16000c30986110c1a32d403d81fd048e358449b822f1fd2337a08ec68300f903fe0098d9d062636c430786130716182c3068ac706e23562067c6130c22092c305860d19be24dc66c81fd00f7184c2dd85af0c1e0b8c02dc38700f1004e2dd85af0c1218342dc80131a5234bc6908069009e097c02d84bd1a76)))) (q (q (q (ReplayFast.packedGroup 6 0x391a02acdd30315009e01380549c0f060412f81d89c0713dc01246678b9a199c3134193872a1072036c1930441015603f806d00a9072e19c81ca9b8b0cf43228dc49bff1564314878b0ce619dc169859f0a3d324e2718ca10ab2324a6fec177066e18f41c44df98a321aca6b9c5cf09c635cc2fc4dbb9b7617e26c1c51b1b0533c635981d88d8b085c3628cf09bef18e43104df584da0de209dc13b0c411b2e04386ca9be733342be46cb81d61b2a6f7c7790bf937ae0c081d89bd3084c7a54de78ab21472331c6630bf9378e2ac834919d1376e79284051e6937661fc83ff1e5937560c3867a9ba70ffc1fe8f3a9b9f09648204dcd8f0a217a368c5190da1372672083f71c7537162a486209b8341847d64dbf82520a84191434da15a0d326dec7730db63eb20c5cf33080e3cd20c4c18b0312143a6ddc50f0ee136de277847a9b6b16f42d8848e8237097c08d45378c8e35b2299c5370b6214ca6d8c5cd0c4d36b60c08d8e87bb01a41cc83dd0839369e1a28fc69b4b0e6420e470d8db60aba2adc4e309f900560d28502800f0054003870c87770eec2ad866a9b47152c31046bf85121afa6d0c8db1941331e2f08cc69b3f17542ac8f989b3b0d247da8d9986e6365e32787909b2b0cc409481408fef1b6c15841cb8a96072c3fb82c09b27152c1924d9189de14d26c7c2530cf5197632e80d49b1b16f42e0819a9b170a846c4c32f0645361e0c08d8384c2035235ac4410d6a1c8a01ac03500c135fe2f6841e9afb01343f24d7988ba16561d685c28b23164430b85949aef2fb46bb85cb08b613146bc8b029af70eb42104d79898a05442464d778ba22f7a6bac2f30711329e1958ca69ae71dcc3a084fc9ae313942748bfe9adb183419586209ad715b46b4c5e907bd359e2e785f69acb17cc2e14d638c923e0a6b0c3f10829357e2f382fb04c535761db8d5b89ca13f26acc5f3091935561788cb29a2b17b41b08d149aa7354c30384ff0b32167c2fc8fbf0565354e36f87790566166c2fc4d4f8c3e3f5a6a6c4ef0651252e23d8329008e252a6a5c5f3091128ee2728a3b0a7935262a884e90a79351e1de83bf00491a6e00c869a9a8b0d241ba466d8cda1d7a6a1c5e319f9350627284ff11b7236c3a44d3f837a091269ec1bd059112c62f484b09a770cfc20f4d3986660b0269ac2311cbd34ce0be838e9a63017c0884d2d9eaa18a2695c34f195134a62a386209a4f0f9420a4d25894602cc7e14d218c0e1b7a03cc5ef00f1347e1a78f589a3b1dcc36d908a9a37139427f4d19842614fa395c5df1f5518d631a872a9a2b18f41e84d138c5e1bd2686c5d31a19343e7d0878a9a17342c16a4d0d85aa17ec685c6650ef91dae2e4876a9a1305dc1c44d0782f2050a682c5e504c5340e33c878a9a03131426d4cff8bca33f63218262832f065c0cc85c299f3170c0cc8f8499e3019c12887e499df0cf403a4ced84be40e2674c5d50c5100e601c80608f0b1e143b84ce19e823b6428d8f3499bf140c66ecf610bf1336e31d84d699b30f840124cd788b61d3266ac4e50a01334e38a853e99a315fc666c6610ef10b663928f5085a30b442cd82d89997146c7274cc78c6e3e92036d09700d907b602681ec998718ec1ef4cc18bca32f63208fa4997313d465bc5f10b85033e1288273019e085a65ac251030608ac10c4cb385320cec1614cb18a7e32be19f820d047132b67ce87049953084c2a98ee48487090c09c82c6994f0d64150823899470d3c7e44ca189c613fa649c51f0c061cfa631c3090925313605f82c2984306f41604b7b8c861882581c45b079d2ab62a9862894a30e941f54a3b89fa27663368754879718fc31043c1878200741e549c98082252e1cf83c291eb3e942d8847a91b718d415747f78b7e0c4a3f9c06300ce08d23ecc1cb058d1e3e17f82c88f0f17cc17247838666071416447818c8a18823bfc05f02251dde322844509bd1dbe144834905a91db62de847b0652011c1d083c28ed70ccc310476986660b0a363c6050d8d1d9e25a8fc68ec705e426c47618de63e7418c4759896a0f3a2a0c5530a811d5e0bd83888ea30cfc191474f8be60374246474d82520f3a3a5c61f0c3216323a2c05f08311d0e3238283071d1cf63b985fa8e731ce4158473b89e613c401247398b3617ea39bc06900ce1502398c32f0c411ca60b784dc8e4b415c1ba423584da08d238fc33f06e91c76145831a8e3701a4033870e8e2b1dd43aa471384fa0e1a388c7750bf51c3e27285428e1b0f6432b80588e17116c1ab417586e205d2068c2cf01a11c2622d84bf06ad1abe11581830d5d149e02080748a47148c29385c28dff131426b46fd87520e9c2e146fb86760b0200bc5af002d1be602086f78d4e0f0a376c5b104c51ba614c82c08dc717ac31d84c507a11b3e7d883728d9b138c28046cba15a015201fc03f0483090403a40838306086404181ae8d930e4c1eb43c78d4e0f1a361c28b06291a7e34f82188d7f0abc36d870306e51ae61ce83c28d3f1b0c34f81188d6f0e741f846b5a0c60162358c5c90b8a0c32124c39709f90916124861f04891abe128905d04311ab600f80a505860742004c00900b11aae32783748d4f0e8c1d085c28d4b18dc7b846a38c7617ac26283de8d430b4c34cc6e50db11a1631f8f7281071954360402f810600bc118868485d3) (ReplayFast.packedGroup 6 0x1984383517f814e038a8bec5e9083d45ee19f820d1e1141ae22e906aa2f30a6c8bbc303189945d617f8c4ca2e70714190517188ba170a8b7c55321f945b609a82c6a2d7030c0e782c6a2d344e48b3c041028942be1988be502523e7c85751659a8e0ca28b1c553207d458617d8278a2bf05346a7515d84da15fa8adc3bf0641180e301875aa2b309ac133811ca2af154463a5155816622da8a9c3b10cc545462a985d90c4d453e2108384a15f04a4857838ca29b154c13690fca297083429f514989de41f28a3c3e5082d45160f28534a287060c28686c1042d45062778320a0fb0f9483e513f8a8e36da89ec547064944ee1838112a27301d40a251378aa615f289ac01b00460f0a899c03b040932de2e384ef196d44c60e3832497732ee447248a7893e128c4534cd399a617e25dcc4a1177137fe2ec8dfe8cc7198c23a512f8512174c1694a239446127c4fb4a63893e298a894c2a704712e865d09128a25b05dc895c14102a204325d0c497093e2e82894cbb9092a30a2893c5cd0ba6173c559512589e606d4189512389d2154429f51218ba617444e1511f8ae614ba88ec01b00e9446e2a98666a2330a9c1915117824a439288ad115093a12945d05115914e126c46342a7854e0aa4012511389e6066a888c5d30ba2293a887c35d071144361368372a217071c1904a818ba2174c54051098c7a0d741e84df78b8e151c6fb5107873e1082882c5531b61435686a8420996313a42af8cb119d1440e2f881e709de14c2880c547079543fe6cc8628a1fb334442f50fb8ab215f287cc3e90a693e7e0ad8f9ea1ef40fc1a48d98a1eb0a841b383229aa70a841b3823899bf069466f84731aa543ce21e8410a1e3173442f870d9ec61dcc2cf870c99bf069466f801521df166c46d50ed8cb61dca875c54f0b1d43a62a48730a1cf01b411c50e584423e12871cf610bed43860568faca1bf13cc0da847a9a9b151c6a650dd89d2432286dc5ef0b85436685f8cd4a1af079427b819aa1ab151c81250d38abe427c7f28ce88cbf197c2fc46bf86921afa826d04d0911337666e8d5aa1a3157c2ea86268e7b0a241c1873ca11f079c84750cf8b4a16a429750cd888a16427c0cf891f0143261e9849b219217ea865c6030ee143263bc860f0a391c7e0af871ea18f138c2e78f62a18b0a242ee850ea18713a42af8ff0a1830a0c1c350bf9a420ad285ecd99207d42ee2f28fbaa173116c6a550818be2420285bc1a520db41b47a850998c1a426285ac5fb0ee61d0436d8cd508e60ad284cc33102524262859c63f1abd42c62f783e5091142be7c48f7ea15b173c2fc50a984ca1642853c17d09b542960d290a385120aba7bfc3311efd16561d5859496f70cac5bd4c23892e308a850c1a50569427e274855f0a79427632a81aaa137057c7fd5099879e16ac310509788de0ad284ac32b05420d64191508f8be23d9a846c179018942262d983cea10f007c110508584fe091a841c265048d42060f3853489f30eb427c507f84fe165a83ec5ef0a5d41e61d28420a0ef157c6745073879e0eac21046ab8d561e42838c1c1048d3dd67ba83d0a0df0c9c0a98238a0db0a2484244278756109a398c60d0e6141ae30485eb0b8514e62f18538a0bf167c2a147118de61734388505d85e60b8282dc49b18490b661a082d8a0b30d2416c50558042007406242b385120aca828c15f06e9413e2e286410c4141362de852ea0931174012504581ba122a820c27f049d40fe2ec83490c5140ce0908142a06318ec6b4502f887a15f2816c5ef091140ae27485cf1b7540a621e84dca04f0d1442f8fa70d853efe18c8fbf10bd40961d6839f065106660cc819108f53b962e78ee51a91408e80a8fe19fc21e2a5dac49f17692ede24f8bb6a04316f42d88488a03f3ebc314501b8ab23f4a80cc753202f1d742be50158baa156431350118bca1222806c5e30a5d40160fe81ff049d2f1e2a9855f178d31ce2a9855f18e5400e2a9855f1455400622f85c293b313944ec8d5c879717141e54ffb8c8a13727fac3e51c312dee2e28b7a9fe70edc78a49d993b2150a3c2c7850bf53fc61e9851c97970d1457b418b83162f2a7f6c5531fa536f66de8f509fc718bc3c686289fc31dd442f4fdb8ab233a27ecc265049d3f5e0e083249f9f0edc66f4fc98e2a15027e1c05f02153ede1a7907b1f67423431446b581161ad2651c5d919451ab604e86ac9bcf17546f34ddb88b61d3a121c33d048533b60278cec82ff021c0bf4dd38ba2374a6eccdd91bb53eae0bc84da9a0318ec680467f8c8a19fa05bc0f1016d064e2148192989b0cec6264d2f86923ed23c1c2fd0f05348e03280691a5e019c7fd8d229e2318f47884f0985363c22682c6411a09355605f8d549ad718e46b54fa18842007403a4f999ef61f8a7c4c4230842008c1d5874d04493e1e0ff85909f0704a41c64f818c3e3dfe0948f7d879e17047c24f7b80ca019c38e4f778c2e135a7bac5b504713dce132838a9ee3069411b4f698f6a152c4174f6785420b8a7a7c30b1ee53c461b08d7e9e130cb411c4ee58e2a17ea727c5bf0a69390611580fe8cbb001c32e4e198bd6116c26584889c2b132c5814e138c760f42707cf091e2214ec7704dd3892e114c2434bc58bb617442eb8c968cfb062c5e485511799062e2ac85531789015602a8e450cfa)) (q (ReplayFast.packedGroup 6 0x217a905c3451fb5482623183ce986f173c61b5207868a3d627f0c9bd069e273a6d8cfe11b613df60948f7d02b608ea902c1790eed480e24b84a31121231624b84a3118948063a691ff9f0647f62308420a11b42345564d3182f2037417c8d30a3f7057c26f4ba7892e128c4664495892a128424c8ba6a3f3240424c8c3c96ab2d5424c889ea3eb17348f451eb86923d628f4c46d19b9477624f84a31085474624f84a31155472624b84a3108d470624f849712b52e7e24f8497173d46ee2f7853091a305440854495915e125446851a3930612644285195819a24b28c1c48f02b2122288eca59113603345a8511787f203e285ac5cd0ba62af27b9c151028130ee0948384945f149c0a34a1b8c82357a4e2c63b09ae160c1ef480582de137a346c4e50a79161640289c50d1a201488b91a30b0a286c8ee49c5900a460c2c290af100a19248ee83310c1a42d4517911d1435257689385f68b0b42bc402864902f64774198860d138a16b42da829b0542188461d858523d2257450090b714dd30ee30690af100a192419889c5145f16b48c449c5a15e20140bd91dd222e447451783690d1a27144aec9910b9a1ddc2fd895d0ee6287e3a08d5c938b0da488e8a1f0b9a30ec8e489c4987742dc5004a1f943e42dc54c468da15e19240bd833106b21a32517c805222e4474857864902f6477419883691ee644748c190af0c9205ec1988c3b216e28745178a1ea30742bc8afc64902f635d619883591ae94476094911ca22f42bc402817b066242d4878c2fd0e8542d640290af0c1a19247cfc54d0ed53dce4c78a2f132130ee54a8a99145f3fb48f7833f1ee5201640282a1053647747cf8a01145e06944b54a2fa0da29ba4f6c0cd1d352016402918317d520168c1896b23ba27b41b4880523062fc42e691c9140120168578645222e0cc430685c90c4230ec517880517e217342fd87730ee20bbc3a087531eaa0b046ae8cb123722e3c8db8be8900b25ac2728bf1100a200c53791f522ee22d261dd0af0c8a172430683310c422ce4517c3310252457a50dd1d1143527b68ee91f913da0da4517898f18be28740d290b50b9a319a517c9ed06d247748fc8331238230ec1988a2f0bfa1dcc4c887530aa63fb4846ccaf233128be2728a2f04da47bc50f4f89834a43c261dca1b19be2632517c1a51bdd27b68fc91dd215e0cc40948f8119ae0c8c7c2908d067e083403589ed18763ee43b991bb0cb628bc7b889ae987728cc4db8c9b187e06942e890b493db0cc485791dd23f204a47c08cd706460cfc7c2820d211a01ac4f6919518763ee43b88f551f8e12d47c44c3b936647ac61d85d10cbd4656198812906460cfc7c08fed12f20cc40948f85041a3e048ca8a0e93db47ec4f68b8512a23dc48768fb8a3f73fb44f8919512ad47e68ee90af066218342e491830a9a188431d8bf123822fb44b58beb23db154c13691eca3ef46e416051f58b9a17ec3be864f0ee21cb43728f550ee641641a48d2f207e47cc0b085670aca45643f285a31fce12e422980cd0706374c16882931b0547ce1a48372a3832d8c5af8b610aa63f4c7dc833f0ee6470411c51f188a62d228f7c55323db33447dc51eb993609b45c251e982f6479e0948d4e8b0b0d741c58585083d47962628d6aa3bb47748f28f9f17dd47962da8cbd215d478e260874c9fe315447f851e186ba1b8a37fc63b0dfd335e25f8cd6a02f1d0480b508da22e42bc19890e50286051400d908ca3bf17648edc34923b547768ee91dea23b42bc0bd833121ca44740a151dfa3062fba8eec121215e0cc4306904f22bf457c19151db8aa6476613690fea3af175c2ec8a88a3ab365c31451d386921aac81f51cb8bc632f284dc4b521350da61988369239542661db8b9a9f0342bc31d84c11f063e0484c51d1952642dc4c650efa1de13fa8e7c5ef0b86380e27a8e02a39b0cc48e5c1210645451627b9144a393069485a51c782520c8a8e2c5d7019a34bc399c7330909470e7f09104a38308343a991988f0b17343c24def9bde13fa8dfc25501223f7a8dec2f321811cf6229873ca183191c86051bb8ee61dc43a98f550e1e3f1c20d84b50719236e46d8cd49ecf0d9c2f68f66a37306cc0e18024a36f17c40f384f507c614d28dac2890bb219e28d9c3070e853e7e2e08f9ea363196c38151af88ba32e28d6c55322a23f9429f51ab9f220b1a319c6331e8546a60ad8d6a9bdf181c6f74f619ec217f2362c2510d891cf62e9873ca1b308342a7853ea16b42d4236846f21b1469e2fb8f619ec2346a463c4a3092e231a696cd2d0eb542f61a485532179439e08e85a309713d9e15090e71ecd36661368d98a22f0cc400f9116a2af133466b4c7398e6455c63e51a5851202cc15851a3866204a47cf85c106b60c8a8c6c1a52319468608a81409a870c246a1519fa3323f94316519d860a09e28cdcd2f1f5e428a4e1c5d70bb2270a7f1cfe32333139429f519784da367281dc55f207546560d282370c6718cc68d4cf98c1a33e48724f8982523e227cfc12906623e7c3a6518382520cc48c14749834a005411b86338c661d228c9c2891a8306946a047078e0e0dca8c8ccad0561463e1428204a31b0a246d046a5860a1a928c5c6fd07e146262a68620a30f05040a1803d0189461609491839f0a3e7c7c4cf890719460625a84848e0f) (ReplayFast.packedGroup 6 0x498e048842d1fbd443e27286070c5e443c27f50198aa6498c1c5826521f914f680c853c9a1f132c38546998bb21a62348c5d91a1e3ed2025c04b0d210f5e218839907ad48a691487029da33b441678efea4bf022402c434386860dca92ec1290b820c8a926c1d70a3d48ee094922b86620c8a349c43903021a4a914c6f1243f0a2c18b46678a36199a8dbc3070221333666685f8a35303a40738e26a3230a2c2875089825e42226bfc6391afd45ae148834105a5443e8cc819d041a091a885c5490c8e0a042c750f184ca0e1a03ec18100fa381a649c5d51925218e31e8862a1270cec90f5013866643c27ebc33b22d537de3048df69e17152c7eb41b98a9606e2783c32d24bd014e10a80529b070194809434d810e0d32349c51b0d26360a511c63b14453c1601b806098430ce46104ef38c76136a76fd1a9096139ae19490df1a8d2e7e19c8620954301141e14a63829a384a392c7250bf1288e26084dc90c70cac8874787a322492a3a5c2a5054613bc8db8d47221648b237cc22704991ae60208045027d01be2a3806f0676071423d85bf22d648e22c3cdd91c8d14a606f83eb091d141e916923a85cb035c173420981ba1d3c2e0878680df151c2e3806f067a070413f832508f6093c2db85bf0b621be20c7c4ef0be2079c87c4137866e05ec3a140d9864a11ec27883c2810b16fc2d882e480df151c0378d4d01b24494898832909e202143228fca81b303642a3806f065213c46a69131026e063c062809d229e0fac6da8b9f0929063e2a3806f0652449489884f1010a191403a8862826f151c037832503f23c3206cc54700de44c419281f903f60ca427891250d72021693f8be480df151c042864501b2163c03785870aed01be04286450a8e03642cb85270b1e2a8486a8f930eda171c09b928100de184c1b6830d00260824105818f0a0e0aac2bb85290b85184e19b817b028d04de04286450a8e0364293858f0a9e2a8486a8f930eda171c93c81790c26136c25a874b015a011409b83c3004613c4155847b0b8606742e58bf10c4e1e2436d82b514011d2e0bc86450e95112625a84da81b302147c984490a4e0364940864510c5252e1bc8b6281b3151c17c80d9078613c423d81fb0d7103660bc803b008a036408444498a4e02143228f93089207ec0fc86b92502218e0b7874b89b6055409f46b98c8a05e4088858d82b2136a2c5c34510c511262938283010a151c2e38db708f616dc2df85b109e61bdc0f5803b008a081c186817924b9021604284490b0e48aa224c0850b0e149c22445878a8e36dc27781e72506071c35c44498a8e1db422481c703f20f0c1ce8f0d174217cc070848e8893151c2e3847b0b6e16fc2d886f7008a15dc224874b028b424c0a240859f26151c3b68aa10b8e161c2c5836d0b1a06740e38507036a0f0c4a582ab073a004c2e185cb010a288c5b68c7f14c6466c34c84b5018e4932042c5470b0e2a842c685071296162c1b681b5038e0f0c1ce82250af248a47838f051dbe3bfc03480510862096c7798527089249a47358f0b010a3f72914c1fd08924a122c6c5c70a8e36dc23d85b70b7e16c427986f7007607ac102458b8c8e48a22c3c5470eda161c283894b24262f922c3c5470b8e36dc23d85b70b7e16c427886f70076162c2c3927c8b1716342c583eb250b01545c8458d88921632941c5f10a692a862e3854724de42ba531ca63154106e627981b908f506660cc8226a45711249155281808a031293fd14f004949f6224927b8aee1632927d24f171549e60bc87810286182c0a99270a2e311242c84c37804a049488c4bc58be645c20e7cbc5186d06ee0e781ba99730a6465c501f868a407c8454137808a04dc1e183a1070908ce1098232a4ef12fc939813309b549d624b849f165149ce25f8b02a4e3108c009526f8c1a0cc43c0526d84560dca935c22b0d8540062f790009db718640a34ec38a8e11ea69acedb1a6a3b0a934cedf1de608b4735526782b60c8a932c349068a2462904c345062d27361a089cc824f049c9044d6588b63592931c33f1eb149860238328a4bf0a6c161525d91a204fa92dc39f0049496624f8ad8a4af12d46e65255884a13c41cf8312a4a7024c06952518a7608620efc02302a6077c00946dd8dba0aba0ddc33b0375047e08f8141029602aa91ed23d13711dbe2ec876ea49f2c941a08abea49b122c5d0524b868a0dd28a7c463024e453a924c42106ad1a6685186990edd491e09183cea45311242cb4d0b8b9a342c7dc41bb837648d49235217a42e48a2923c0bd058549161a28a36a4870d145214b1f86822c7a920c39d246948fe56a821317093b2677b8ec904563b8a91ecc9d04262c9291dc5f3200148e623d85bf09e213cc1639237817a009291ac29d053e0092916c2a3245948ce0ac8110a463035c085522f9e823c6c3128f3ea45b0a94012522b8aee16427e6c6450f023f342c7522995a60d3c52e5075a0ea0b8a913c14d244b054c0a05203824605ac0a04b55a4062d52911c5f308be0a942e1521d82d6051a63fd21d18fd488606e874f091611741f542e181ba0b8290fc0bf05912db65b6849f1659487624f8bbaa42b40fc90a8628a4370d1418a52198682222a90bc349242b0d14523521382460e12908c6730f15028605080a30b85475e2e691d6a41f0d244e0520d9a3a))) (q (q (ReplayFast.packedGroup 6 0x39a673590df0e76351c8984e67a1463ebc81f4c1d867248d4163478f86661e3a3b2c4ef22b5010e199868f00863ef2178c29905e2030416245cb97ca0f7e60e87650b9618ec26483de98930cf40a04c4589ea0f9c29747658eca30762e68bf08fb30ce43ec47078e0e15fa5a4c339037a1ba23b2cc1d0ada31243b28be48393072494f4a7f82ae122a3b2c5d30eca29fc53784c51a2a2ce253fc7650ba2174c53f8b4906c231143ab4cdb84263b82622c5d10ba60bcc53f47658a9e17442e985cb188a10f42be87650c9e4bac66d871f1a01336e1b58a7e988b132466d4c1d8b9e31142e785d31522174497e8c1c989335dc62448e58946239272ccec51cd239641158e669853185c30f838691cb126461448c7918e23923abc649066e1d5a71fcbb9080638fa336c4e30cd9375612c8dd4a6730ce414f80bd0fb12e7e2e48b9ea66f152c1895335811a3f727dac2d508f23ed234fd2c70d3e41ea685c34f0522033424e8d0a8eb341ec1a781150eb21e1290cc213258d42a67dc83490efa3f4c327854f21520dca51ec21314793dce7b981089ea70a243fb87731ea53b762a581c11b6d194621686508a5b0234296458b8b1648641a4834f10ed3b1e19b838a9d8b3b1476e822f1d8d3b16118822d1d894cce1998fbca53f0a6c94f452d84ae40e2292c5250a5a170a998cd8900da092a02bc08701ea015a928c25d24a13ca61fa86c8832f065c1134e438116012a008c01103b108862bb8571084218e4011822721d208826eac0671ba909ee034842904f538e6198814682cf03fc1b8816697732ee471c83fd1e512ee61fa83f91c85229e4538bb8a65f152413f930687770eec58d834115654cb65558b7706822c52932d26514aa0d3c565526586920d1451f4a4187760d241a28a40a49f493c48d8931069e255a927d265125e0d044a152198b164864450458b8b1621d290bd217249d4cae7a88aaaa6534c845299327869e2b22837c32f20dd2126424899881c303846ac46af811a1aba992ce171be2146c6c2532380824be62e392f88b17162c4325321868a0d2451e4f4f8c7e3d3a922c34924894c7e2048328a63b084c98dc26d0d153e9e7a88fa71e954c6604891949a8b351469753178bc6467298ac27f0b1d4c4e2da85bf0a5d4c46109868a8f0f0a2c3c34e4f8b6a393a987c6371abd4c367ff921ea52716c42da9292a617008c01082aaa61306f484951298a920f2a871d0e31ab544660a98f8483b718240ed412d865e04b410e9128825b00940969118a60f0ce40de8246a3ab0d148ea924aa60b333c9828e048b2f185430d8596a60b0ff46f84da9811602246d450618ba6418485153038b3e0aba980c12921294bfe0bd84daa5fb0dac3714fef9fde13f297dc3c11bc94be61cf83c89bbf10142038ddea5ef10146f24db384c2094c6d952f584a60352979c42b088137761ff83c11bb94bc621486b4a5df10246f252ed89c64312975c4c91c254ba60ad84daa5cf171c1e047258ba61c92972c6f120f532ee1e08cbaa5c716942d5814f0296123246fc4a311bd238e25188e2a5c30f948c1513b82ee44ea96fc4a311914b762f882eaa5b70a2c109831a99a713a42a88cd28e270c2438952d986823d2c1b99083841a420a96bc265221d34ee1b9854f1a754b5610e8326a5a70704968c54b08f5141e2838024a59f17ac26783d0a59b080c102805f0619499e0aa92668277171c09d854b0a4d28a648989d7042628a2965c37104aa00ba399c60b0c4118ae2eb87330c554b266ae849f21c54b1e1a7829106294b162a9853ea58746548cc46e985de1ba2677c13f19de0502757c61d02813a5693e8904986b30d424c88f69c5b019c0328eae959b17bc8a2929100490eee5bf8acd069e295a03fc02d072a0eec03f80588d173d2c1a0868a9c3f0bcc0f382029b2f18f41b183d08b4319cc33a82d50b42121a6a2cd971a892f2e5a98bcb187d3336666858082cf059c36ac5890da9034e06980f501d63a52069ce1f01da38b204cc09901a5046604c811898570cdc0a143d9881230aa1ccc39908620f62960c41b06ad0c5e1488316a57f245418c893e9ca7019c0328e52a32b060c11580ce930721448ca8982a57b008c01082ab0d4d3f7e033825104563f7a8b0c5e722c14aee32084dea573038c00c8060a56f0e941f852b581923ff2959c04d009e0b5a0c9c57d03261a32100c0350401494e80e850d08ae494a958c4c1079d4abe07e92ad813a038a3fbc0b30fed4aae1958385073e0d6c88c50ef81ba0442386c70d0b3243ba386c70d0bf146ce0bb833723654aa602381d08ddb0c140e292a90582187c30c86ed08f54aa62da85bf04c64a9e30b847aa54b48d401280bb05854a8e1ce83c8a5430ccc80982fd029a430294fc32d058d4a76177929b85324a662f8929783ce41d294ac1c509de4a4e160861f08f54a4627a83e70a69189e2e7855f0c4d4a3e2de8d7b0709340e681862a9093128c42451a3a392468a65cc5c919713ff625c81191ffa1cd2946c5591a3d19b62be866d09f94a2e582834f153543c67ac90fd067e43c2944c559194219b42bf51bf885a46fa943c33f03a60b8a942c60f0f191a3e199868ea5070ccc0e2868ea4c70d4c931527d9fb6412c65052798a561052934c2f502ee01c27dec2ed1f791a3e17686e8842f0c440c6868f042d) (ReplayFast.packedGroup 6 0x3b1a9e5c4c9203908862608220a77f13246b553bd9b8a16129a7c4c5269d36ee5c88dbb171e47fe26091ff23c547f626091fd256136ee6638dbaa3fb47f41c64dbb97222e4c9df8b8f098235ac56b93bd27922e6c5c68b9514c2114c6dd53c988b63ef270ac1151c294f1e0ce8d1aa78b084c68953c389ca4c5299fc5ed267d4f062349314a77f2e3c5c884c1269f18ec9a753bd8bda3dd26cbc5e91b2d4eee859891ca77342cc51b53b78c7218245cf533f86c24cfa9dac19d1f5d4ece1458cdd08e63f0296bc66125ae15fa99ed0b314c1352e2a48d4aa0630ccc99e4dbb8b9e138c1488dbaa05f13147d4c63b2062153c81787288bc317847d4525d8662497461d51098eba457284cd09917813dd626090d89987130466141c9839248da110d1090b4a16cc31e835d226210d419582211ee937f61b08dfc9de7130477952379efe1d3410e8cb89fe3030c91b4fa389d23fc2725c6491f45332e6658e4aa7630bfc199864902fa0e22821c649066e410a9d7c0b31f894eb625a901ca757114c98a53a9822a4daa9d3c55122b936fe1988dbea74b3394334925ea74709a49ce53a1851217641a4903f0f121e2c8e986db0ce6124416a539f8b8e152c26a526d868249b47a5539d8b9e1544668539b8a964b628bec33d0a96413a768c63b22f9088611083569d373b4474d53998536471a9cbc19d041d2e7e2a48b9ea72b15442be5167808a459a9c9ce611e3d4e464bd849b12bd02a60549138887f155421f857c9ad3056c6b4836ca71f31ac1098b04a48f185426b5037976e31ea750cf2d1e6a0fd479d4e5580c601a472a4e638ba2491a472c06700c601a4731467f8a9219fa21cc3930871141e5e28506918f23944634e979d263a841b88e968873014421c9036a71b182c2e18cb988c632e29c5c179189132e6230802487570eac65c53898aa63c72221c42f0af6110a9c3c4450821436631d8e13029a136a6a9c61f0c2e0d9c6a990d9083d4e162fc87730ea63344115853ea707173c2a890ad19a6431c6688779232a1984048857c99a7173c6694011859e03fc12a80110da5061e0c38259043134f619c8d3ca70316f4810907906ad4dfe6398c76a6fb3de48dd4f5788f20262797cb95076e2ffa793cf511eae40fa38acd670e2a448a775cf2f1dd614ec793537b893e257a9a5c03b07912a265448873092e21aa544c49909462a22829ca510bde1232730d34b20a5369603380631cc10e466d2839107ad4de631e835d1d8d4cf668a836105da4cf20e6c54b039a06e46a34cb385de32ca9bbc2fd026d1aae3558fdaa6eb16d42df85309f633ec41ba46ef86821bbc9b552cfa48a2b72914c14d259d45961a290569cf348a41ba40e1898e038270dce1b01de39e282bc37520ae217a0e6c1cd06510fae1f58db4839b1cec0e683248dab06e48b24169811a09cc36a8168a6e70fcc02c53718bd613141e8814d1a014dbe0af84488e730dd438187050db61dd439c49bb86920d144dd49cd939a27729b6c45b09194dae1a08316a6d33d546744e7d9cfa46a474947118e224bfa798cf311f714d9e0fb82eaa6cb0944041532d9af60d5a984c3450f094996932932ca5ff0d1490f52778b6a16b493b52918b6a49de2dd85c1032d491e2e985cd151548e62ea92468e270cd4389458589f616126d2c4311b490fb62d483eca14f1924853501d8c924bfa794c42b1e5131162f78c449f1b14ac2b84f2386064c22790c5ef2521073e2fa81ce9ca7018c7294dcb9b96182c7c680129c7f0cec91c4c37866230da71ec3350df138de2e890c88d5b186493b401980321ab26b2c60b1ac9073e2e681ce892b229424a44278956109a71ac40d01a304147824011a03a41a400880d0977338d45dc83ff07f60fdc71b4e359c7e38d420284011c7938d679084071c6938fe71f8f2287db16c42df85b707d90f161ce83c4a6c7153c881536186824d5a9afc67305a54cfe179863d267d34a62e38d28870f0d841c346b788321adc20b535d867a44a2684c3371a114d6e277911e83d307a40cd53598c82098a9abc2910e554d560ad875699a333442fc51a1815a4682826c5ef07ca413282ec1e720b934b62ac85d51a594d4e18584ae9b47193c8f940cb819619624f6c5c71b45127624e89eca6a345ac3408f4a9e63415c9254e3f9c7e3cc2838c54b066a09f4838534f8896135a9a6c1a51b414d2e9a58c950abe32629a5c5530ab23242829cc97193e154464e407b8d66414c03d524789d2157c28f44cd899a491a9a4c5ed05c70dac17144f789ee089a3a1c335218205343a153478946234a942c4e3202a4a146f350178aa6405c6ad476b8c921daa696cd2d0af919b62ac866c914b127c251849711494d162ac8fdb250a147a9a1c0cd05ad251617b8944a6830cc409490e4a67f4cf41e84fb19f620b4a3bfc0bf0efd4c5614883829bb7132c6ed53038cc21b7a6acc1a50e821b6c98184fe9a3b34747dc4d4b8c7e4c5266ccd591a96037c66c533d8c7a053c1c4533b8dfa0fa297ec0c3017a380a6b6c6491ad9456e2a991989a130bd468451318bd20f42832c341069e2cd20bfc17f20ca015a01ec143007a0502824c2132245028e05190489a2714fc6898314a0830a7c07143ed8dfa0fb27dec4c3248d3ebe18190929d8b1cec19041c9818607220dfc549037e4102735c0c3253d)) (q (ReplayFast.packedGroup 6 0x265c8298b0aa7ef02b46ca8aeaa7eb1b643728f949e130cb478493e582a63e42909ccb924251d9e2e49177067602fc7d785bb0ecd4c265bb8c89134a2c54829c2131f4d31162b98c449a4b174c1448d249e6313345c74a3fa7ca2a6a3e7c32d27322d6a3e6ca5510da1f3c3e68aa5147e4c2479890531fa54fce1b6817120253c1e16c8b0e9c070c0c2e4860d0536083c78381b3038602ec7018baaa79b191c14193cca7cb335c54753d785321bea996c5bd09824cb29d6c33d13d90b967f48146821f035c17281f1021d43e62778d91073a43e26bdcd7b1a1d482631d9208a25f0a1489750378bea417481b5377822a4b6a9b6ccb906ad4d1e0e286e8a01f1c2483c900ea61b15cc88152df838e06d401252c1896a4b02967cdb70c2e450426f840926b51b562a586d4a4f7191493d52c786761e02935c14b0b19497602f82f9041548c624b8bd69d7302e491845298be614a2742c2bf15420c92718ce311d0a03c475c43eb89e20faa904c5ed06d613241e84fcd84fe152419e8fcc9a3b3ee43be864f0ee61bc41a28d1d24d642428fdc60d2779479e5ff896f1802157c2748cb10a7e084c57251bd892e4b7a465c4a3092e232a6bfc54f1afd1c7e38f8dbe9bab01141e4420980be0be4877814d029e0822195c32b06b246f2510cdd5144105b60b68337024630ae01e80751855133622d84cca38f02841634ba3892e2e8a8d9cff1028d45ee32291fb06e9215e251849f10ad44ce24f8b8ea25f011c899485b892e128c42d50db8b0a301a33fc27f0cfd42e624b9346a15b05bc3bb508f8da609da842c127230d1c7e38f8d949bfb0bd46fe505d898a4362807c4bf21713ff626184da85cb0a941724cada11632b48484f8382de18ec26484da9d130bcc741c35f0ead375658293af11b936b61b38dbe9b070d64179908e9adb2dc45568b769a1b0d8468a815920b90bc60e182f097670bf4783829b1f1606cc0e185c90c1a4bf45d5c0a321b527ee10692c48ed711748e7423b97562e4c9f4876b0476258c7c489fa84771dac9f48bab172608ec5d993d699471dc47aa87730ea6456c8bd8aac8ed72e445d5895f047618343b5817b23ce2e3a5d9c17b0c9217349be84df067e10f4763826519992eae11d93e917562e425d8d3190af92eae13e8ec7067e4df25d4c30726a92cc62a68d6c965f0c1c6994b2b85360bf461047fd867e4e6211dcba917264fa4530895f0ffa04a419885d310be1dcc3a98b2b16622eac19f925d0476106c106870f165d2eae42f87711eaa2ab45974b2b8ee23d543b987530db60cc469784b50e9a3dfc7c185c1041a106c8e3870f244e02b44facfad14111ff6595885f0ee21b947aa85d3069240fc697843b175627d43fe8de320c2197c89782711b592ea65c9895f171e04a458191571d061612581c3312732056c0e4495f81922e6a433c4bf26d91c2e32284da898f074c2a791ba819303245c8448b9606116c245870a81930324744886712be2b5c8d98ba9092a131c80e4ba9a75a328a596c41b0e11257e6dd8add236622c44af829126ee27f47a980b317522ebc15892730db20454986486781923a246dd8867146d257e19f82831d8d219e53591b30b9a219c9bb89be8ecf05e40a38dc5201d03265308dbb20ca0db474493e915ae4f945d88b2d0192229c5d08d0d13ee257c3c487671765257e36d86f1214a422c963895f033a08342a4833d2109343606480bf1a192ece14885d30dce1dcc3c4916b05aa42b431481d3018e4b3c5d94d0d86063752064c2911ea2328c7938d0d1b061dcc21d8d0b01921bc47fe9208a7cb2b5c7448dbb20ca29849f493e5164d4fbe26d84bf16714f9632293e502f2495c26d4d8385223d446518f271e6234343b9877d08761bc432792c7241242441288d82a7cb4f9425188a2a7cb1914651936f1e61414e21d856702c2439a245c15120a6122a9d7c4a3275d219e9f293af10cd4fb61098fe29b0702346c153eb8426456a763c64902f63b1a85bc2fd1a793a267448b9a9a6719246994e8995ae3a245c98a61171e4fa414890b70b9a11bc7e089f2a16f0d3c2e68fb90f0a1dcc3b884b50de21b9483d92c7022a0f3c228931509c613944f990b70d0244ba9f4cdbb17393a267448b9a9d070cec5d093ef092937562378e8285b30d3c14885cd1e4e3d4416c87730ee21df465186f10dca193c21d92c705a642440468dd49d130cec5c793ed1d124fa49f588a702ee02fc17f93f1828e3fa40894e89a7da36ec832836d1d114fbe05f817902813a2625183c1114602fc237846d1d114fb656b8dbb27da2e74530834f26fa2e429f6cad71b7641945cc8b9d1f723fb480d87730ee21df437886e50c9e17345938a61258e47cc8b5826d0d014b5e2a992d6a7d74fa479188a6a7d34d5480e82ff097e12529f3c78915594f962518866a6ab4d5480e537da75a3732967c54f26f944ae0bc912aa48b09b48f95065a48a419452546cb80561b2a832d24520ca2b02922d2cf0682491453553c586824f129f1c15506454f861099198a7bf15c420f46cf8d9e4d829eec4e127194f6e109870ea7b318ec22584dc9aa717b46a94435899215c421a533f82a64baa75bc337267d034e0698eb6a7af27dc66f895e9b1b07946c653d582d6044a9e9c20727a300ec03053cf84da334299dc53521f24c2c99d53cd82da) (q (ReplayFast.packedGroup 6 0x17dc3b987411aba2d9457cc99320a62c12546d46b151a174c2fb87730e822be46ae8c4695f32d947d38b0495172a2c70185e920ba069c54583031b76127c19d80bf1f5e0674a1483e71c322b36a35921d151a261c03585d3046e43b42fb4a8b95e2069c545863b24521a8c2a784c50c7636ec24f84dd0bfa10f46f94a8b8bea229c1118ef128d6122e265848a924b129445b41a7a53a069a05bceb31d1a3af405b8e46909f137c46341a7834e4ffc427805f111702fc89d484f85fa17d4a348f0c834f4f540d347fd8c9646220d3c9250bea069c1bc8e630ffa2a242c28aab14aa249c8f68aa48ffb1ff48e48585134a267ca2b894e8ffb1ff45d385850bee32245b8877d04da368a3fed1810b0a17dc3be864f0faa1f3e7f69457067e1f3a3eac33b16ee09b43fe8c5686f30a6c19d83e52842070c7c88f09024a01b456641a7924a0fcc28985f51ee60de454481a7249e24a47f6892e834f398c2fa8a890bee1df432781a71572290c217ca59046709b484841a79cc617d454485f70ee61d4c0d38a5f146a4fac52a41a79cc617dc3be864f0ef61a5c3bc86610ee6196c13687f31e9a45748f7842f0aae21d452487d515562a2c11990e31f36069c0cf8473076a390c06580f886f3398c1bc924f239217dc3b886e511163fb44bf893d1a16213a445c9571286214c9b0898486f3398c1bc8ba70bee1df43278439159e226c5a88d0b170910e6136837323e62c7a1bcce63230217dc3b987711eaa0de46b68bb116ae13949d58ad486f317dc3be864f0ee21cb43bc86610ee6196c829826d28ae0de43f98f4d22ba2be44459309011e155c06690e30872374a8c0c5f516aa476c85c50b1868a3fb27b9c9251b692d663059188924b0cec578892500be02fc181816b1ee51dfe8bb85c10efe053c8584af186761724a3290ae924b0cec2e48b5928ca249246ccc1f11b24d845af497b95e221f4229897aa1e71bc46f491f127862d6a4bdc0cd23023ea2492c2230bea231c778897b124a2a724bdc5f5118e088c77885d30bee1dcc3bc87710e821984372872d116e25ec9c790f304260f34a228af2a71f2da46129361161125ee4a6893926c225ea879d38f0426356c56483b121e63d32a35c987188e084c57d4b599fea4dc454685d328d617dc3b986f1130e311c57d8de916b151ae9b884a3116d4dc631d9370a58b17bc88f4bb18ba617dc3bc86610ee61d4c8d384e51fda154c8f792c5069e2ec2a34c8c707ca17bc8a28768a3570a6c1968f0d1d4e4abc0a891aaa8cf1724a32c54d03b5518e1819418a8c3154c8ae545f9ab6181c3bc84a30bf9298e2608a63144535b69328d6c9b6b17bc1f28db4a3ef0c0c91a91f6a8bb11342085453804a46e4a2940a98c22170c05080a8a8430f942f7914528454d2e0f2934a85af0f942f79145175502be05782d689db23ac44b916311e10b5e37280cd0e560b5c0c0825f01aa1acc28584ed08ae143a3b4d41f05fa3e2c3b481c32841516e59e8be728b2515c6035459824647f2a2bc5531e4d51567f8945383ca5146111819a9a9f136c0aa8d4ea89f05bc26d47fd8ffa0dca952c47508a62f6a8fbd2a5003e47da6c7c2931b1d320e6428c83191a51362af8f26a89720e438d8830a89316fc14e829f1a8e45caa23c47508a62f7a595c2fd066617240de827d165630849488246a88b03346e9544387c610526dad11f1b6a056481040c1838603043c7534b843a066a0e3c1c70ec94b3622d84bf2161233e24b84a3119d451e8a385ef07ca4b349a5544185220c6aa1fc4971865436626490d89b2f13246cb543d866a09f4597543b892e30ba74cc5d10ba62a1a089c113013a0442436c8f110da0d2444b4d8d843a3632717ce9901de38baa1cc3e515994b361d09182a0174b347a48246837f0cf403981be9483105c20c83e3079104ae0958c3b071a170493345eba01608121ddca410775133e2f58157099e1232a1bc4cd17c91bfe22286fea81f173ca07527b888a49ea47cc4a311f150d6154832d038a439404f929ea8670a6c6584b0d9bd22c32a18d309155528f625188dc924b28f449253d580be0c0c05f93d4a85f29f4a16942f11862f8c9b08aeea85f297c5ab8ad526ae2282a16ca7d168e0d045774877a49e21dc8548345147121dea0d8a4c90cb21dc432523fa47e255aa15ca7321522cf2a14d321038606cca0e4a5397fa294c927542782da2f92a12c17b0eed1dfe181877ea8470ceca0f82c7018650860519182a83f17048c1532186761bec16480c32469294e990941b14a5507619d8ff1246a0b0a53fc15b14fd419e3239067218121de44d8841243221daa0cc29b27cb0cb410793e52831506e56192191681506614d832d041e3e3c11c5417888a45ea5dec6a7079122a62fa833b1bee2ef445484a30b0950562a39413838a38fc76185bf1fad504619c8549265e06f413f8f49049e081410183030069503e2e885d3150950366048a75281725c459f905315cd37de6fb806ea233446411c53778982502a7e2ca09122a27bc82989da9343321455389a11622414c5b94d779aee42d22fdcfc50bf602b43b981410de24ddaa05c1531c2550260e28faea80f253c5b89219159550161ce935aa80744d419d829b2803048487253ff85fa4d529fec34915594fee30f8179145d4fe621e876296d742bc63b8b6b153e) (ReplayFast.packedGroup 6 0x17d4064836d07822ff453882e716da0b42173c3491e010b8e2b686391ad212c20cfc0c12542067a133c14f1ad5067e06085c90bea067c171860d277e099c1738445092a46ac9de842f94e62f6406688b885cf183432282e721b64ef4a154267833e0304171860d0b92099c217849f277a455c5f3442fa2ae2e3a171c0c1033e0b8c76f836d0bea0ddc222849501920de61e08f2d1e360edc93243779cc6191417385f70ee61df4378864f06f221dc7e9854f085e1e142c884b504ca13740af8377149910be85481a686f31dc4372942e85cf17d45aa90b91512135c1a4925685c7144c23b91e504ce17d406483c1093e0b4453e85cd0f9a4b2453b42d186da174c2fb87730de20b4417181a706923fca171c8a515c90b461b69431285a3fca133c3e5088a451c20841a7a836251a0cfd0af018217d4a1b88c71dbe398c1b685f71e361dcc3788a5282c33af41b88f1a818303046aa8160818305840cf80c12762056c85340c181822fe20cfc1610182067c74c81a704ce17dc3b987410de2518c4d0833b017e3ebc0bc819d0282346c08a8ab5163a4dac5c04267a8763a6424b846d19ba30e20d3cc2716d5067e0b080c10bea380c0cf8d7726e236d411d849f05c626842fb927325921dcc08a8ab519364b9458e419f96d60c0ca1483e722ee16fc96285ef0efe40da0b0d29d0182144c0d390b506f2233c2fb87730de205840cf93ff215d067e9ff82e682c342d446785f70ee61d4ca25877d0c9e1dc4372819f0b0a32346428aa716e623b46178f2720b20d248f980cd0aca05843958d8f05a1067e85a88cf0bee1dcc3a9944b0efa193c3b88f55134210bc55a87d114b621c44958a87148a2af4a2f91a70872369c0cf909107720ed414b84b704d6099c32c442f8bee1dc4372842f0a5a2c7416c8b808a5b17dc3be864f0ee2337421c83b9076a0a44149829515a21fa42868f2720b247cc2b2852c8873139466e84690a1d10be4818b89187e4d84591437986f20bf42f7876886f3069c06085f5085e42bc1bc8cd70476127c2c28c52885f42d421784cd05c510be251846d11f6337447642e7932e31dc54f8c7d24322c2a0d3c8d90182069c21785c905ce233ca2c82e2885f233c5b542e7865a5192171cc5f16c22a545809053131d069e0d3833b28cd069e2fa81a7047603044928b6a834f0b8c0d382e70df5069e0d383e50bd218242e481c303e2349ca0f8bbc85c7069c1f285e9228a07bc173833b05c50b9e1f285e9283d0b8e2e482c71fe213d483541a787ca17a429a85bd2305030694e80c081bf0a642f882ef03ce0b9c2e480df235e46e2060c2e3034e144c2fa823b018210bc21c84a586660c0c05f912c887345e421c8e63093e2aac51f8e63148510e6731917908720ccc24f85f70ee61de43a08661094a1924597817d276209942c0815b205112966378c7909374f1c7d744399cc6127ca188a8125922ae2217c0c1034e17d411d82e30b92144c3fe842f0872126c5988e630bee1f3c2528585154912963bc86610aa6328c52a915d124d126e2fa823b08724ffc50f44399cc6126c25288d311922334651885e885f17d411d886b27fe398c42385f70efa193c555842f108e2aac73185f70efa193c3b987270de21d0454583b71f9e13f40ce8a8d0b3a11d4056833b058e17043ac843890d7211c9ff887488732b3c21c893c908f126c25288d310f621ac42388c9119a0a441a782130aa6139468947fd8182069c2fa823b05c6144c88a90af1cc617dc3b9874112521ff41b789d9153a357454d49d993b230945848d0b11c127665d8928b1fd924a673185f70ee61d046378d5d18f11ff673185f70efa193c5558a9d16d20b6421c89388183069c2fa823b05c6144c3fe89291c06030424f89d90b9a29fc5558a3f947e2a92555cfb90ee61d4c2e68fed0aa647bc932924f233209bc8d3826d0426465253fc5cd14872a2c51fd3b51f9d27660608e0328622a044ec8ab881830ccc06093b123ee0f9c53f49298ffa069c2fa823b05c6144c4948bb3093e287c3e78585147d1f3e2c28fb90efa193c3e7899f248a2dc250fca1f0b0a2aaa50fc5850fab174c2fb877d0c9e1f544d24929893e4ffc49449d9949224bc1098a99165a2762494c47710ea3ee43b9877d0e82193c50f87cd1aba10be521842f12511f3693287cc943f21d47dc87731516287c2668a8d96be0b6457f4a8b9f721dc47aa85cd24ca35b47f68f0690eb50c45408ab910ea0edca2f4a818ba617dc3b9877d143e193c4d9843917091ff60d385f504760b8c2e48a81067645dc05f8faf0b760a7c8dc83e70ffa05dc0a3844707823fa45dc47fd8bea1ff2540c5ef15020bf43b4d42900460f9c3b44a81a15e0cec17181a70bea229c11d85c90c962d6454648a585b2501a171c5e9114a0a640f382ef05c5229646c88a492f7070c02282c891b318f43048f9e914b2bc42f488a511b20cec05f8179267e050246cc8a51516069c6dd88d9067602fc7d7819d24062b3246ccf471e8a126c82d9391263a2bca452ca8b0bd2069c6dd8a81114a3dd446c8a9314e6311c88892c891b3174c2fb87730ef21dc433086e50e5a25ec46c92c921e62622623c63b07be248c2fb8b1f8efa193c3bc866104da34ec8ae4a819b7624945408a9d0ba617dc3b886e5271e22da540cb1f15362a049644b1f8ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15841ea851c8ac713a42b1924c8a632a0c66f8920889b32c4226452f930237a457b40af901a27ac44c80af169d142607180a5023d137661988f326c22c5a057d06d015e36f2267d08701c508062748cd30aa24e74106851f04ca09140e9820087d713bc1f5423b8bea08ea064c5f50191110e048844289630cc49cc448b8c861c4a232c021229d11366dd8bc28767019472a40cb809a032a1c6c5d71f69026e04d925280fb013c03e43798bbe16820b3c08d02cd096e4658c34842f096c10b435ba6f62662173c5db1f4506ee0dd932085c749b458742d79bd2274a057c0310dca0a2495980ae859f012413dc5f504cf0c347864259944e271c512945713d1035632290e88127282c4f089c128ae283a045c4a3093e2232041c497094621ea024c0831e46020c0de8049253e083c14d92fd01264d2c7f8808b07c64bf414d860d0b9217a429a86a704cd022e0418edd037a012494f829b25fa4d2c7f880930b9239ac05e808b041e2d245818e6301aa0ec45f38cdd17d503561f192fd0846099c1d785b30a69024e0418b49037a012494f85c9053639ac05e92fd01164ab430683391dba17d424a8ea70126152413f8dc5049e2c0c01a81391c8e3af407588d481270f042fa84951e5a0b5c11d408b8c1a2eac6c691ce8093020c0de83390b92012459582fd216e3e2c13e8617252234fc09c838e8093024c0418049184217042da92e10106012461085b5011617d486c82428117020c024809318420a7404580d48487231c78640d59842090ca1440498126020c0de94210091022e113932e8093020c12c808b012606f419c822900920b1c16785e9055a144c2fa92fd04f614d4463907901aa2f940ad815307190b3e80482ce8093020c12c808b012606f42e4929105720b3c72783e3183a01740398048859f3b7c2f48b4903e607dc98384150c2e3e346b4841e84f717a430485c9017a4bf4a2c85c30a6a0f8c2324277a6ee4ac212cc08b0126020c5a481bd04520ab428985f506da096413b932f0cfe402446380d484ef020c0de8339058e2d247318229055a144c2fc87711eaa09dc13380d484ef398c2fa88cf21722a245d393fd16a9099e0f281f728863fc212cc0831692398c1b6808b012606f411485c9055a144c2fa9291265e17e43b88f5504b24dd406a854f21722a2481f8b5484b30ae40de81f31a7e01cc60e824387c603062b993128117024c04181bd06723b742e485f5018218242f4808b058e067e3538dd481170fcc0de83391dba17242899291033e393c1f1840b081241e41e48041049a185c40288c71db23bc479c8e471e760964045827a833f3b7c2f48edd03e607dc69f80411482436422640c181062d2476e869b01c60ec404985f51cc60304997867f2012231c13b40c181062d247318edd0d36038c1d88093037a0ce42fa85f90ee61dc43a08f5501820b1c02283c907c6067c13b853321722a245aa854f23d5067e0de8339058e01141e4839f07422d241b6869b01c60ec480481f3260e34fc30b8243026a0e145f88b3917ca3a5c26d842f096a356c6978a928183172494885730181035676c8f1b1d9a3cb40c0825f006606ac6fc80d48127020c19c81bd04ce3b742fa82290b920ab428983c1012630842e085b52522067c167941f20f20b8c45384cf0dc50b3e0418339037a099c0498d3d033e308414e8c45018650720cfc5f502d5024e0418edd067206f41338b4904520b3c049934f033d0b8e7968ecd1de23ce4019818303561aa435e8ce524a2373c7a08f8d1db1024e1e085f5019212547968ecd01260b1c9568ea705af0edc217409380661724156829f25220ae40718ef11d1a3a9c0338183012601340d586a907661422167c0831dba2d242fa80c9093e0b3a168c1e50ae646ea167c36d06f109de1b68ea71db23c6c167926521c629649218ab884cf152413f85eb006a093a060c5bf0b6a14c429781f3248201cc69f40838182502406084ef22e6099ca0180c1038a44fc0418267253e36dc30b84ef22e60ef48578ff103ca15cc29984091009099e04180c1038a44fc277917304ce0bf43c18fd125260114920935a84cf020c06081c51b6e187c9a3836d0bea13bc8b98267226a089413b84951d9a3c6c778924f045e149c73a42779b6e187c89f85ef280a2a841e180410289099e06084ef22e60ef40e28db70c3e5124a2a82c6810717a406081c51b6e187c27791730bea020c94a82c9053a5124550839d284605ae24a8f0c810717a406081c51b6e184427791730b9205ac041829b253e1a9c550408382d617a406081c51b6e187c9a38617227e13bc8b984fb055a17d4111826721f207cc0fb84951f263bc47668efb1c8e038c033818304a208ac044802b1d4e06ac04186550a3216bc2fe86d30cd61de413b80590cc210fc6be4267833e131491493d8833f122c5f2416b8bd203040e28db70c2213bc8b985c9038e0ef40b5829b253e0b5c2e180a11f0211920b5c0c10bd213bc8b983bd038e07146db861f0c221724a2491c728a5030694e80c1033e0c0c0b5833321820d6c80983030666430413393f282d7067c1819419033e03043b380c1033e0b8c1b685f505a2398c05f8faf033a05ac5d085f71d1a3c6c3b992650e8211cc281416b9f5e070c05f833b0606017c89c815102d60422168c0c1033e0c0c17185130efe) (ReplayFast.packedGroup 6 0x4c542428acf096a07245af402f805e032c052827b0092047c0d6818d0bea06aa0d6c11f04f60124a0785f70ef2183c3b98753014a032c2a594110396080454381ad1509080653a854b067217242748e3705ce157c55e81db153d072e5328a67035b4e748918265041a4c1a08fc27b0092503c2fb87730e8202940658a611aba29ca052c0cb005e3d443bc8661023e09ec02481ad038a072c052820107ae2f7a100cf510ef61a5c3b8872d0ef2183c3b98727059a174ca058453253e02b410088bb093a121a166c4530ba60b32052cf510ef219840528b99274e2e52052c9611086256c0528962839709ec0d681c50092047c7a887790c1e1dcc39385d30196152c0e5847b0b7e13c474287d884e707140574201819a22fc17388ba83970ce40e282c9039602b41d8944704024a92057c54b015e11ea0d6c27b0092047c7a887790c1e174c065823b2592300c1e08f2d1e5e0b9c5ec411f8bea032c13d811f03570cec6fb411f823e09ec0248f510ee21cb42e980cb03564b245ff842f17b20f4c6e941ab86761dc47aa87730ea6032414d8585089a22a208fc27b0092032c0de827f265e083419c8549049e00d40018f510ee61d4c0538bf5173e13a431c853f0abe2ff2065c1ab005e09ec024811f01960636a0785f70ef2198453c891f274e29d2065c27b035600bc024811f07e609d4a0785f70ef219843078773055a06b422987c914f235c45398a752746334c9ca838321c60ed41dc8561031a1ad423988690efa193c3bd86971f36032c07c41ada81e17dc3bc86610c1e1dcc1398a828357047c536811f04f601240d5853b08a60ceca0785f70ee635c45398a710706469c2c2844514de0a1c0ce837714c60b1c51184c1211106aea0782ad045206f413f932f1e923b3476c8efb0302094c0ec86b30a3206b40d583b921c5058622985d10bfa1dcc53984e50b0a0e0c4e0828b1471047e0178f510ee61de4330811f04f601240b086f107e60b3c0e2827506d214bc1ebcbdb274e25a21b4cf510ee61c9c735929f215e02b405e8ec50762511c23a945708a22f8c8f18bd4859f0ab47a887790cc2183c3b985d317b209ce3a991a709ca438c1dc8bdf17b64e9c66985511a92060c28e83d704cf06ac2d78716849750d4734416184f614ec08f804917b2174c7a887730ee23d543a98bdb02c22b7c148843882c30cec14d8cb106d22f8a08fc02f04f6012408f816108a63d443b9872704960714a24833b08a60b1c7eb80ad017a11d41d88ec4849722ec19d82ad1ea21de433087730ba613a48159315050e0a54149824b11da22049d38cd3273a212c1068265037a34fc8b6832684973d443bc86610ee61d4c2e991a721c61c6c1da83b9002e161444393a7107d005e11481ab0f32005a0b0cf510ee6174c12581610a7623a20b0c45309ca058498a88828497114c815828704e6114c2e98f510ee613a498a88791172058630685c9277a22da05bc0cd016e410475340b7819a3c34156833b1d4e0544957814b058e07f405b411f819a09ec156802f07e63c34753815102ae4abc0a58161016e07fc77d40a59ea21dc437293610ef2198430785d309d215849d38cd30aa24e7428f8271009e0754362402f8bea00bc052811f1496293c88885f70ef2183c52b84e907a64324290854f03a60fbc67040a58bea029408fc04904cd029688885f70ee600bc3bc86610c1e1d040528b29169e35745a6824b055a0714a0a811f16a502be2df80ae814b44442fb802f0ee21cb43bc860f014a22644468453059b13a481583d30a420b346e940a5805e033416780a4893b445c23a42cf9d4e4abc95c814b1d1a391c0788ebc814b029495c849c805f00bc5264273838a151c057cfd71c7d00be16783f3222217dc3bc86610c1e1dcc3a9802f015e2d3c5a984e90aa235249ce93950a3a10a41eb8091206a1c8c22040af84f600bc88880af167e071427d82ad222217dc3bc86610c1e2d0c08fc11f1d9902be59f85f70ee21cb43b984e9015e03345a18cd3041a09cc2298485262a12d45658f7f16b509ce2fb87790c1e13a42a8851f009e19849ca939d0122334c2b08fdf234d092e4488d2513c5047e274856319a615449ce939503064e1404882730da206b2057c4e9113a225c229856c814b1274956814b1c6100be017867f015e02940e285471d8616dc053c5c9258d0296017867f088a0fcc59b80af167e092c44780cd222217dc3bc860f0ac22cf488890e3234e00cc2fb877b0d2e0cec26780e3255e0294053811e899f3a9435a847301f1092e1258e9d111e033459b424b82b2052c7fd40afa22217dc3b885f5061a02bc6e184e9099e151c86f859d04961cf442a44cf8bea0c34267824b12922d3466f89e2899f215444b8cdf1081092e0668e9d01c605440ab92ad014a133c1258e8701661642017c5f51e1a0c34017853b838a151c7b783bf1c7d09d699c81cc805f44442fb87730e822d9c01783b11ab62d92017cb4b0bea3c341868f2d222217dc3bc860f0ac609d4274802f079a4adc290851d1e7214ec77884cf1d4e0b34229902a805f10540ff81fd1fd23bec766802f1ce909d61568579045206f413f932f1d9a3bec7a4803304ea3b6436981d5213916764a4926f158a089466d45919412215448489cf019a084c74e84cf1dc10b8e171899e8adb4c549c1456189d2)) (q (ReplayFast.packedGroup 6 0xa54149801686d300bc186c49711650b5e10088b6859f0cf413a8df6859b0804447427b8ba600bc13d85f90ee23d5410088b7059a216c9b8885710c234bc81f84b50a9e157c826885c859b00bc2e985f90ee61b6c2378fac84ff11c466e427b8bea0c34017820104f62d5444a937106da162c780427b840200bc2fa8b55112a09ce66b889284970a241674201894600ba0c6c3e72305047e2608fa8805f047c53b811f005e09ec024824b031a08049b8895d0ee61de43b887530cc23d5413f827306ee0da416b904904da0b3216bc92f249e3fb213fccd704fe248c54a82d722b90dde1dd8a4484e7246c52d8a5706ee28d2100c18d005e09ec1258049023e09cc10043bb955e2af41a29076840308a49b8895d0ef219843b88f550402449c1dd8a79147229d49058a7c84031f143e38a5b0402297a1ddccd7152a2a3c6518a98831b092c13d833b0c8a06347068d28831b047c017827b04960e440c6804905b21d543ba8d6714e90b6648f8a73147229bc1098b2d0e1d063613d824b0722047c0c682d8872317246e280d5276e182c1b6927086d32464a308a4885b3161453942d7952a154454842cda3de2aca125c11f14e108062a991ef1fda44148df857c823f047c01784cd17d506360e28ec309e2151c86f8f6f04962a8494f411f823e174c01785f70ee61de437887530cc2080413d804904e60b340c6945705ae0b6466b870924e6106c08a8d4926d62c6a16cc991274e317216bd0af161a266a0c6c02f023e0634100827b009209cc1668b6b05ae0da4a2682d916310da65919053136d0b5e66b8c67289a316a166c02f023e0634100827b009209cc2e985f70ef219843b986f126e242bc5b582cd20a64dac70a8986859b0f5ca0542679e4e513482c91f30aca159c406883526690966248876e8403174c0c685f70ee23d543b987530de2047c017847704f60124139825904ce09fc16682010ef2198430787730ea6174c27485511dca1c542b193950a3a147c2bf8737247e0244214805121ce199a166c95317124864568427f86760a6c66b8b5d19622d8a133d0af16d62d1c5b3928d159109669b88753215e2dac4a68b6720922b22100cb7f07763fb20e5c56f1e1d063608f8547282609ea08fc11f031a174c01781cb0bee1dcc378820104b201241338369190637a4a2b87d51629099e2e985f70efa193c13390af15f109662e985f70efa193c3b986db04fe099c12c82cd234a515c47642678dc60cfc9e4837318a609b44c442018ba617dc3b88f550ee61d4c3788b730402012419d8b6f1dca106c16b8d0f16b5072e08f818d0ba600bc23b84e50b0a072c7a881c9234e438c3b987790ea6183c330871b07220f840248469262a099c2179457274e2c6a217c5d30a5a2c8a133c93b04ce24fa1f0cf510ee6174c87181c90b0a13947e2945708d24c544ee43919ea21de433087730ba6438c2c284e5072201249b88b6b08d24c5458383d7a74e24e21c8cf510ee6174c87181c90b0a13942349371262a27520e5c11f0b0a13940c685d3039617dc871877308d24c545688bb115a90b3e14889ce8397047c0c685d3005e072c02482ce86ef084c38a42cf89ca3d849b88b6b16ce25342a893848397174c2fb87730db64dc40e5418d823e174c017827b00920cec0d582cf0bee1dcc3b886f10ea63d540c682d686d32674a2689a485af2dbc5bb9433280d0b3e017811f04f606ac2c280490ba617dc3b9877d0e821bc43278d5d0192069c167844522f642a4a1642cf8ba616142fb87730de2069ca06944d17f9069e0d38b46859b289c8d288f084ff42bc51041cb93ce42944a6411f8396047c13d8049031a00bc9b8811f17e50636603944d17fd047e0e5802f04f6012413d81c90ba6438c8d392c909ca3d443bc833d045211dc08f82cd04fe15240c6910f173a157c79742cd859a303ca2b8c0a859b3d443bc86610c1e174ca2682671831047e7a885d30392438c8d384e50ef20cf4114811f059a4dc45fa42cd9ea21de4330860f0ba611dc133937117f1099e019855119a64e5428e818304ce3ca20e4cf510ee2174c0e441cb83962cf2100c5d30bee1dcc36d8897234a27a20e5c27b009200bc2e9847703964b2459341cb8ba60fcc0e5818d8bee469c0c690e2839713942e985f70ef2183c5a18b3f0aa23b941c8851c83930a2421c41ad9c32294468741aba6e250da0c6c3f30ee61d4c3bc81bd067209fc9978549041a3d24887870f040608142a783951f0e103476c86931e69047e13f85490c7243ac88740cb8b6a507c1f09234816f212c6f48880814b0b5c486402f814a00bc53b40a5805e2f74017827b009202945a088bd281e17dc3b884530dca4d840e28ae9253e39ac05680bd22a63b12052c27b0092503c01785f70efa193c3b980a5023e063405b80cb0bea503c2fb87730efa193c0c687710e5a1b940668dd30356161464083d3177d06ae4af83d309b906363788c3312fe30b42718def24da161457a40b7805e09ec024940f014a17dc3b98453016e23cc47584e3262a161444240b784f60fcc05b411f8bee1dcc5bc8b5116e2138c22993150b0a2b3a065c8ab11e623ac1db8d72814b00bc5ee802f117a00bc13d8049281e17dc05284530ee21cb43729361019a121425a8beb03922ba2052c7710e5a1dcca07911d16f22d445b884e308a6) (ReplayFast.packedGroup 6 0x48141c181291de629e41438f85028629f411f92d6843311143a241a7805e29c202ac5f90ba214c4890402f843200bc50482890ba63f0405681a700aa13ec00b8b41049605e45f58d9515d1092e2e985f90ee61b6c851877d0c9e1bc4936826680ab015410cc017034e092c049405580aa092c01780171412094407282190512174c7e080ad02f236546288cdf12e50946017824b141231ac66f8994843341842e985f90efa193c3b986f105c6174c2fc87730de21dc437282891f82418401892b319be06843da893d06823d2c8b5865f05aa094410c86810d82138c04d919084e70d3c7ed42678ba617e43be864f0ee61bc483082891f8200c41a08f4b26ca0dca125c02f002e069c02a85d30bf21dcc36d824b27161bc408a936b15d204a45f5424b815a02fc4fa41a7805e2fda02acb41005f069c017801700aa024a017c267034e00bc2e9801702f2340412585f90ee61dc43788f55052a2fc48b18bec8497069c017801700aa2ce40bc85d319ae1ab4384824b1f42051c0568fc113c1099e0d38645005e005c2e981791a02136c25a84bf04e617e43b88f551a5e2fc202ac27f0526152c2e385d304ce17e43be864f0ee23d543b986f1005e0cf40d3801701ca076c14a8bf1069240fc8b191f320ae159c2b288111026015214accd724e64ea414a427f8526152c19e8017034e17d413f429595d6458c5774293802e3c8c01781a704ce174c2fc877305261b6c3b89371052a0a247d6843908de516c60142958ba617e43b88f55141e458c505429384ce069c01780170c8a174c2fc87711eaa1dcc3a08179240a4dc426d84b51a5e301c6ae8b9c84ff171c0ed920500dd099e0d3802f16721c2483c84bf002e116c816841b0ba605e468082730bf21dcc3a98b431a92099c5bf427382f219149f742678ee23d543bc86610aa64544100c4b527f215f205bc0b717c9069ea1b802e816f11940e6408f9a1e41e470c4033892e2612017c08f002e00cc0499231005d024e0bc80bf0676051c0498140805f00cc19d802f002e05e405f814102a2051c0478fe906060422017c02f016e00ca017c033034e005c04790af005e2be20e4c71b0d1a1c3c12e9142814b489c61b40939fd22342047c0171e4600ce0478033092e27fa047c5d30bf21dcc36d8fad08de00ca02ac08d1c1100ce02a8033034e005c04781c90126282ca2b85d30bf21dcc3788a01141e47fc0524093802e069c0198055011e07242e3854b067a076c04941c98b8e174c2fc87730de217d42a392051bee49bc19e80a4811f015400b81790066174c0d385f90ee61b6c0728fad015a08040e4826704e6515c047897928b225aa047c5d30bf21dc4372828925661df432787790cc21dcc32d87f31bea45747a6808f0aae1554704427397da25d46ca905315d5099e2e985f90ee61b6c7d680ad20c2067414485c70efa193c37882290a960cf49c581db25b23b74133945717e211ac094902b15cd099e1338c18839341840ce801702f217d403785471d8644f406c85b1267e1ae202ac2730066069c149844704fe42bc5c88be50c16280c5fc90610392515c0ce8bf517fa17a427785c722824af4786933b07d207dc02a427f94060cf4019854b04e641840ce8edd17f22fd413f90830e290a4e13980330ba6069c2fc829314062fe48309457033a2ff40e48bf51b6e17a430b8b1f12d907262e985f90ee61b6c7d681c90ee10a4e19e80330a9609cc2fa8edd0382402c132827f97ea4e745fc427384e6280a0dfc547037e0362139c03320c2067489f85d30bf21dcc36d8fad0ee22fd40e4c4e908d64312019c017039200cc1398497142109ce2e991e88067174c2fc87730db600cc7d68c23015a080424f8ba28393072450281c904e6005c13f920502f22804779809284ff174c96489f2839309cc2e985f90ee61b6c7d680ad0392005c0bc85d3034e17e43b986f117ce09fc6ca938b27522b9213fc1a717ce3654572905312dd09ce5f981c91405069e00b827f28122cec00b817904fe0a4c2e992750bee1dcc1398295167236543789459034d0a5637885c702f24e2c19e854b022a076c59c8b471b2a41ec56142738ba609cc2fb42938ba608042fc8273815a09ca13fc017167609fc10085d324ea17dc3b98741167a3574593427f815a02fc2e985f904e71dcc36d8fad13c108060bc8fc302a2050430c858c816f502400b402f8ba617dc3b987410935005e0178017016e128c43740b7802e0804470827f0ba6226c2fc877d0c9e1dc47aa879f0f424dc447f8349207e34bc21d91f30e4a023412b8e08802f005c1008868802f080400b85d3005e09cc2fc87730ee21bc47aa827f052602dc14a8de910f2335c45a4295a3ba4dc4429903f0a9e157c8a4884c816f00bc00b820104e60a4c13f85d30bf21dcc378874108da356c46b8cd7016d0a4e2e985f90ee61bc42fa8849215e37a443f427f84020da2139c2010bea00bc5aa889526e2228400b885f0ee61bc4139886484f7127c45640338ba617e43b986db04fe3eb200bc5d3005e17d419e827b0b920b342fc87711eaa080416b80170a960b3c0ed8275093e22b49fe88b0802f0b5c017827b002e0e4424f823a802f0b5c10085d30bf21dc47aa802f04f60da433f9371002e13b447640178ba617e43b98753055a139438d8cdd1ec600cc1da84670706))) (q (q (ReplayFast.packedGroup 6 0x485c9c940198b92008400c80df01aa50620c6c18d15d9037e00c8021215a008400c80df038a1d9c15d80cb0d0a0db400b921704f10aee01080190576111432284d7097e341406582ce8577032c0108d0501be07144af8017242e0db41e083691df9037e065836d0042006400b87670c8a0b2416085c10b7616d46948601242e037c13c9429059e1ddc0978385074a0e7c9c342798782257c24a83ae81bf008400c82c10b6a180406580170b8209e45f7401981be006214ac1b326822fba131cbe9218e2f9a0f5c33310e624141a4889e8033032c00b8021095e485c1b681eb0032037e10781c305363084010816f00ea40ca00cd42901be0a5461086fb252a313400c80cb06da008413185c9002e485c17283cd074e0f8c6e584950a46149474d82ba85cb032c0108263002e485c06f86fb184228c414a9295189a00641b685730a660b940f882fc82d723f444488ef120a4fb442840df8042037c0b54323817e05e49f8416ba8520a54010826301820f8c0b542cf802e2fba131c64104c50aee1b68017242e2adc55d9389157d0a56622942884f31c2425f9429074a122206fc0bf22550086010829b184242ba010d42900420fec065836d01be10a430085e31e062ff45fa855f17ed06365a28a7b12ee37a460940df81960fd2011d37f18e6063463c402181960db406f8295004206f413c83228043008c010839d075245cc06583fb06da089415d80cb01be0a5400b8bfb04f20674217429581962ff453883491675037e0658017095a2fea010c42900420ff46104021852a0fec06f82cf085200840118d4707420ec4065836d044a46742da86fb033a0aec1d1873f1eaa18145fe8bf517ee01545f243a38a0233542718c70859f037c1d180cb002e0fec8068bfa81bf037c1678c2107f6008c11283d6885f2ff45fc927d17e90f5e7078bf6852b032c1b680df0026005c1fd8295074610bc22686ed2812485c73083d6889b0f0414a442f819617248069313252a192c6109188852b037c01183fb01960b3c61086fb044a0714223836d085e0a545c8442fa4ca41941db8eeb17ed0b3e2e082ce87af229c78e40df81be0f5a15dc2bb18d90f5e1cf844707ae2e4214acf17052a3c62214c0cb07cd0ff62da919c84f30b042da827887f7032c1f38685095a15d21fad32917f90fa61a4932687cf005c5fd43e18bb218a49af878a87af3a841eb8f2b07f63c921ebc40107ee3cca1e3c26d25110eee00b8e61192e2df481f8ab0875f3c4c1b4c3b718090cce48088f71d2a23ba00cc01901c50c8e00b81eb8ade07aa17ece2f1dfd0b9647e8889120221446548904852b0fd478a424588960906166895e83d7398478141bb82a2055c1914197991e154c643418d8ab231c2065c4a527fe032a0a2c0750289043625188e68197032c0de9426821328f486388de81970bf469c85b519fa032c12140df873e5172065c2fd0666000c1648d390186032a001c2fd0005036e0cb82448007000c19980db02ee02fc79182e481b750a400e806100070bf49aa80db1aaa037c17b800281bf036c17e8299021a17cc2e480df266650a4809845d1af204bc1c28be481bf036c94180db00860a6408685f305fa17241e390310d1e3554a1480df0dfa0bdc2b788a706ee0a5206dc2fd26aa0bf406d81bb066604347b282fd021a04240e281ea821317bc0c640db85fa0ccc120906705fa04341b48177017e036c084436985fa043467f81fb914e07ea120c28304820bf48ba810d19fe229c786424184820eba15dca9b160a31ac4c98d2b18dd090615d829b0b6a0bf40868333038633f41b481770482051a1d7c28305fa1bec2da8333021a424c1078cfd06d316d42e0895f114e460c22783af06d1060679b81811c9107ae69c8207053a07aa1d7c97b2481000e4538002872339f407880eb1cf50dde16b858683f7111c1e081fa85c740043b58024859b0da4166840508023912166ce3b080e3caa0fdc36905c504361bb82fd059a0ccc16481fb07220e3c0388edb02ae043401a439182ee00e21bbc2cd017e030c03042cd859a222c24a82fd1e190da67968f3b0806391a1a0d1a91c450c062b98532852b3d040c5c295031508ee11d88ae85c708ec5cd42d99d7a391c0758ea6852b19f414a42d79bb237220c0c3fd1e7901ee0c0807b25e90b3e2df83ae859b0c042494295978e2f420e5ce6103950a4e1db84531fdd062e0c58bcc84c7178c182826284ff17cc06e886684cf125c24f9133201e2e32128c60b13d9092e86585f884030b9c5eb41a782520cc461d8cb902de00f20b0c5cf0b9a31d202ad09f25824342017c5d121b9005e00b802f14ed005e01781a7002e058402a8a6f02f212fc384938109b6441c30b832882c301540d3802f002e17d45268a6f08ca05841008a6d14f2247c24b826d23de516453e4201a40a01bc26090d523fa0d5c2d9933e82c329bc30585c70a960cf46e281db1cc617e43bc860f14da29e47348edd14c20b9c53a40938aa608048824055802e069c02a8f230125015602a802f14e5015600b802f034e01540bc8d0114fa217c3b987790ea629bc66b82d9067a12fc384845b09b6106c83c86170c8a427c81692d7155d01560d3802f002e092c02a87730e82356c236816114d9092e2728179067a27045368a6f0ba24b2422985f9276629843b987791472) (ReplayFast.packedGroup 6 0x1c1421d867326ae4ad416a40df8032030c18280af15d9034e2e4833b0c8a029c39992708183066c05780c300320c0c182888910a21e9c43987a50bb223f40b592190426159c2b286f10d161c0c1358e0906e902be0658016804303b41ba400d80320c0c18280cb0042071400b800d193224045c38abb193e02bc59080c11cc240fc3c487910de2193c90c833b273626d2060cb21157617642778edd136a4864379864d0ce61e449b0916b242a131c61e40af815e07ac0f940af8042071494f829b065a006418280cb002e00345c38c9f157632642b78e61192a40fc27487890ea602bc8a58196815f40fc3c8864f0f121d4c1a48c99136a14fc10683731f0a08ac11681351cb50036065802100320c14069800d01e609d40718017242e037c4bb80c103f500360658019060a034c01081c5001a02bc071400d8196034c01081c500320c1407980af002e485c06f81fb0baa3f6c3c4878d0f221bc4330864f06e609a4138826d12ca26c44a0892d09d2434c98a8317087e115400640f38042032c00c8305002e034c90b8edd01c6037c4bb826d06e61c0c378818c81bf005c5c18a5d01be154c2ec8fb281a7032c00b8019060a00840cd80f304ea07ac7308c1b002e303406981ba83d700840e2827503d503ce0cd80cb002e006418281f31cc203cc64b8bd3047626e45818c688477005c64e915d0ebe31a433b915705ce3102079c0cb002e006418280f301960064182819b03e6005c73081fb04760cfc1a484b1152d08ee0658017060a06ea0fdc01715620eec4d583491b3107ce01081c505360cb48a08edd226a50020ddcfdb0f1a19848ae89768337032c00c8017060a2d12010c0210196005c00c83051cc2030c1b692170ade3c7a061c0cb00320c14061801701e5065e14d906e81870a6c1968017230a2fba060c5591fb602f67cb915c814700641828bee8043032c00c8305002e306c01080a303ba02f42da85bf053a0a7c88f833907c60094039816f236502f605181bd06720b1c06181dd018202f41e483a11f7902f605e8019004210540fb83008183032c00c8305059d02f6065802100320c140cb80a3037a0ce416392fd03ba005c90b80bd07c63fc40f2819b041a06ec7de80c083bb00641828428837716f42d990090b4d065e05180cb002e006418280f396062fba060cc5523ae31847f1855318c902f60518339037a00842f783e5228a02f407982c6817b0f9406040a38196005c0108019060a0c0c05181bb06da485c0cb81fb01960c1418183f30a260afc0fe81f903de28c405e40df802e2e0c52e895524322b4a05ec0bd01bd065e0658019060a005c0dd9217014607f41b681dd01c60adc0f781c3036606740cb81f3004102f68d18b55014a09b405e8e8083e717241f2943905c614cc22f84e10a9e0f948168415096a0ec4316904b0a0106ee00c80a3056e0af47c7911881e731147f840e3802e26e45928c9f17162afc91e931a81470cec0658019060a005c0f5921706da008418182b903ca07cc0fb806d01460b1c14f81bb01c607ec12291a316aa029470d826d017b03cc71540a383ba0cec2e480bd1fe2028c07183e303f6091420b88c70476153426a42b98196006418183050676005c0f5921706da008415c82c7018602f4a1c82851e36468c5aa80a504da3be20fdc1fb02d6475c48242b98196393c1f18285246a017410240a38bde0f948c18415008a028a122cec913063a7a0cbc017032e0bf464589a31552323c5ba8d99207d07ae196829b215e05bc0f58019048a0c0494f829b065a38d493384d8848b032c8c7424189ca46b211dc23b01ea03b4710423b9c4a03bc74841eb80da44620ddc5b507ca507a06fced51d163bdc7198ee300524e946e740db82de050a052c8cf23f1008600c8303060a032c052833b002e15bc0108e610536036c94f8e8f033a07f40de8f9103d6037c72440db8196029400c830500420a6c00b8e610ade0cec06d8303057e030c0b781bb1d9e3b0475486cb00c2392206fc15101d23aa2052c0db00320c0c052803506763c140b7814681a729ec5a28349183502961e08019060a02940de80d3253e0912069c01906060c1406585c90572030c00b80d306da485c0ee92fd05ca0b445d540d3819600640528017060a2c0c1648bac814b006418183050196005c069823b087a037c19d80cb002e006418283030b92183414d929f0366070c7c89341014a04943b584950b0a315211dc0d300320c14120833b0196005c00c8303060a1724306829b253e06cc0e18f91014a04943b582cd092a16145e040d38196005c06d801906060c141a0843d01a6037e1b6895f242e037c2508f1a81a710f4061801905720afc065801701b60cec18183050b9218340dd816f25fa0a14102833303ca08ec5d5849501a50d0600b816f059a13645e78b3317a629a44b284b5232d0cce00b80df0942034e2c280d319162dd413689a285fb2dd45548349191d0b9624a8f1a8593112c1664197832e322a0fdc8fd1202154c48240df91fa24044778905202e0edc47740db80320c0c18280cb03f607fc0fe833b05920db401a85c9114e034416385c10b7616d406f8ecd1df639d406d8231249d0b26782929e85770e441a08e1c83f70064182830303f500862b7801706da008213ccb130426268a00cc33b0031037e4538f1a8043)) (q (ReplayFast.packedGroup 6 0xc920f8c4cb1a2907ae00981dd85e6410a0e5cbed17e2406c5f441c381ba0faa0dec2f51a6506ce4538ba102ee0bd4877412d89460c32009c013025a29c20c6c20d19a504b60098a6f002e05ec7798013002e0cdc324817b037a29e453e901914ed02ee1df83bd186d004e0098be50176119400b812d03664b42096c33d025204b4947933722ce0f0c1d092aa8177070c05d4145a73a063466940bb97ca004e00b93cb0025028e2258e4a802706f400985d3002e392c21e8bed199a0994763833f26fa2fc2009c013037a005c19b864902f6407477984bf17522e9c05d88ce802706f42e38145067a152c0ed80a3002e49546b180130ae6071613e837c8147051419e854b0b8e028c00b41458ba617dc3b986db002e05140e581dd21c205ec19b85d30c263fa489d81c512d63eb42fd80b310f907760a28bea839700340a28a00838b05ec19b8121028105160e2801702f606f42e985f70ef219843b9800d1446088421e81cb015a051408f857d0a9e330c2d992b1022a36f43bc86610ee61bc4504939513ae28a4a2041458de21b6c7d6814483974cb430985270641051648a8a0913b6084c0a2811523f9071600b817b0c9206f40e18bed066e2fc480c8bea838705b400b41bd83360cdc00b41b38a9613cc39d80731c7904b6094928f266e0efc1de923702b604b20cfd01913f9066e2a385c70f0216dc761418d845625b20b4c25506e205a20c3c43d1fa905ae8ae896c828b1c7418d8291139504be0b784d8821317f43b987270cc6511c229902317b503ce3318bf108a635945f140e38c42051c0bc864a8197032c4bc40df894609ea065cb47181e4e9c60a40c3958624d40b1915c817f128c47f40bba03242e2057c6450e65029e24f84a31161028e324873280930f6c8238186807f0cec05f817705fe1e3c1c7803f028d009e72380271ce9006631e83630869003600c931702d6028c00c929b0032003402485e9267e47f45f740398e5e121a00cc0af003204bc3528019809202bc00c829b18420a541074019815e00e400c9161015e00e400c8049014e2fec8078bee814f01245fd85c9009200e4057801916920a6419d93471aaa32cc05686e9033a06cc51880a7215a23045f084990395029e0538bef01c62fea053c3c101be125477480bb02121d1c318847508a62f8201cc6a5015e00e46108049028a2fea01cc6a502d6182419d80af0b92076c05382990bda4d1c6aa8cb30dd2067c2a680c30d461bfc2c18dbb00720b32061c5ed0c124d248c581f101e610545dc8dba814f172419d81db0c7602bc02480cb0186066c0e281c30a9a06f405386a3098a160c39440a7946206740c6844517de029c511418d8782125406f8ee90176042439f8fff031906f619d82c3227216d499f419b809202bc19d81450581065e2f39358825f458400c40df86d2426205dc279190d02be18280a380922fec05d82ef001a028c77980a7898218ec09780af014d02ee024830517f60cec06f81bd017505160a28bee81bf037c182816b80922fea0a2c5c10b6a09da084c50119aa138c64840f3888a36ec1e083ef06ed037e19d80df0386051206fc33b01770bbc006863b058e16d499f8141029e029a057c5b32561029e0a683d081470c145f780498092032c5a48016809301240e280f28093012405180af014e0a649f240a78b9202bc14c80f3033a06cc0e180a70176355406f80e304c5037e06f88df147a2f946508d6524fe1cfc5fe8bf7075240847aa84b50c4d037e2f980df01c605ac5f340e39aca13e438440df97ca2fcc5fe85cd01bd02ee05380f3033a02bc14c80bb0bea032c6aa833b01c619140848495088a17d45aa91a304b6020c5d390b9237a135c1a2855f042612d48cf4109839e17dc3b987710ea63d540cb85f70ee61d048d38ca11811038e0e785f5118e2fcc8d38bf6814f03cc0d980af053202ec2e486090bda04240718be5014e13144e24109815e17b430480f30532028c2e48cb32692067c8c581f1082a0ddc6dd40f381464f5c05740bb815e0a640519299015e032c05180f3017607740cd82990df6067408441bba4fa4a1c64941098212403c131419b817a4e5c116410f892e127c5d240bb815e028c05d832d1ecd02ee05180bb003a50a205dc0bb01e602bc14c80a301961bec0ce810f0bea02bc079829901461bec0d981eb0bda18242e494290a0e1bf481084c517c9043e2fa8083174e46f45aa91a30336233a05dc0af01460a642f681f3015e028c07985ed01760bc414c86090b92009435386fd021e06ec83a410f815e17b4374861906d64f7a05dc2990176043c162422d8bea42e48de8b552346233c1e3825a83f7125c5ab40e18b7a038205ec5f52172020c5aa91a3119e096c9058559017907ce0f1907483d717b47ba88c7114e132c22d8cd883bb355405741bb83e20b5c20a8dba8337084c3194197a3ce301a0b5c16b0b3237ba0b5c5f7234e1dcc3a08ca118b103ce0518f0c81c7359427c8d0e81bf17dc3b9874127ba13fa069c55922b9030e19d832281470bbc057400d801a505406580a30186006418280c1802e485a051c1dd0196030c1b6800d0146152406940a3815e00641828c1b00320c140578a7b001a00640ee8305015e03040cd80df0522038c0af80a30e1612d425f8691019a2f82071c2910bb20dd43778d4523aa) (ReplayFast.packedGroup 6 0x10f430b806b062616f4278842106ae2fc45f48bed0afa18947ed406b8ec605e41df806b081e3ae439d40b9839e17e43b88f550ef219840d980cb202a4414a1f406b82f201aa055c179201e037404584b50ec6411426d8f790c2e4c7a045cbf117d2408c5f64033837201540178085002617d4045803301720384190403382f234c401981cf096a17e43b18779087a19849008bf117d243ec5f6408b8372015404285f5011602ac05ccba7119e2d548d1914d217102ae01783bf0662004c15085c70be602ac2de873b024a33e2055c01301160cc4306800d0b8e488c940812122d1022e01783bf010a06e402a801302f2022c39d8d31006612d4035d2a709b500ce0e785f90ee61dc47aa803317e22fa480a8bec8067196c19882a11b7e04a419f8f8502863734106806b03f600cc11a8c1880ab0154785805501be06e401783bf25a21cec23280850ade3d0459c8bf103960d140b1405581be02140dc85fd0ef2198400680ab01720c8402a896b16722fc468e8a008173030c57540558b7a17f43b88f550ef219843b98753251e015408a8aeb1832282c3888b42815706e406f85fd0ee61d4c01783bf02121194055861f01ad02ae0dc80850bfa1dcc3a980df001a004c0de81090c16073c01780ab01c602e430b8505027603ca084c96b17da2fa45f5904915c103ce1df83bd245a3b3473a80f3044a351c7788465045e25aa079c1e328a1038e0068085037200bc06f8013037a073c05580b9077a15bc7a0847b040216f426992491e7e2fc431281ca817317f43b88f550ef219843b987530ade066c06180cb0332156480d920b19a23b040b39049168102ae01783bf077a004c04281b901be06f42e3922d01561cec07181790762185c9fd84db015a12d405c40e3805e0efc05580d78e7611ea05cc10901e502ae0bc80b9145d022e19882a1024a02e406b8f5b015500be009826701c600bc19e854b045206e40458169021e04bc99b91250b6e0fb437c8035031a4e7c5dc8b8e831b15bc5f68be917e2156480d90fd02ce3afa097c00d0372043c0178f93250204bc0b78c48825f112c0aa812e821f05e40728013037200bc0718169045215bc5f682f917d22fc42ac810f1d7505a619e854b08ca05a489a86f900e627249094169867a152c0fa40e3805e004c15080e3067a022c0e785f90ee23d543b9875317d207a45f8410f9eb205a487e40e3867a04a49478327266e087411d9167197100be04281b90116073c2fc87711eaa1de4330860f001a038c087818d0196030c0cc920b0ab22cdc5a0802f164d06365ef8c1918222e648618c0a821f02140dc808b039e17e43bc866101c6037e00982a10662037c0f540e3821e49d4051915d2381037e1b28dbe811702140dc801301c6028c807808b0a960cf40e191d101be029c87e8265048e06345f4408ba01e028c0459221096a36c45f840e381c6004c0dc80850379070e0e192d083eb4cdc279873b00e61be20ded00f17da2ce45f88beb21622b8202ac0cb0186066402a920b1681038e00985f3037218341508331037a152c0fa80a301c64cdc2de84f1038614a406f80a70e7601cc7ec90fc81c7152c0dc80850b8e17d435386f7154201cc12780e304ca474406f916f014d07d666b81bd002617cc6c98085037217f43be864f0a9618349d6833100260a842b785c70d4e1bdc550807322ce09341278147063e09940af84d3245e252a0deccd7010a0cc400982a1037206f40f5808b03860c820f5cbf10bfa1dc47aa87730ea62fa40f4ccb117d506f60dc8cd70662004c150860d0be602142e386a70dee2a84020814702be05e40de808ba3a2022c06f80a7229a47720dec5fd0ee61dc43be87531eaa193c5f68b3917d22fc46fa8cb112e506e62fa854724f601ba0d9cc191f8e125c5e5419992e22b9c5038d1d167d02fe904801281530be478640a3893e062a042c01301460cdc04284ef22821d946db85f125a202fc857822303d20ef42e3922d0152351a089c177071d02fe2f8913f02f6365c96740858146004c042854b1e1641c40dc8199017608aa042c01306be004c1798337218206cc00982f30eae028c089808504ca0cdc86080bf04e902161798337041630a402e847b1cd2021404e8151227106ce31e8244817f058446f88e3017e33420cdcc1915d6066c9d788be83372824503891509d2400c68c41138146004c17a817700be49740cd81131a12185c73440bf8ab2154405f419b86fe0dec02f91b705be081a051c0130bea07ac0d98dfd114e0cdc0cd80a2836707ac0de85f500de028c00983370bea2edc5da88a7174231fc0d982f502ee07d41708381203106f60f580130bea098c2a58335048e06f4453819924d1098e0f580130bea06f45da88a706b642bc92c81b305ea084c7f482231a6906f619b8ec7203a06f419f84b51b9a029a0f5c01303d609e41b08f110506098c2b842798bea01bc0f5826500263a2413a427782f60cdc615427597f22fdc8f78bfc84c717c40f382f322824f4c17090f8848b17b49ef423ba20e0e120f4c2a303d108b60a892dc845706e4113420f83c6444a100c5c708f616dc310419986b206620f9cbf917ee2e441008bf483d717d4009820f045607ac0f98c29067e0d845fc8bf71fda2ff20f9c20f03e508ae19b8647070e01ba107c2f3002507ce10580d90076)))) (q (q (q (ReplayFast.packedGroup 6 0x34501801317f642cc5fc826d05f608a41428ef48027016c59d8be5004608a42fa8cdf01462fcc3b9877d00261b6c327819d056a422c056871f15c5020e1098553062a344c32685990f222ab202dcbe5004608a40b640559a8605a4245856f0389008e011896d00aa17845fe8be50c1601549ae8bf917ee0cdc32189ed17e613946a1848b061209f45fa833f0136035c0ce81d3040501560068bfb00b6028c3b986db01062b8c5018319015a2f94266805501bd016e019805a81072f94980803314e22fcc00f800d033a4184501402380462fec5f2808301c636b46df8bfd067e373425a920081c72b8c041802317f6003405187730db6280c845819d003e2fdc18c8bf30e8203662398d5a81472f945fd85f910be17f42e78bfd17ea48c46ed8ff5114d020e01183e680b705ac5f94023804625b201dc78902be0102011cbe503362fe45fb80e317ea13a48b08a71001a280c1448cc717fa1194011803b172207345f981b3096a0364303860f0c5e19842ad8de70106064c9ca857f0856016c04880a281b317643c68511155a11443a683e880770fcc0718cc70ade008c8b0800d17ee29c45018bfd17ea111c2ec828909d213341f983ef0286152c78581c101b200ec0c0414397e60a4c5eb40e3998e3b742f191610286038c80484f70b4d038e19e8129032a48dc3a6803d0b82038a0cac20d096a2fdc5f98bf914e209045fe4143867a3df48b0800d028606542e0930b249106568b081431dba178c006860b0b8a2fdc5f98bf914e2280c5fe84e50bb20a240ca85c308a20e0c3c49163167506562de84f52491050e0ca81430362435a0a1c5e30b8a050c091928e832b00340ca8465055506562df85e3032a169a0a1d38d067a01cc0a78155028506ce5f98bf914e2280c5fe8bf50bb20a2427190150f121d041c184690ab506b62728fe30b36344a0cdc96d26ba182c5f2419984da1afa0c6c00d13e50486090909480e342541798359029201c204dc55f013505f60ce906082ef058c830416b8382007a0b4c3090e85059e6ac910882c7067400f416193fa422c56e41458bf2217c2e78bc88277094c6f54133828e050c04f8682825f00cc00b4125989600cc621411f801a280a089c0ed01de389a087c191001a0742084c1a50d9903ce0d2828b11b5038e0a68d8881c3210442a88971f12228206fce8905e60bdc12140d78baa4d12065c5f10e964a5a061cd0d261902fe2ca8424817b18c423a40bba006282202ac33d2405010636d86f1019100ce00680bf008202f431e827d01ae4f2c2fa8033118d010605f863d018609f406b85fd0ee61b6c37887710dca0104065805506ba02ea02aca710ba6015206bc337060e044a065c27d066e05eca1e8ec726f20cfc064887914720a24395937115bd02ee05d8be481930c648d0921e818702fc2fe8773008235640618d5912d9030e0bd891f018624d48f0886312d20c1c7a988448187247c2e993af17522112020ca03008202fc2fe8a0b1382174c06189d304422802061c7790cc21dcc3a08a01023e281c27193c10ab502fe05b80bf17f902ee19b923b017617040a7874c817f02fc05e827d016e030c183817700e2030c0bb833710be1dcc36d8a711f5a02b491240c390be1dcc36d8a7122aa3eb205fc0b7140502f605b8a0319be25b205dc12924560aa48c340b7816e02e613e8ec702b6407205bc27702aa4072020c04106c64f32020c041016e442c2a793cd067e3d645fe40b78502191c0bd92e91d8d01060208a0f12f202e48c980b680830104a1280bd14e202ec50140bd94123e244ca4041850602f402090af09f6032453880bf1a3e153c8b840bf8b9a4b2457440bd850602f2020c041141d02f6763815304ed02ee2e98dc108e6337205cccdf136502de66f892e81570a2c21c40a39012201c343409b99424da439f408f9eaa1b941c6408b88360722042c17d060e017c91990a6810717742b1406b809a026a02acae3275e22da020ccdf12f100566908014803f007c76e80138026007c2f8913f09de0214020914103ce14d4205918e8083004c00f85f1227e02140f3914121f23c8489783c2805f154c6044027a4b64db200fc01f004e02dc0174033811e2f92017c033003e009c0178be508ca0c8427984f11af6009402e8d608067007c017913d0ade2fe45fb802317ea0514767402f803e2f94009801f004e42bc1df83bd08ca48b46a38223041d009e00f80270bea00bc00980410bfa2f943bc860f006501065d088a71bb62f92019c1ad03e5009e0df801f17ca44f401785f5003e00cc2e385470c721ccc45390af0446036476193d100823b34778928f1cea0544099822f05b2009a019c033003e2f92019c02f0026007c2fa90d51a1e2e84054402f810a17d400f806f0c9600bc19e825117c900be01785fd0ef22fe4011866102d62cea017c5f506b62edc5b680a302c24f3a00fc0bf0372021400985f500aa00cc035801f005e2e9c04188cf16aa42e42a99206805f0384968401f806600bc0098f0b039a007c1b280ba80d700cc78581b9002600bc0bc83bf00d61cec2328eb9081e1d8c25a808a80d74b44019c055010a06e4009803300d602f48078b3917e22fa45f685cd0ab233447ac826d068a24da035c085006606e402a802f002605e405581cf0bf21de43b886611eaa02e425a876309b6) (ReplayFast.packedGroup 6 0x3bbc2138e2c826b49dc02d802506de005c152806900ce04d416d801f25be393c1d28eee826b019c770410b80b600941b7801706ce0034085813483631bc402d802506de005c7bd81ad0fce362c0948824835b1d4c39b854f1da2004a0c9c0130143016c2fe9371007d009602d80250bf202840c9800d0f79064e02d85d301421f2c0c9805b0b9e20343f78d8301421f820c9c20b00b6009423785fc8143028401287c900b6174c2fc40a1801a00943f7805b10be02843e185fd0bf2173c4068d830fda11bc10540a180b600943f781f100cb00fc2fe40258fde1dcc0128065001a202c0c986f101421eea0c9c1b100b505767cc87be826b1bc43de8f7b0fc1019600680650ee61d4c36d81350326016c3e081b70fa504d619587c1107204d40ce806900ce417c157406580ca06cc3f54065801a1dcc3788f7b0366282a012c7ef004a1dcc0d6806500b600cc0ae882e836f058c851415d80b605ac0d64065866a016c019875300d2019c2a0854322461cdc2cf880d0a9e0194419815d0c9220aa0aec15d13d90196378806500ce18f42f4841f067e0d7418e810b0fc106b63d887730cb6019c0318237033a016c019801f101504d600f805a804b016c3b987530fde06b438d802519be043e0068a08804b1dcc3f781ad0de2043c0908773004a1bc4050cf7b0fb900963b981ad0e8200943dd4043841e2822012c15d00ca01a42e4804305da0a643479333036e067465084ff101a13842f885c3004a3d7475840258be2172405083ab0049043e27d805b00ca018c03381b10f5a3dec3d4804305da1a3c999810f1cbe04d475541ad801a1dcc0d681df14121dcc09086f1041f3dec3f341df8ea6016c0338cd30e6e4d8c40641ad8de200343df8f7b02421f8a09ec05b00d2019c7e4885e82631a24848410ba8b2004a02dc8170026083c032806900ce1904085833d02ba4d7482781ad047e077c7568135026239fc75a813d1dda137c1f9805b1c52103c2388ee683bf108c26181df026208420efc64109b506b60ae935d22fa018c03381df1ca6239483c8da50442088c09484ab0952404473281511c9a12043f8881d0fbe208c410881f068a154c0d6422388462392110d4590845077e320944f03be05541d941df867a077c06d4211a0e6108a0efc1df0252108a0efc653095612a40a8815d20f240449ae94590ae6402483c806308420eb429c880d03be20041088ccb1ca108460318479090239ba0efce5d1cee146c738415d9a46077c306822706a1042e034806702163fac108410b841e0034085413d8262112c95d410b844a042c1118445027a057c110413d8c82353a085c641209e05bc26d81550c82136c198822b027a3fa40ac810b0576057442c422b80ca018c72b42258c822012111c7bb0446018c033880b0f621fec1db8748844719040ca84b3101a018c03387b10fde204c40782350d8e448a0aec06300ce1e5c3c987951ef61bd40ae8f71046a1e740ca87a28443018c03387ef0f62204c11a91b11be9083e631881684171d847bd4203804a0a9c96a411385b2044c71180f51d25005600a90a482fb34842ad412d8bda384a049c00d141500fe049803f092e2f748fa8bd8807f004c01f94590259024e009803f28b2024c096c49717c5024e00f819d002604b4a04819502f200fc42f87730db605f40498a0b056a422c9fb417da12e2822049c01310be1dc47aa87790cc2024c096403f8026080c1ef88c50bf21dcc36d803f118a35545f3801f1402067484b403f802e192401f8be7003e29bc0be8a00840f354c0ed42038406125c60f4203802611b41ef8cdc84030ac450441f38c7e152483f41e19a3628220c5c2890d423eb20b0c8450a9217146e2833d09f6228c1db83c11b72078401a9004828b458c14485d90f121b6c1c1846b1f59042685f810880af101402b40c38c1a2dea037ca61172601bc8b08b9b0542007c0b581b526822e3a037d16100262e6c0378b99055a05ac06181452206007c2a7819d02c2217c90687790cc208020b0cb3512ce0584981915c828b01bc5cc82030289030e0b58b99066e192417981f30186062c87842038ee61de436d866103f6080656e8ac1126609b48ae81cd0a9e440c56d41fb82c6422a0fac163241907ce5cc8add12ce2f34061821319a62f22037d0b300dd07ae9ab8b8c83d317742ac81e3869247620e8c34f010501c613e8070839f156c3a0875d0e7e3d542ac8fdb0cda40546f192630afd07362ac90fc83974b7c00f41c5a0c221620e1ccc1002506fe301857c837b190400941b98c1a0cc482790ae8367065400941b1824200ca0cdd26108f506560ca816f0e15065685684c90a8e1914037868511ea086c0fc8fca8327151c2e3853683034ab48bf850882ff00344e5416d806a04ca0a1ccdd141103ee8e5801281c701043b940df8b9e092c28f4009811232d4015800880b700a40bf4057805a015a01bc09d006e03ec02d40c585124fd47d640a391c631ea02dc00d0189008e67b8cf50c41004e011805b1676028c5fc826d002629c411490af17ee4c4457140a3801a280c02d8b3b002629c414480230452005c8578bf701462fec57182131a821bcc31f868b17e63e7413285472146163c0ce854f1d8613849e240a380b62cec0118229215e2fdc6f48ae2813717741a4855921fd004e011805b1676)) (q (ReplayFast.packedGroup 6 0x2c9a06ec60d028a04ac19883ca81af188c2ac806f01ae013c065834b032e3684650828d0e7e1d040ec8f550eba3f9c80a857d01ba15fa0cbc1970696013c27185590baa06a40d08e070d661aec8348719035a09c42bf875d0ebe1d6c3a086771eaa156c6f3901507261b240db847d051e19e20cbc4e30ab217540cb92850a3a10b40df4197885610dc6cf40cb89c6156467486ab0e0e34b43c5878d011a032c33b86bb1bce16e497940d789c615640b385d5028a04ac2e280d70a3e0d2c30786770f1a1d7c80a857d0afe10b413884410e42082c3ff87af0c821cc20b3c623032e06e45cc85590386059c0a2812b039a030c0e181b91732065c52582a10256179c311806f05f606940dd41cd838606e45cc81970c4604ac037934d034a0a1c1458a370bce0bec0dd416782ce01ba0e1c00d032e06360c689be8373065c99e812a832f070c0dc8b93001a04ac8c68196838706e45c9800d028a04ac2e2834903d22e647a788a3038640fc3c4878b0db619cc852801324de33040f589d08387003409581b9172607a45cc863f069205142a7855f0b1e09941b987030db6429450441b9845217540d98b990ab2078c09581b31732070c332879104e605140cf81b91581070e09581cb033e0734451821b03862e3210dc28902560b2c31181450e5606e483241cd80ce04aa0e5c12b001a065e63189de831b04ac17d819713ed05160c6819f164e072c311861f0c2e18440a28b9313da04ac8808b99172e256413690bd00dd072e5ce8199998e04aa0a2c4fb27d2067c593812b03322e645cb81450abe086c5ca4145825606645cc814512b20694733933c833305140cc895880770d1401d920a833306940cc86170256357c53041458026051450d812a828b187c095861122522e6427d819f14c24fa45cb8b2709ca05120e4c09100a5067e631812b973600340cf8b93025e01943b98741025628240968d5a838f00fc2c2412b9736067c5c993e90e1a337c4ac8b93025e2e5c03287730e82356c19e85cd0352337c3a9877108720ed45c7828f05161fe40e48ad7083604aa0cfc18f1736004c0cf84fb02ee01ba0cfc00d141206545cc81c70032192419b817b033d071e006816b121628240ca8b99002e277c032826d0ef24e748b7866113f227f48178026819345940af8345019106ae3aa878b2119066e2ec834f00824f9a0c9d26f0025063e7c18012805300a44c5401986c6004c975818f002606542f48018831f3adc01993cb17e504ee851908b147104d69118bc503950376048842d0325020612a826f085a02041aa40cb8baa156427186070c1e328409d851e814f156431184e30596029c06f81cd218e3d643bc813b0c1e19848348de721f610ac04881da80ff0d9491d407996ee3fb45b8402983ce08b2013c029004e183415085c70be2079c0c786fd1b21009e01380650ee61b6c00f819d211600a427785c70be20abc57082870c16170c230818e80533b7401380650ee61b6c00f819d056a032c27d85f1007e04d40f381c703fa364401483f31e72391c796807f00ea39d2014c3f307b23ce47238f3b00524bc2013c013001a01e45078065032a007c5008a0b0ef2198401f8a09226e446c21e84b51eee11942778329033606d40134079801a5164500406580f20192053c85f00f217e42e88be280f306ac2fc85cf10be01e406e8c7480f3217c05385fd10be17d463f80790219029e5f885fd10be09fc96680a681bb17e42e785fd10be23e413f8bf0810302040c9407981ba3d7c03c4211802651645f7420f836e33c2012c0251c11082e012865083e30094873406b804a01aa03ec02500f907b601286588097009402541df804a45620edc02519d9073e01281ec836f009428541b1804a1a1a08ec025023906b60129038832700943f24191804a14320aec0250cf504f60128fdc826b13bc83c9080825b0edc4f9410b943a263c66f8c52817f09b42e58cd08143003450040698662413a033d3530025018e30a861d07161ac202dc5d91f6d010e01281ce807700ec8ea4025901e004c02d80430e361d54012836f002e1dd42fe803f10be02848078826808701a4417804310720654414404380b601a4417801f004a010c41d885f0ee6196c0318067046a07043da40698086016c03487550eea217c40d40698086016c012836f002e042c4068069027a1cdc9b1883280d3042c40688131016016c012836f002e17c4034806300ce171c89f81350c1a0a8409680bf1dde39cc11e8f8e826b01a40338ff921aa3bba096c60b0a8e13bc0cd8d4d227e171c02d802506de005c2f8806900ce0a84353938d08420644777410b80d2019c09a4043821620340c987730ea61bc4006806900ce04b409a8042825b04b42e3810b101a064c3b987530cb6016c012806300ce057411a8cd30f6a3da419781db105105760d9806900ce20e409ac4e90a8504b6085880d03261dcc3a986f1001a016c012836f002e01a4033882f02ba334c2748367106235fc2a2410b83261dcc378805b004a0dbc00b800d021620bc0ae83670359042e02d802506de005c0858135025a0a842f690f5266218641758159226104b602d802506de005c30482a1196e04b425381ad104904b602d802506de005c006812d025242bc0d887bc826b182402d802506de005c0348067026a32dc00f81b5044e) (ReplayFast.packedGroup 6 0x1e6e18005000e003c0228105093e33ca022c0050c3a17240b640079b8600140038101020a3f0a003c09d000a187430a861b000e002601b8022800f370c00280690b4a16b40ad936700c500160028009000e011a004c0dd1c16333c00280450011011e002800980d2165a003c445002500160348005040a012c003800f0b8e106420b80472545001e2e383f3000e32ec0258007198a10046644007809600240038ddf1c010026203840307e64b9c6f040078b8e030a002c04b1c0a012c002800707e60152003c00500de333c0348daf1ade00242b88e16800b333c034804b000e015c289861d0c3638140368e170a5637c498280591b8607bc002400780ae012c66780070a56381470b806d80da35bc037c1ef1b8501b62e3800907e6100c97d40098056497c33885b90885001e034804b199e36a40f280570a26171c2e48e051be2433c98280590856153c1d892a9000e35bc015925f0cd219ac7fb8519073237ec991806d1b3639640048a3b035d01669828413001d00161278d6f264600ac92f8dfb0cae001202bc0691b5d012e7058ccf00ae012c04c83f300d236bc6b7808900560164334900702b6055c0a681531c22345c0898f571a6d015e6678e0b008a01ba025c0991ade333c02b8df10056382c03480eb1b5e375c04482550196012c06b40eb80ae105402b80dd8b8e003c06e8cc91bda0fe41e08de081bb003c2e3806f197e0fdc65d406f801e171c2028ddc80af015c04c8069199e36bc6b78dd71c1600ac02283f30812081407592791aae053c06e40458c3a185430d800f25ee01bc02280e988de008a02bc057013218542d283d11c22375c6678d6f005601a46d782550112382c0258df11eda4bdc2ba80dc80970ffc21b804a81bb01a46678daf1ade375c7088e17011200ac12a843b0095015e0748069199e02646b780dd1bca355c02b866f0dae03bc102405780ae382a077c0691b5e375c2d6861d1c8203fc6cd822927c6087a075c0f502e903a6268801281bb3db404c8d6f1bae37c40a780cb999e00ac0348daf04aa355c06584311bf64c8c9658ce28197333c0348daf0112012c1ff8e0a8133370c04c81ef0b4a16a4023806f0a6a4be403485c7031e15bc6f88dfb199e36bc6c28e171b6610c4044851b0cba030e1f983c0813b185404e409f82b6027626d80128133030c1f98dc3033a01a430e86150b8a186c2e480cb25de333c6d78e0b005a0374011925f0cd2401c04c82e9013a027c68b8d3701de12f40e288c08133401c0348daf01fa345c0f78d850112039408d8dd701d202640a98d3681d311e40ad8e1081bb030c06592ef08e2382a06bc14f1c21032e20a80c3801e030c667406f8b8e0f12034c06f199e171c03483c1001e030e97b8e0a80df07fc6e140698186370c0ff8069019632ac037815101ad01be6e181ff0196030c655808500d23abc03780d7994a03b466440cb810a030c6e180690196035c0378cfb01de354206bc61d19d60504074815119f5032e0618dc300d2187407580f1019605040a88ce6819702140618dc300d203d40758d1100df18742e4806e80d307fc0348d57069a333a061c16f002502160618013010a017c30a81731f56056408882f9002d030e00986150b8a05cc7fe8bee810b187430a830702e20e241af8085060e187430a85ab02e20e240ad8153079e171c2e2812480df02740a8918680d335bc0fc8dc280ab3814667800f260a3dac2018de4801f003c07d812a801f003c5ca404386920a2415886db00631c0c018837480774dbc1ba403186921b9c38187891f2a1cac1b98d2f207e098404684b70049003e0cf800f006200ec5d781450256182c021833d209d010e5dd803b825618246dd8637275900c60958031261e00c400781450256010c56e803b00a9010e0078967001a010c4fe4055801e2eea021c28b05964d340374031801e00c40cc89671776003c00689fd166a0514095918d172606cc9a98b991982228c1368b8d007641943678adc8077183403440318256331c535400f8062003c006818c8063003c0b3814502561714018800d121627440de87308063003c0b38145006206cc5cc82730f121e4400686f10c9e242c0e581c1067a4b62018c34f0522003c0b385d502562e4c0188f31171a00347a7890b1146352c066854f05aa4844674403189c60d3c0b385d5173209cc6ff8789009e4c542348042801f059c095803b001e00c40d9863f17263d3c4518055022e2e3202ac4e3069e17549ab86e70cca1b6c37893150f22428c361845919d2068412e855f0d3d00c601d800f069e0a240b385d517321564139805b0f121e2c36d86f10ea619cc85183190d864acc16982d5006202540c181d702321a7c34e84e91a9206441cd9314801f059c4ac803b028a04ac007860d065e413c009400f81862e642ac82cb0c46144c56c833d028a04ac827856f00aa419400740c38a2604ac2e28fcd15b100ee09580c300762e649dc8167018600ec5cc80cb0256175431190b302d2352c52590650a9e4754674815f0f120cf402040cba77604aa01dc167025600ec48e894502ce030c01d89330c460d14065806e807715642bc80c30c46144c0a2812b0b8a00ec19e86210ade003c6e382fb02560154832403b818604ac32186410c322b6459385590baa00ea061c1450256030c06e8b9901ae))) (q (q (ReplayFast.packedGroup 6 0x1943b88f550ef2198405087730ea61bc436d8013004624fc3d5893d013345bc8e1913722b609c421686c4804745940648da702be18642244003817a028449a80bf031e02f4009800300ca1dc400680ab0db61d04011809d01320c64057c0d91365008e05f800300ca1dc40c780bd001a02ac3a08445001e02bc1db8d5b004502ae0508957126224244a885cd015502760c780a1120e027448b40bd831e02fc0098d59017902764848099868a0272011c6db0af20a2c845802312f1000e27d8099000502fe3b98065025d02f600680af814227844e98a0f0b9a02bc0968142815f0d14222809c814b028409780650efa193c0068a0b014724344f089d30466283a050c013038e027e66b8010813b415c84d8dcc813342b40094089866204a4842408582624bfa037c0bd0dc101b60d28108800b00140574069800a0352033c00523f5018e0028dc480c3177c9a1405389d201943bc86610596334c2a89395273a060c06f809100a5017e4d389af133e029c4d9405380a6033a02cd06114f9000e0018016809736540084027801a2812001c00f0006009c01988b9093e0064019804b0ee61b6c8d28a7280973ee499540279752004a001c00300662812008c01118c6009c59c404585220742013c00d1402009c0338010804f004c0138a6f0022190445a80450095015e14483490db901568e58bda808b00ec8d24029811a07c2013d1610023012c0088bef002e2fbc01480271f120282013c027036600a45f5804504262fbc0088b5b001a409c50b4045805208a40138045032a2f9a022d0af15f500a6006896b067a01140148a00808b2b844b58005004e15240c9402997de01943b986f10db60044014402797de009c0b580a1031e2fb45f5801117de005c0328775004e0cf45f885cd008a01548b7827117ce009c5f78bf122de004400b80650ee23d543bc8661226e441421682290ee61d4c38681a122b6200c362405596b62d7c5638553054206aa022cbef17e20044013833d002e01943b986f10db600a60648b38804f009c02b802912d62fbc008801700ca1df432787790cc2337c5ad8c51221a4e9c13680bf067e313c8b7854f00aa310a014c0590096009c5f78011002e01943b986db00ae422c022802922dd01165f78011002e01943be864f0ee6196c5af898d15fe44347a18331054232ba014cbef0b9a004400b80650ee61b6c02b908b055a009c3b88f550ea600a41368b5f008a0abc55683310542167c19f89fb047100a65f785cd0022005c03287711eaa1dcc3a9898d126e2ab419882a1067e32c4014922a80b3058c5f74057804e2fbc008801700ca1df432787790cc200344f28a091222004c88693a704da457419f8a1922de153c02aced117e1009e013800d1439009e5f78011002e01943b986db055a042c01390af03f62c02013cbef055a042c0b1800500222fbc62f801700ca1dc47aa87730ea61b6c157908b0b3e0a1c5808331004e316c658820717e1009e0028bef0022005c03287730db6422c580860d055e0a1c156810b09de04d4013404b831e2fc2022c01113ca422c5634011802201545f9804b04fa0044022805515fa003450b8bef00322fc419b817b1d8e0cfc071885e80970044022805515fa003450b8bef00322fc419b8989188605ec0258c5080ab2fbc023c03305e63a0c009404582422fbc0198be70023011c5f7816b09f6003400c8bf1066e01140ca864902f628744c78c5f009600446ba81771529012e42f87730de23efc8d092da808f004c5f7801917e2003419b864902f64064504804703ea2bfa023c00d141235d40bb8a92808b2fbc00c8bf102d642bc00f819d023e483457d403b86921b6436d8f550e0600ec6974037876e003a011c77d0c9e1dcc378924b21221abc90d40119602065457e40098c8a004a003c08d027900162d5861b0c2a18742d280051c16004401b840d001200440028037000e1034867805f004500de008800500be382c00385a90c2a1714022907d006e213a022c0071c2e0044002800700d2185430d859300be382c2e280450096028a022ce0b00220014022805f000e01a430a861b0b2617149b88e61094636bc16e8e04808b01140088005008e104402f85c920aa0fc2025cdaf0af63812023ce0b0c3a185430d80e8808b0014008840b1c16169430e86150c3616ac0228009891e11bc0044045800a004402f80070816433c011ce0b0b8a096c99281f71b85001e0238e0b000a18742e285c9008a001c0998023006f05bc4634023800a18742e492e30265001e2e28007008a2304002861d0c2a186c0118139006e355c0768d16808b0214008cdc3000a187430a861b008a041401180451b860014034805503ee08a408080e5009618542378d511b5634446c08011013e374202ac0051fd200146e18045020a012c30e8146808b0114025cdc3000a18740838061029240f2003cdc3000a01a430e86150c3617240c78007020e07f402b8055020600d41278ce31b5e35bc0118231009501560028dc3000e041c02b805500b2382c0c7861509ae043202cc18f000a16942d5840d1c16122485c40579c1601546e18005000e041c2a7861d0c2a186c42f87790cc2004c02b80d101d1015e00285a50b8a16ac923843d088a1034244857d014901560a780068097214c0598916800f001c023c46f1c15) (ReplayFast.packedGroup 6 0x18c02980f3007d0016002801e80f300f404c80790117004c03e806280f3001403c80530366000c0c78023002600dc04580650166428436f862f013a0994656801e813b433401f854f27c2007a03cc3b1033a44f403c800281170ec40ca82190139017e01e864d0f22017a03fc54b0b7a01fc36a876c80eb1084008406d813e42ba00bc089002d007614485d91f6100160028012803702cc0364005800a0cc4044801b0b820a6c0088421003a44e403a8d0720a9006e044833121ca006c03a80da8103001402940738aa62ab47f2868c800b0224009833101b6004c039808b000a005c0408202813b00dc0014099801a012204ac3790f15024e00689ea801f1284007409187a6003a008c3850021022e2618010811304a4008408188c2004203fc463002101f6305801080bf482c02f4031869200c200cc28b0512006203cc1a500a5017e76e805e8007000c602407180060842032c0031181017e0018c0c80b3000c53d4053800625da024c0031419011e0018be0807f000c609403d80062d12019c003182d009e00188148047000c60d401f80062bb200cc003148d005e1e78010800b049c0084003800605ac00240038032000c45c818f0006301c01380110c16128c0598013003e0064002818f001a000c03180230252005c6c5833f0f0a12d4044815f0e7201e45b94023804e17349d7803c803f004c05c800480330064054849f001e082401f4019802e0014a1e8012800b004c019885f0ee61b6c00c8027000a007c0ce81b500220abc1439341027500160198019032a011c090802315d22bac324817b0009011e02382cb006600640ca8023009224d4575885f0ef21984069826d22ba45bc2a79103162d012642f87711eaa1de433085cd12621f5c5678ad122de470c5568081226d008e019885f0ee61b6c0118018808f00641508047036a4d040084047803e0062019c019003e006401980470092004415081b5268101260c78a7c808f00640bb802680670064019801f033a063c02c80268067063c577801900ca1dcc36d802383f6009a00cc019002e004c001827702462f9a00cc013004e063c00180650ee6011c00c833705e61d5c821817b026e0cfc1328041162a2c3c8b78b10803300cc023803d004e004c0c7801900ca1dcc36d87711eaa1bc40114047804e004c02380b3015a01943be864f031e00348af804902f2038438f80108093011c056804a808f01943b986db004e0c641588287002201fc01ec00315c900ce0018b3c804f00340c78a0f0022004c019800d004e282c0c7803d096a470c504403d801a282c504803d007e128c80e845b10b21d3c00b403d9f721df432787711eaa17340b5800d22de2ab4132833f1d8e005c6df80a2806700340018a04804f000c0098195004d00660018c06800b217c3b88f550ef219848828187226d000e097800d002201943b98741000a063c00c8033008e13f423484730026000c27f83b507721dc43bc86610ea61b6c11480490b9a143c1438185007a2ba457587db01322b0a01ec003067a01943be864f0ee61d4c0948dbf1f0a0cfc106821d1b9a069c25a841b246e1c3c01e90511681012619e822915de305440c8a0f054204a41588f85051e087404581a6808f01943be864f0ee61b6c2cf84e515d22d045f5871f001a02b410040338032000c05c807115c50066002818f0006011c019801900ca1dcc3a08d5b076a0ee468d85cd0ee23d543a9843908da061414b804916862ab4188915a809301943be864f0ee23d546d3924b2122481c858843b011a095c40881ec80330c3c19e800d003100ce0c78c15031e01943b987410db6356c2398319001a283a002c01100060cf42a480050025006603287730de21b6c5748a091682032460a400380260064001828303ba00ca00cc003012200cc03287730db61d04006804900a6356c00c8d8308e64afa00cc00d0092282c001803300ca1dcc3a080531a3606840d48d5b012200644db87b70ef2183c3a986db05960dbc4d4903b213e48e47ac9199072a097c106820f042e329c8158097257d014e04889af009302440018033003213ec02989b300be01246c1893c80a7000c00c8091006601943bc866100a601f42c082650afa1dcc3a08d1b135a067470f405380060064048803300ca1dcc3a0836f09f6144c650805300bd01f604980030066006404880650ee61b6c3a0807d063202bc024c093000600cc03287730db6422c0d4801901220c6417986f10e821dc416584fb0b9a028404a804900bd02562e680650ee61d4c3b884e50aa6470c8c8868d096a114420d8357002101f60018033012201943b987530e8200641b78121128624f468d915b263245ba024c1e71da6012438e86c3012a01f2049c00300660bcc00680190122245c053891303ce360c7698907141200cc03287790cc21dcc3a982cb06de44dc8ad81c922dd0246001803300ca1dcc3a98741003235640488093001a0bcc50481e11ab6154c2aa8551145a079c6c18ed313ba361c9ed86b3072a0d1c20e4093800600cc03287731ab2024a048c003006601943b98d590126000c006803300ca1de4330857f0afa02443b98d590ea61d041b78a0903c24f849614003813a337c001818f014902764a38003031e02940c7809d12f102ae13483428143139c1249190813b000c097870d0342)) (q (ReplayFast.packedGroup 6 0x52c0af803f0d5601e201fc0cd007d01365198a2b1426000404880cd012a33a200bc01f13810016002801f001a27040098023001a007c002818f002e28240268a0f001a007c4e189ff00fa126422980cd0c5612dc50580750f7202ac55690bd140a1e2c138826900e60f741bc404d80ea01169078a0e8083003400f8049019a01e200bc00d000a01d4002801f1382010400280170026028c022826d1219011604d8a06808300140c78a0e807f144c01dc09107de3a8a00bc013003e001401180e5031e02942d9800d02fe28cc00b8058800b00140094021811249aa002c03b0042001401f8499003e29dc2a9818f014615bc7a0403f804a001400f8a6c8077001400f8a788043063c002801f14f900160c7828900420014020802500f203342ef845309321fdc34a86e70e5e03dc07c872b00c21214243808704be10dc0d885ff0975001600286d9234900162ec802105121b94396803b0026008c03c8005019a1cac03084530fee12141a98189090e1a5425b851701ee03e4043815c8077008424c804680433eb436c86db0dca1c0c01d8021031e00ec24c803e80431dbc1a4802080533eb436d87030db23d540628d2f207e0d2421d826106e600a41ba403b831e004c0448fad007649ac01f80cd1d4d00fe009802317c50076004844500aa00fa000c0010abe007c53b40018002157c08740178c460b2c42c80130112284c06683490932114c8e284b524d6005c005c06d1d3d001e235846902fa0ac2000c001000e013427182890baa4bb47f786d908e63eb2003c01d009e002c00084e3051215a42ac856b0baa0d24061876f000e0304381838308fe0094028401d80020a242b5804506923e5400e86e70ce61b6c38290a300d60dca026c453008d0116000800b09c60a242af85590baa153c02980a100f2114c1c186e700c2029c019804480174634000c55f0002002c040404780f200960118012801700042ac855f001500062af8559004a00cc02382890db23e7437280011f29011e0d991a511f500962af8c00800317542b585690002013c28a81d5009a1dbc1a487050f160dd41b98d2f04d60a240128fad008e1b62012c0e7004901361a482890dce199433986db07061e4438290a31f5a025c6978373034609ac0ef81ed0b46115c25c40478a1e11fc0f840018abe15642a78001001601940538046801706cc0294001851215642b585d50692015c0268001001601dc95986990ce606bc3828655211e0dca02bc54f0ab2157c0498057010a0d2414485690ad617540618f950ede14540638007096a0304381838308a21232049c2890abe15a42ac856b0a9e024c04e40079a8a001c6ce409383660d2401980a710961ecc049409d80660d2447d88370127030c3954057987206cc053897c80a301e41a482890abe01441b987030db60ac4059809280a315a403c85d5069246342b5855900a2013c061876f000e351414483750e061b6c15884e30706027402b40c38ce61c14060c375000e0dca028c4e305120d242ea801d05a61bac339860f0e0a14841b98051000d024e01988cc805f00bc04940559f0e015205fc1f700a902f60ff8054817307f402a407b9dae39b4765807b1df100ce0198054813b10ec23f80970e8206a40d0855b09720e5c0db87348133075c12b83e080d7138c04c81a10352023403581a506920a242ec809d009e4acc0c586e708d60e0a04ec08d051204f408e8de30b121e243c581650db619cc12c406b8512176421d903f0f121e2c36d83830ce63eb43b780e700d502662718349051217648cd8d2f0d22340c6a281a103521e2404686db1f5a1244035c06b2155024e6078c190aa23052017c0930ab200ba049cc111832157c6054055813a004a013c027139a0152041c0830132022400940118022024a001c1f3000502de0b08002815f004443640aba2fa000a054c1170005029e6a58002814b32f400140a3a396000a050d0bb0005027e7dd8002813b12bc00140999f4a000a044c641000502162f280028107178c001408180222dc203fc011149901e60088b3680eb00444f0407180222cfa036c01106d901960088b7280c70044447405f8022225a02cc01113dd015600889f080a700445c04049802226f2023c011129d01160088840808300443fa403f8006045c35b403d8006330402a40338616000a013c01113763f82011ccc10005007e8b08002803304b450240038006004605b8012800b114c2eb850e800701c4011800d007e00f400c8081000a154c008800309ca012400f805305160d1419e8d13042a004c0138e790f0e045405680b327160192013c345004e13942a9815f00821c0c3c49091155a18b413885d703e210b4219853c8023001401e80190102012400f805300be4bfc08a854b00fe01d48128010803300f41148005003209b404c8033003e0d141458083007d00ce19882a100da00fc02385530bae43fc0448750800b00140194019800a00cc00c818f004600fc040803d23be016200cc0050066007c038801900b2008c0298045007d006601e80710182001400f8099003200cc02c833d0026008c0138063015a02cc058806502f24e2c02081150dce1c0c018808500b61dbc05582710aba073a031c5d9067a08a418c87870db2057c7aa86e51ffe066c9059350800b004c006804900f200140ca800300fa) (q (ReplayFast.packedGroup 5 0x453a80370032003c85186df0c0e140a007c019000206944b880090066000c00780010032004c03488bb005e4e82007c3c1000600241a48037006600040368f13001e22ea003c0b3000d00260008c0e800f010c01440038026000405180708003000400b80030032001c00080170032000c01b8015000a00cc05b8012800f02cc0078289000d00060018005031e0024005801f0066006400d80a9002200040118c31004201e2011c0b30bba0a2422980cd0fee1a54373872f01f203dc3958061090e021c1ea81db20c64dcc015802d00de0aca000c5dd051223c402f879b015e232400090f7207e0f8404c84530f121e2c3c881d5236a1b6c33a864f09d6145c7d68375090602d4058808d096e07b2008c289000a063c00888f100be02bc464808f11ba1c04a0b40118022008424c8c308037008c007801a804700640018289031e002c00f803311e2017c05780011cce43dc81f83e1033a09943c4879103a61b6c32782051f5a0dd401a80ad02be04fc08a805b1c7221e200dc0190006063c005801b0046009461840238032000c00d8021008d006e2ee828908a6033404887f70071000e00f800b14e6008c2368023000a00cc00d82290006004c222800f016d006e0028023013e021400f80330032006c00f8033107a12644904023800a063c00f80190046069453e807f0baa000480f801300ce28e2011c0050046007c009867f123d008e002801f0066006401b801b0116247a00dc01b10d1001e8d28635006e001c23a402180024e8200cc0130066216400b800f000a06cc00c80671409006600281b3002e00641e0803310b2003c00f818f004e01b47894017802642b4002400b836600160198005031e230c00f80050042002c00b88bd108a477c4344017802e004c96985b7015500860028062802f063c002800d10b2007c03180130046230c45c886911661e6414485d908a600c41c184e51179002e45f8005801a002c05980048017004c005818f002e007c0228048802f063c00582cb004e0cfc05285b52399002e002846f0015004624c80788017002c0a680130016005c012814b02be063c74f80cd0082285450986ab0079002e0098005015a0224005926b0575002e005805d0112001405684db02aa33ba005c03b0026003c0088017031e001401080cd001e0b2c056804b001500ee0098023001e004400b82cb000a02b40c78a15142600ec01080e5057602f405c80bf006a05b403d833100d900ee03c82cb01ca07a4487833d02da060415d40118026008c00b814b0106063c0088a2d142a033401d4011831e005c00980230106013405d808302be00fc8e98010807f) (ReplayFast.packedGroup 1 0x20c000818f002600142bb801c800300340058083031e007c019801900060004004800f105a23a40038aa2801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31398 : (runProg 6 (evenMask 217) (s31398,get4 s31398 0) p31398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h78 h79 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have good : Claims4 f s31398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4519 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1829,Z1829⟩,⟨(R Z3119 u116 116),(R Z6674 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4820,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5474 u48 48),Z1223,Z1223⟩,⟨Z2207,(R Z5853 u117 117),Z2207,Z2207⟩,⟨Z3385,Z7119,Z3385,Z3385⟩⟩,⟨⟨Z580,Z4901,Z580,Z580⟩,⟨Z1433,(R Z5563 u45 45),Z1433,Z1433⟩,⟨(R (R Z2585 u54 54) u58 58),Z6184,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3614,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),Z5282,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R Z5647 u117 117),Z1641,Z1641⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6434 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5397 u48 48),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5795 u45 45),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6755,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5492 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2257 42),Z5956,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3469,(R (R Z7263 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5213,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1495,Z5584,Z1495,Z1495⟩,⟨(R Z2637 u52 52),Z6244,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3689,Z7798,Z3689,Z3689⟩⟩,⟨⟨Z873,Z5300,Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z5673 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2947 57),(R Z6496 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨(R (R Z2052 u38 38) u48 48),Z5816,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 Z3302 126),(R (R Z6867 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z480,(R (R Z4857 u38 38) u102 102),Z480,Z480⟩,⟨Z1336,Z5509,Z1336,Z1336⟩,⟨Z2430,Z6004,Z2430,Z2430⟩,⟨Z3521,(R (R Z7488 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5233,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1554,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1554,Z1554⟩,⟨(R (R Z2743 u54 54) u61 61),Z6304,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3776,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5316 u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5696,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 Z2963 121),(R Z6560 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4303⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4798,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1148 7),(R (R Z5443 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5833 u45 45) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z6975,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4885 u48 48) u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1388,(R (R (R Z5534 u38 38) u45 45) u102 102),Z1388,Z1388⟩,⟨Z2507,Z6068,Z2507,Z2507⟩,⟨Z3569,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z775,Z5253,Z775,Z775⟩,⟨Z1586,(R Z5629 u45 45),Z1586,Z1586⟩,⟨Z2837,Z6360,Z2837,Z2837⟩,Z3829⟩,⟨⟨Z943,(R (R Z5341 u38 38) u102 102),Z943,Z943⟩,⟨Z1793,(R (R Z5723 u38 38) u102 102),Z1793,Z1793⟩,⟨(R u121 Z3045 121),(R Z6614 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4391 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5369 u38 38) u102 102) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1845,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1845,Z1845⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6688,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4824,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5479,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u108 108),(R Z5859 u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3412,Z7137,Z3412,Z3412⟩⟩,⟨⟨Z593,Z5195,Z593,Z593⟩,⟨(R u84 Z1438 84),(R (R Z5568 u48 48) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3619,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z825 1),(R Z5286 u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1655,Z5651,Z1655,Z1655⟩,⟨Z2914,Z6448,Z2914,Z2914⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4659 u48 48) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5408 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z5800 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4844,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z5968,Z2336,Z2336⟩,⟨Z3488,(R (R Z7292 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z635 78),(R Z5218 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,Z5589,Z1499,Z1499⟩,⟨Z2657,Z6260,Z2657,Z2657⟩,⟨Z3713,(R Z7808 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z884,Z5304,Z884,Z884⟩,⟨(R u65 Z1701 65),Z5679,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2951 121),Z6514,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4191⟩⟩,⟨⟨⟨Z87,(R Z4777 u48 48),Z87,Z87⟩,⟨Z1125,Z5430,Z1125,Z1125⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5820 u45 45) u48 48),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3306 126),(R (R Z6883 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z496,Z4870,Z496,Z496⟩,⟨Z1340,(R Z5514 u48 48),Z1340,Z1340⟩,⟨(R u79 Z2437 79),(R Z6014 u108 108),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3528,(R Z7535 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5238,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1560,(R Z5617 u45 45),Z1560,Z1560⟩,⟨(R u126 Z2813 126),Z6320,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3783⟩,⟨⟨Z907,(R Z5323 u117 117),Z907,Z907⟩,⟨(R (R Z1763 u102 102) u106 106),Z5701,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6572,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4802 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5452,Z1191,Z1191⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5837 u45 45),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3351,(R (R Z6990 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z548,Z4889,Z548,Z548⟩,⟨Z1392,(R (R (R Z5538 u38 38) u102 102) u117 117),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7663 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R Z5259 u38 38) u102 102),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R u79 Z1595 79),(R (R Z5634 u48 48) u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2842,Z6376,Z2842,Z2842⟩,Z3835⟩,⟨⟨Z958,Z5346,Z958,Z958⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z5727 u38 38) u45 45) u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z3055 121),Z6632,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4541 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,Z5384,Z1027,Z1027⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R (R Z5747 u38 38) u102 102) u117 117),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 Z3197 126),(R (R Z6702 u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4829,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5483 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),(R Z5864 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3427,Z7193,Z3427,Z3427⟩⟩,⟨⟨(R Z597 u108 108),(R Z5200 u45 45),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1458,Z5574,Z1458,Z1458⟩,⟨(R Z2612 u116 116),(R Z6218 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3644,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5291 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1659,Z1659⟩,⟨(R Z2927 u116 116),Z6468,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5414 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5806,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3259,(R (R Z6844 u28 28) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u42 Z450 42),Z4848,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5501,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),Z5980,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z680 78),Z5222,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5595,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2661 u116 116),Z6276,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,(R Z7823 u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z891 84),(R Z5308 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,(R Z5687 u48 48),Z1712,Z1712⟩,⟨(R u121 Z2955 121),(R (R Z6528 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5435 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5824 u45 45) u117 117),Z2083,Z2083⟩,⟨Z3319,Z6916,Z3319,Z3319⟩⟩,⟨⟨(R Z514 u15 15),Z4874,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1362 u28 28),Z5518,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2489,Z6028,Z2489,Z2489⟩,⟨Z3546,(R (R Z7593 u28 28) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5243 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1568,(R Z5621 u117 117),Z1568,Z1568⟩,⟨Z2826,(R Z6334 u108 108),Z2826,Z2826⟩,Z3801⟩,⟨⟨Z915,Z5328,Z915,Z915⟩,⟨Z1771,Z5706,Z1771,Z1771⟩,⟨(R u57 Z3021 57),(R Z6586 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4357⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4810,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1202,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1202,Z1202⟩,⟨(R u42 Z2151 42),(R (R Z5843 u48 48) u117 117),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3359,Z7019,Z3359,Z3359⟩⟩,⟨⟨Z557,Z4893,Z557,Z557⟩,⟨Z1423,(R Z5551 u45 45),Z1423,Z1423⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5263 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1614,(R Z5639 u117 117),Z1614,Z1614⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z6396 u52 52) u116 116),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z3858⟩,⟨⟨(R u84 Z999 84),Z5351,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R (R Z5731 u38 38) u45 45) u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z3059 121),(R (R Z6646 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4549 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5392 u45 45),Z1046,Z1046⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5751 u38 38) u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z3203 126),(R (R Z6712 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5487 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2246 42),(R Z5869 u117 117),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z5208,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5578,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2631,(R (R Z6228 u52 52) u116 116),Z2631,Z2631⟩,⟨Z3651,(R (R Z7789 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R Z5296 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R Z5660 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4711 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5420 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z5811 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3292 126),(R Z6859 u108 108),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4853 u38 38) u102 102),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1317,(R Z5505 u117 117),Z1317,Z1317⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z5996,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3505,(R (R Z7449 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z689 78),(R Z5228 u48 48),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1544 126),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2665,(R (R Z6288 u52 52) u116 116),Z2665,Z2665⟩,⟨Z3756,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z897,Z5312,Z897,Z897⟩,⟨(R u42 Z1732 42),(R Z5691 u48 48),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 Z2959 121),(R Z6540 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4269 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4788 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5439 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R (R Z5828 u45 45) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3324,(R (R Z6957 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4879 u45 45) u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1366 u28 28),(R Z5525 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6048,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3563,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5247 u38 38) u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1580,(R (R Z5625 u45 45) u48 48),Z1580,Z1580⟩,⟨Z2830,(R (R Z6344 u52 52) u116 116),Z2830,Z2830⟩,Z3823⟩,⟨⟨(R Z938 u20 20),(R Z5336 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R (R Z5719 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u57 Z3031 57),(R (R Z6596 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4815 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1206,(R (R Z5461 u38 38) u102 102),Z1206,Z1206⟩,⟨Z2196,(R (R Z5849 u48 48) u117 117),Z2196,Z2196⟩,⟨Z3376,Z7044,Z3376,Z3376⟩⟩,⟨⟨(R Z570 u28 28),Z4897,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1428 84),Z5558,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R (R Z7703 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5267 u38 38) u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R Z6412 u28 28),Z2878,Z2878⟩,Z3862⟩,⟨⟨(R u84 Z1007 84),Z5358,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,(R (R (R Z5735 u38 38) u48 48) u102 102),Z1822,Z1822⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6664,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4469 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5366 u38 38) u48 48) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1831,(R (R Z5740 u38 38) u102 102),Z1831,Z1831⟩,⟨(R Z3120 u108 108),Z6680,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),Z4821,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5475,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2210,Z5854,Z2210,Z2210⟩,⟨Z3386,(R Z7128 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z583,Z4902,Z583,Z583⟩,⟨(R u84 Z1434 84),(R Z5565 u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6188,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3615,(R Z7740 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),Z5283,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,(R Z5648 u117 117),Z1649,Z1649⟩,⟨Z2907,Z6440,Z2907,Z2907⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5401 u48 48),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5796 u48 48),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3211,(R (R Z6762 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4838 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2258 42),Z5960,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3470,(R Z7274 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5214 u45 45),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1496,Z5585,Z1496,Z1496⟩,⟨Z2651,Z6248,Z2651,Z2651⟩,⟨Z3691,(R Z7799 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z881,Z5301,Z881,Z881⟩,⟨(R u65 Z1695 65),Z5674,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6500,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4772,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5427 u117 117),Z1121,Z1121⟩,⟨(R Z2055 u48 48),(R (R Z5817 u45 45) u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3303 126),(R Z6874 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4858 u38 38) u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1337,(R (R Z5510 u38 38) u102 102),Z1337,Z1337⟩,⟨(R u79 Z2431 79),Z6008,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3522,(R Z7502 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5234,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1555,(R (R Z5605 u38 38) u102 102),Z1555,Z1555⟩,⟨(R (R Z2744 u54 54) u61 61),Z6308,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3778⟩,⟨⟨(R u84 Z904 84),Z5318,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5697,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 Z2964 121),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5447 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z5834 u45 45) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩,⟨⟨(R Z543 u67 67),(R Z4886 u48 48),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1389,(R (R (R Z5535 u38 38) u48 48) u102 102),Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R (R Z6094 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7656 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z5255,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u79 Z1589 79),(R Z5631 u45 45),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2838,(R Z6364 u28 28),Z2838,Z2838⟩,Z3830⟩,⟨⟨(R u84 Z945 84),Z5343,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,(R (R Z5724 u38 38) u102 102),Z1794,Z1794⟩,⟨(R u121 Z3046 121),Z6620,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4531 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5370 u38 38) u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1848,(R (R Z5744 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4825,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5480,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u108 108),Z5860,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3413,(R Z7141 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z594 u108 108),Z5196,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5569 u48 48),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2608 u116 116),Z6208,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,(R (R Z7759 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),(R Z5287 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1656,Z5652,Z1656,Z1656⟩,⟨Z2924,Z6452,Z2924,Z2924⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4671 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5801 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6830,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4845 u117 117),Z436,Z436⟩,⟨Z1282,Z5498,Z1282,Z1282⟩,⟨Z2339,Z5970,Z2339,Z2339⟩,⟨Z3489,(R Z7333 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z641 79),Z5219,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1530 126),(R Z5590 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2658,Z6264,Z2658,Z2658⟩,⟨Z3715,(R (R Z7810 u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z885 u20 20),Z5305,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5684 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2952 121),(R Z6518 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z5431,Z1126,Z1126⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z5821 u45 45) u48 48),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3315,Z6904,Z3315,Z3315⟩⟩,⟨⟨Z497,Z4871,Z497,Z497⟩,⟨Z1341,Z5515,Z1341,Z1341⟩,⟨Z2439,(R Z6016 u108 108),Z2439,Z2439⟩,⟨Z3531,(R (R Z7537 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5239 u45 45),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1562,(R Z5618 u48 48),Z1562,Z1562⟩,⟨(R u126 Z2816 126),Z6324,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3784⟩,⟨⟨Z908,Z5324,Z908,Z908⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5702 u117 117),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩,(R Z4339 u45 45)⟩⟩,⟨⟨⟨Z247,Z4804,Z247,Z247⟩,⟨Z1196,Z5453,Z1196,Z1196⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5839 u48 48) u117 117),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3352,(R (R Z6997 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z551,(R Z4890 u117 117),Z551,Z551⟩,⟨Z1393,(R (R Z5539 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u57 Z2521 57),Z6110,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3577,(R (R Z7665 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u79 Z1598 79),(R Z5635 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2843,Z6380,Z2843,Z2843⟩,Z3837⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5347,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z3056 121),Z6636,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4543 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z5387,Z1032,Z1032⟩,⟨(R Z1867 u116 116),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z3199 126),(R (R Z6704 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4830 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R (R Z5484 u45 45) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,(R Z5865 u117 117),Z2241,Z2241⟩,⟨Z3428,(R (R Z7200 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z598 u108 108),Z5203,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1461,Z5575,Z1461,Z1461⟩,⟨Z2613,(R Z6220 u108 108),Z2613,Z2613⟩,⟨Z3645,(R Z7772 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R Z5292 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z5657 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2928,Z6472,Z2928,Z2928⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5416,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5807 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3260,(R Z6852 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4850 u38 38) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5502,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u110 110),Z5984,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z681 78),Z5223,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1539 126),Z5596,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2662 u116 116),(R Z6280 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3722,(R (R Z7825 u52 52) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z892 84),(R Z5309 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u42 Z1714 42),(R Z5688 u48 48),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u121 Z2956 121),Z6530,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4229⟩⟩,⟨⟨⟨Z141,Z4783,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5436 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5825 u45 45),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R Z515 u15 15),Z4875,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1363 u28 28),Z5519,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2490,Z6036,Z2490,Z2490⟩,⟨Z3547,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5244,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1571,Z5622,Z1571,Z1571⟩,⟨Z2827,(R Z6336 u108 108),Z2827,Z2827⟩,Z3803⟩,⟨⟨Z917,(R (R Z5329 u38 38) u102 102),Z917,Z917⟩,⟨Z1773,Z5707,Z1773,Z1773⟩,⟨(R u57 Z3022 57),(R Z6588 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4359⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4811,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1203 u20 20),(R (R Z5458 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5844 u48 48),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3372,(R (R Z7025 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4894 u117 117),Z561,Z561⟩,⟨(R u84 Z1425 84),(R Z5552 u48 48),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2542 121),(R Z6154 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R (R Z7693 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5640,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6400,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,Z3859⟩,⟨⟨(R u84 Z1001 84),(R (R Z5352 u38 38) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1818,Z1818⟩,⟨(R u121 Z3060 121),(R (R Z6648 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4437 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4551 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R (R Z5393 u45 45) u117 117),Z1049,Z1049⟩,⟨Z1871,(R (R Z5752 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u126 Z3204 126),Z6739,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4834 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R Z5488 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,(R Z5870 u117 117),Z2250,Z2250⟩,⟨Z3443,(R (R Z7253 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),Z5209,(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5580,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2632,Z6232,Z2632,Z2632⟩,⟨Z3663,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z859,(R Z5297 u48 48),Z859,Z859⟩,⟨(R u1 Z1677 1),(R (R Z5661 u38 38) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2941 57),(R (R Z6486 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4025⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4719 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5423 u45 45),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5813 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3293 126),(R (R Z6861 u52 52) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z469,(R (R Z4854 u38 38) u102 102),Z469,Z469⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z5998,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3506,(R Z7452 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z692 78),Z5230,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2735,Z6292,Z2735,Z2735⟩,⟨Z3757,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z899,Z5313,Z899,Z899⟩,⟨(R Z1735 u38 38),(R Z5692 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2960 121),(R Z6544 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4271 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4790,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5440,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z5829 u45 45),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z6958,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z526 79),(R Z4882 u45 45),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1369,Z5527,Z1369,Z1369⟩,⟨(R (R Z2503 u108 108) u110 110),Z6052,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5249,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1582 79),(R Z5626 u45 45),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2831,Z6348,Z2831,Z2831⟩,Z3826⟩,⟨⟨(R Z940 u20 20),Z5337,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1789,(R (R Z5720 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u57 Z3032 57),Z6600,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4377 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z313 7),Z4817,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1207 u20 20),(R (R Z5462 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,(R Z5850 u48 48),Z2198,Z2198⟩,⟨Z3378,(R (R Z7051 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z574,(R Z4898 u117 117),Z574,Z574⟩,⟨(R u84 Z1429 84),(R (R Z5559 u45 45) u48 48),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2560,Z6174,Z2560,Z2560⟩,⟨Z3610,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z800 78),(R Z5278 u48 48),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1637,Z5644,Z1637,Z1637⟩,⟨Z2888,Z6416,Z2888,Z2888⟩,Z3863⟩,⟨⟨(R u84 Z1008 84),Z5360,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1823,(R (R (R Z5736 u38 38) u48 48) u102 102),Z1823,Z1823⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6666 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4471 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5367 u38 38) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,(R (R Z5741 u38 38) u102 102),Z1833,Z1833⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6682 u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4822 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5476,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2212,(R Z5857 u117 117),Z2212,Z2212⟩,⟨Z3388,(R (R Z7133 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z586,Z4903,Z586,Z586⟩,⟨(R u84 Z1435 84),(R Z5566 u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2592,Z6192,Z2592,Z2592⟩,⟨Z3616,(R (R Z7750 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z819 1),Z5284,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1653,(R Z5649 u117 117),Z1653,Z1653⟩,⟨Z2908,(R (R Z6442 u52 52) u116 116),Z2908,Z2908⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4635 u45 45) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5405,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z5798 u48 48) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3231,Z6784,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),Z4840,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5495 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z5962,Z2262,Z2262⟩,⟨Z3471,(R (R Z7285 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z631 78),(R Z5215 u48 48),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,Z5586,Z1497,Z1497⟩,⟨Z2655,Z6252,Z2655,Z2655⟩,⟨Z3696,(R (R Z7801 u52 52) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z882,Z5302,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2949 121),Z6508,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4773 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,Z5428,Z1123,Z1123⟩,⟨Z2073,(R (R Z5818 u45 45) u48 48),Z2073,Z2073⟩,⟨(R u126 Z3304 126),(R (R Z6876 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4868 u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5512,Z1338,Z1338⟩,⟨Z2433,Z6010,Z2433,Z2433⟩,⟨Z3524,(R (R Z7510 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5235,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1557,(R (R Z5606 u38 38) u102 102),Z1557,Z1557⟩,⟨(R Z2745 u61 61),(R Z6312 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3780⟩,⟨⟨(R u84 Z905 84),(R Z5319 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u102 102),(R Z5698 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4317⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5449,Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R Z5835 u45 45),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3339,Z6979,Z3339,Z3339⟩⟩,⟨⟨Z546,(R Z4887 u48 48),Z546,Z546⟩,⟨Z1390,(R (R Z5536 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z6100,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7659,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5256,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u79 Z1591 79),(R Z5632 u48 48),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2839,Z6368,Z2839,Z2839⟩,Z3832⟩,⟨⟨(R u84 Z947 84),(R Z5344 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1799,Z1799⟩,⟨(R u121 Z3047 121),(R (R Z6622 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4535 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,(R (R Z5371 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1851,(R (R Z5745 u38 38) u102 102),Z1851,Z1851⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z6696 u52 52) u108 108) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4826,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5481 u45 45) u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2238 u108 108),Z5861,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3422,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5197 u38 38) u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1443,(R Z5571 u48 48),Z1443,Z1443⟩,⟨(R Z2610 u116 116),Z6212,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3633,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5288 u45 45) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1657,(R (R Z5654 u38 38) u102 102),Z1657,Z1657⟩,⟨(R Z2925 u116 116),(R Z6456 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4673,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z5411,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5803 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6835 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4846,Z440,Z440⟩,⟨Z1288,(R Z5499 u117 117),Z1288,Z1288⟩,⟨(R Z2342 u110 110),Z5972,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩,⟨⟨Z644,Z5220,Z644,Z644⟩,⟨(R u126 Z1533 126),(R Z5591 u48 48),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2659,Z6268,Z2659,Z2659⟩,⟨Z3716,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z886 u20 20),Z5306,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5685 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2953 121),Z6524,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4779,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R (R Z5432 u38 38) u102 102),Z1127,Z1127⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5822 u45 45) u48 48),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4872 u117 117),Z503,Z503⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R u79 Z2440 79),Z6020,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3534,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5240 u48 48),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1564,Z5619,Z1564,Z1564⟩,⟨(R (R Z2821 u102 102) u117 117),Z6328,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z3787⟩,⟨⟨Z909,Z5326,Z909,Z909⟩,⟨Z1765,(R Z5704 u117 117),Z1765,Z1765⟩,⟨(R u57 Z3019 57),Z6580,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4345⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4807,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1197,(R (R Z5455 u38 38) u102 102),Z1197,Z1197⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5840 u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3353,(R (R Z7007 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z553,Z4891,Z553,Z553⟩,⟨Z1421,(R (R Z5540 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u57 Z2524 57),Z6112,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,(R Z7674 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z1601 u87 87),(R Z5636 u48 48),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2856,Z6392,Z2856,Z2856⟩,Z3839⟩,⟨⟨(R u84 Z997 84),(R Z5348 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u67 67),(R (R (R Z5729 u38 38) u45 45) u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z3057 121),(R Z6638 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4545 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,Z5389,Z1038,Z1038⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5749 u38 38) u102 102) u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z3200 126),Z6708,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4831 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5485 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2244 42),Z5866,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3433,(R Z7244 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z599,Z5205,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5576,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2626,Z6224,Z2626,Z2626⟩,⟨Z3647,(R (R Z7774 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5294 u48 48) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R Z5658 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2929 u116 116),Z6476,(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5418,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3261,Z6856,Z3261,Z3261⟩⟩,⟨⟨(R u42 Z460 42),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5503 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5988,Z2401,Z2401⟩,⟨Z3501,Z7428,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5224 u38 38) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1541 126),Z5597,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2663 u116 116),Z6284,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3752,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u84 Z894 84),Z5310,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u42 Z1720 42),(R (R Z5689 u48 48) u117 117),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4786,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),Z5437,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5826 u45 45),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3321,Z6926,Z3321,Z3321⟩⟩,⟨⟨(R Z516 u15 15),(R (R Z4876 u45 45) u48 48),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1364 u28 28),Z5520,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2500,Z6040,Z2500,Z2500⟩,⟨Z3548,(R Z7601 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5245,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1574 u15 15),Z5623,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2828,Z6340,Z2828,Z2828⟩,Z3805⟩,⟨⟨Z932,(R Z5333 u48 48),Z932,Z932⟩,⟨Z1782,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1782,Z1782⟩,⟨(R u57 Z3029 57),Z6592,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4365⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4812,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1204 u20 20),(R (R Z5459 u38 38) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5846 u48 48),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3373,(R (R (R Z7032 u52 52) u108 108) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z564,Z4895,Z564,Z564⟩,⟨Z1426,(R Z5555 u117 117),Z1426,Z1426⟩,⟨(R u121 Z2547 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5265 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2876 u87 87) u103 103),Z6404,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3860⟩,⟨⟨(R u84 Z1002 84),(R Z5355 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1819,Z1819⟩,⟨Z3071,Z6652,Z3071,Z3071⟩,Z4465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4599,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R Z5394 u45 45),Z1054,Z1054⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5791 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 Z3206 126),(R (R Z6746 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5490 u48 48) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z5871 u117 117),Z2252,Z2252⟩,⟨Z3445,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z5210,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1473 u61 61),(R Z5581 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2634 u52 52),Z6236,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3666,(R Z7793 u108 108),Z3666,Z3666⟩⟩,⟨⟨Z864,Z5298,Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5662 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2945 57),(R (R Z6488 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5424 u48 48),Z1108,Z1108⟩,⟨Z2030,Z5814,Z2030,Z2030⟩,⟨(R u126 Z3294 126),Z6864,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4855 u38 38) u102 102) u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1325,Z5507,Z1325,Z1325⟩,⟨(R (R Z2427 u15 15) u45 45),Z6000,(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3517,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z695 78),(R Z5231 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5602 u38 38) u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6296,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,(R (R Z7848 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z901 84),Z5314,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4794,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z5831 u45 45),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩,⟨⟨Z529,(R Z4883 u48 48),Z529,Z529⟩,⟨Z1372,Z5531,Z1372,Z1372⟩,⟨(R Z2504 u110 110),Z6056,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3566,(R (R Z7641 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z754 79),(R Z5250 u45 45),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1583,(R Z5627 u45 45),Z1583,Z1583⟩,⟨Z2833,Z6352,Z2833,Z2833⟩,Z3827⟩,⟨⟨(R Z941 u20 20),Z5339,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,(R (R (R Z5721 u38 38) u102 102) u117 117),Z1790,Z1790⟩,⟨(R u57 Z3033 57),Z6602,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4379 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z4818 u45 45),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1219 84),(R (R Z5463 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2200,(R Z5851 u48 48),Z2200,Z2200⟩,⟨Z3382,(R (R Z7080 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z575,(R Z4899 u117 117),Z575,Z575⟩,⟨(R u84 Z1431 84),(R Z5560 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6176,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7733 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z803,Z5279,Z803,Z803⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6424,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3864⟩,⟨⟨(R u84 Z1010 84),Z5362,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R (R (R Z5737 u38 38) u48 48) u102 102),Z1825,Z1825⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6668 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4483 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5368 u38 38) u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1836,(R (R Z5742 u38 38) u102 102),Z1836,Z1836⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6684 u52 52) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4823,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5478,Z1235,Z1235⟩,⟨Z2213,(R Z5858 u117 117),Z2213,Z2213⟩,⟨Z3390,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z589,Z5194,Z589,Z589⟩,⟨(R u84 Z1437 84),(R Z5567 u48 48),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2596,(R Z6196 u28 28),Z2596,Z2596⟩,⟨Z3617,(R (R Z7755 u28 28) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5285 u45 45) u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,Z5650,Z1654,Z1654⟩,⟨Z2913,(R (R Z6444 u52 52) u116 116),Z2913,Z2913⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4647 u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5407,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5799 u48 48),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6791 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4842 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z5964,Z2334,Z2334⟩,⟨Z3472,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z632 78),Z5216,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1498,(R (R Z5587 u38 38) u102 102),Z1498,Z1498⟩,⟨Z2656,(R Z6256 u28 28),Z2656,Z2656⟩,⟨Z3708,(R (R Z7806 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z883,(R Z5303 u117 117),Z883,Z883⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2950 121),Z6512,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5429,Z1124,Z1124⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R (R Z5819 u45 45) u48 48) u117 117),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3305 126),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,(R Z4869 u48 48),Z493,Z493⟩,⟨Z1339,(R Z5513 u45 45),Z1339,Z1339⟩,⟨(R u79 Z2434 79),Z6012,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3527,(R (R Z7520 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5236 u38 38) u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1558,(R (R Z5607 u38 38) u102 102),Z1558,Z1558⟩,⟨(R u126 Z2809 126),Z6316,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3782⟩,⟨⟨(R u84 Z906 84),Z5321,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u106 106),Z5699,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z5451,Z1184,Z1184⟩,⟨(R u42 Z2138 42),(R Z5836 u45 45),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3341,(R (R Z6980 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z547,(R Z4888 u48 48),Z547,Z547⟩,⟨Z1391,(R (R Z5537 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u57 Z2515 57),Z6102,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7661,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z5257,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1592,(R Z5633 u48 48),Z1592,Z1592⟩,⟨Z2840,Z6372,Z2840,Z2840⟩,Z3833⟩,⟨⟨(R u84 Z952 84),(R Z5345 u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1805,Z1805⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,(R (R Z5372 u38 38) u102 102),Z1025,Z1025⟩,⟨Z1857,(R (R Z5746 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u126 Z3195 126),(R Z6700 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4827 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R Z5482 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2239 u108 108),Z5862,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3425,(R (R Z7172 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z596 u108 108),Z5199,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1447,(R Z5573 u117 117),Z1447,Z1447⟩,⟨Z2611,Z6216,Z2611,Z2611⟩,⟨Z3642,(R (R Z7765 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z5289 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1658,Z1658⟩,⟨(R Z2926 u116 116),Z6460,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4679 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5412 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5804,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3258,(R Z6839 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z443,Z4847,Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5500,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u110 110),Z5976,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3495,(R (R Z7341 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z679 78),Z5221,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1535 126),(R Z5594 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2660 u116 116),Z6272,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3718,(R (R Z7817 u52 52) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R Z887 u20 20),(R Z5307 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,(R Z5686 u45 45),Z1706,Z1706⟩,⟨(R u121 Z2954 121),(R (R Z6526 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4205⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5434,Z1128,Z1128⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5823 u45 45),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3318,Z6910,Z3318,Z3318⟩⟩,⟨⟨Z509,Z4873,Z509,Z509⟩,⟨Z1358,(R Z5517 u117 117),Z1358,Z1358⟩,⟨(R u79 Z2446 79),(R (R Z6022 u52 52) u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3545,(R (R Z7566 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5241,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1566,Z5620,Z1566,Z1566⟩,⟨Z2825,Z6332,Z2825,Z2825⟩,Z3789⟩,⟨⟨Z910,Z5327,Z910,Z910⟩,⟨Z1770,Z5705,Z1770,Z1770⟩,⟨(R u57 Z3020 57),Z6584,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4809 u117 117),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1198,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1198,Z1198⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5842 u48 48),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3357,(R Z7018 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z555,Z4892,Z555,Z555⟩,⟨(R u84 Z1422 84),(R (R Z5541 u38 38) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2535 121),Z6120,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R (R Z7676 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5262 u38 38) u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R (R Z2872 u103 103) u117 117),(R (R Z6394 u52 52) u116 116),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z3854⟩,⟨⟨(R u84 Z998 84),Z5349,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R (R Z5730 u38 38) u45 45) u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z3058 121),Z6644,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4427 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4547 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5391 u45 45),Z1044,Z1044⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5750 u38 38) u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 Z3201 126),(R (R Z6710 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4832,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),(R Z5486 u45 45),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2245 42),Z5868,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3437,(R (R Z7246 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5207,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5577 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2629,(R (R Z6226 u52 52) u116 116),Z2629,Z2629⟩,⟨Z3649,(R (R Z7780 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R Z5295 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2930 u116 116),(R Z6480 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4709 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5419,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3291 126),Z6858,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4852 u38 38) u48 48) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,(R Z5504 u117 117),Z1316,Z1316⟩,⟨Z2418,(R Z5992 u28 28),Z2418,Z2418⟩,⟨Z3503,(R Z7440 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z684 78),(R Z5227 u45 45),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5599 u38 38) u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2664 u116 116),(R (R Z6286 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R (R Z7832 u52 52) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z895,Z5311,Z895,Z895⟩,⟨(R u42 Z1726 42),(R Z5690 u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2958 121),(R Z6536 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4241⟩⟩,⟨⟨⟨Z163,Z4787,Z163,Z163⟩,⟨(R u7 Z1139 7),Z5438,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z5827 u45 45),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,(R (R Z6930 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z522,(R Z4877 u45 45),Z522,Z522⟩,⟨(R Z1365 u28 28),(R (R Z5521 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6044,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3550,(R (R Z7603 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5246,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1577 u15 15),Z5624,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2829,(R (R Z6342 u52 52) u116 116),Z2829,Z2829⟩,Z3806⟩,⟨⟨Z935,Z5335,Z935,Z935⟩,⟨Z1787,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1787,Z1787⟩,⟨(R u57 Z3030 57),(R (R Z6594 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4369⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4813,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5460 u38 38) u102 102) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,(R (R Z5847 u48 48) u117 117),Z2189,Z2189⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),Z4896,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1427,Z5556,Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R (R Z6164 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7701 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z5266 u38 38) u102 102),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5642,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6408,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3861⟩,⟨⟨(R u84 Z1004 84),(R Z5356 u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),Z1820,Z1820⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6656,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4607 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5396 u45 45),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z1897 u45 45),(R (R Z5792 u45 45) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3208 126),Z6753,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4836,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5491 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2256 42),Z5872,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3446,(R Z7261 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5211 u38 38) u102 102),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1487,(R Z5583 u117 117),Z1487,Z1487⟩,⟨(R Z2635 u52 52),Z6240,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R (R Z7796 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z871,(R Z5299 u117 117),Z871,Z871⟩,⟨(R u65 Z1692 65),(R Z5672 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2946 57),Z6492,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4033 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4770,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5425,Z1112,Z1112⟩,⟨Z2036,Z5815,Z2036,Z2036⟩,⟨(R u126 Z3301 126),(R Z6865 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4856 u38 38) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,Z5508,Z1328,Z1328⟩,⟨Z2428,Z6002,Z2428,Z2428⟩,⟨Z3519,(R Z7485 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5232,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1553,(R (R Z5603 u38 38) u102 102),Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u61 61),Z6300,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3775,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u84 Z902 84),Z5315,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,(R Z5694 u117 117),Z1754,Z1754⟩,⟨(R u121 Z2962 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4795 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1146 7),Z5442,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R (R Z5832 u45 45) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,(R Z6972 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z535,(R Z4884 u48 48),Z535,Z535⟩,⟨Z1384,(R (R Z5533 u38 38) u102 102),Z1384,Z1384⟩,⟨(R (R Z2506 u108 108) u110 110),Z6060,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3568,(R (R Z7648 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z758,(R Z5251 u48 48),Z758,Z758⟩,⟨(R u79 Z1585 79),(R (R Z5628 u45 45) u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2836,Z6356,Z2836,Z2836⟩,Z3828⟩,⟨⟨(R Z942 u20 20),Z5340,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,(R (R Z5722 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u57 Z3034 57),Z6610,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4387⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4819 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z5473 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,(R Z5852 u48 48),Z2202,Z2202⟩,⟨Z3384,Z7112,Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4900 u117 117),Z577,Z577⟩,⟨Z1432,(R (R Z5562 u45 45) u117 117),Z1432,Z1432⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6180,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R (R Z7737 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z5281 u117 117),Z811,Z811⟩,⟨Z1640,Z5646,Z1640,Z1640⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6428,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3866⟩,⟨⟨(R u84 Z1013 84),(R (R Z5364 u38 38) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,(R (R Z5738 u38 38) u102 102),Z1827,Z1827⟩,⟨(R (R Z3118 u108 108) u116 116),Z6672,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4485 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31398 ok31398)
