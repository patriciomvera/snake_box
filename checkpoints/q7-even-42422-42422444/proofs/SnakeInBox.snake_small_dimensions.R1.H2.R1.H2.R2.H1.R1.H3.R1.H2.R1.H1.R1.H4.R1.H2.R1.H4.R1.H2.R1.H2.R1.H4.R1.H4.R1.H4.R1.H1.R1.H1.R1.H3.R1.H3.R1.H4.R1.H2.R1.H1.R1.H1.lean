import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 6272631660065350516762) (lf 57349)) (node (lf 846764701413228692) (lf 136348502523962) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015642841255) (lf 8043681230626878980140) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 1035953265466703948) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7379382255801213173892) (lf 3244369) (lf 891802893152731172) (lf 7379382255801213173892)) (node (lf 11476967587) (lf 136348770959456) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 1026919677798481972) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369781412) (lf 5903651732698609958920) (lf 15369781412) (lf 15369781412))) (node (node (lf 10805715081) (lf 810731504870522904) (lf 10805715081) (lf 10805715081)) (node (lf 101166882275464) (lf 83569326784536) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874309) (lf 9150566945342316298294) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 6493947545257412608012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 819754097556504628) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 8486367050803601473564) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553310987325458780586000) (lf 8043744292016778559552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181687998) (lf 909828289731313684) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 1204357) (lf 3522861) (lf 738678306798600224) (lf 1204357)) (node (lf 10805829787) (lf 981894679258415176) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297269) (lf 8486466138791496826924) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690001999) (lf 8634112172065223917654) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 95118293082253) (lf 3391845) (lf 828759099868315690) (lf 95118293082253)) (node (lf 10773348923200854310916) (lf 8486204919017992585240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602263833815416992) (lf 1053941275965521972) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135255434215590) (lf 765686710423339016) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 12013707411) (lf 1026904286984699928) (lf 12013707411) (lf 12013707411)) (node (lf 1053936882281627786) (lf 1026904284635856920) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99740291233317385788735498) (lf 981894675969933370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663295664) (lf 6272640659568023879692) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1261025489527668744) (lf 98965106982964) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106114751766673) (lf 1080949679992700956) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761491) (lf 8634112159970596012096) (lf 1761491) (lf 1761491)) (node (lf 3326211) (lf 8191075027137100775446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 101165807730720) (lf 4630585349)) (node (lf 18143888220177) (lf 126450682920971) (lf 18143888220177) (lf 18143888220177)) (node (lf 1414164371814629418) (lf 7084369478396991160372) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 1053968763756265568) (lf 6510338081) (lf 6510338081))) (node (node (lf 647215) (lf 3309935) (lf 891809490222497840) (lf 647215)) (node (lf 125906229436549) (lf 7379508360984463310872) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953832472922519257092) (lf 8043645207327418089526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960349040712) (lf 909801898499457032) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182836931262867980292) (lf 963856091493089308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 130303739125901) (lf 8855211860285916020764) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448837) (lf 117654187327546) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 76972793823244) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 900819990092513334) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 8486529180390187106332) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 6494019608349008805910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3342661) (lf 936836690805915680) (lf 188423)) (node (lf 106113677893777) (lf 1053962168901124186) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356211743) (lf 864790089602433076) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 111063023337546) (lf 7600842271574581133446)) (node (lf 127005875364007) (lf 7896071238244798824472) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1026920777310109750) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 7674512144379207122956) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 900814492534374444) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 8412535038512355262492) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1117018059967332410) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 693635713455046676) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 819749696624312364) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 117654187327564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 999881586957123606) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 6494019610548032061466) (lf 548869)) (node (lf 1302559) (lf 981890280943468608) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 9150485875051465343020) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 1080990361923141708) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 352267) (lf 3359063) (lf 7453250308979743342630) (lf 352267)) (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744801) (lf 1116991671688069172) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 828750301493461000) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 83572212318232) (lf 14027071633) (lf 14027071633)) (node (lf 32438747488291) (lf 1080947480969445400) (lf 32438747488291) (lf 32438747488291)) (node (lf 12101532530700077023300) (lf 1080963973644025910) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129856716849) (lf 7453178237092054122508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 864790093561856052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446929) (lf 900805692481929244) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 8634040102376557953088) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105537) (lf 891794097059708948) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335431) (lf 3309873) (lf 7305658338692754096160) (lf 1335431)) (node (lf 10671579287) (lf 1026930672914726923) (lf 10671579287) (lf 10671579287)) (node (lf 12416639129) (lf 8486484153190006341676) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393756454942) (lf 1080983764853325914) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 774698310208405636) (lf 3359079) (lf 792727000287936554) (lf 774698310208405636)) (node (lf 99517413499043) (lf 6641602569237720039448) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 8855473082258443518004) (lf 5570601027) (lf 5570601027)) (node (lf 1108012517094375590) (lf 101164197117960) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 1080947482513244184) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131661) (lf 1116976278525444120) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 1053952271081603130) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 7010528436916257636364) (lf 811091) (lf 811091))) (node (node (lf 101715631349911) (lf 1026919680415924276) (lf 101715631349911) (lf 101715631349911)) (node (lf 16174686353) (lf 8634040082585348653084) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 1026930672914759752) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 999900283084193824) (lf 2483200005)) (node (lf 53330676293661) (lf 136347495530503) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559221) (lf 8043600170231632674868) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1117021358502264928) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 3457393) (lf 104465953570878) (lf 1302673)) (node (lf 56628540203047) (lf 7084369463003828371480) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 900819986133090358) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537312403) (lf 1026906486007955484) (lf 10537312403) (lf 10537312403)) (node (lf 130304007577741) (lf 7084360458003596869660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1026940568519524410) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 909804097522712588) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 981884783653765174) (lf 50031738740763) (lf 50031738740763)) (node (lf 169328347856932) (lf 7084360466799689891884) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672278) (lf 1080973869248675912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3260743) (lf 7010528450110397169700) (lf 1237127)) (node (lf 864779649745649816) (lf 125351037239307) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11732412989545260630046) (lf 8412580087702768582708) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3219847) (lf 12348932200) (lf 3288473613)) (node (lf 11208532105) (lf 8633941001194523066392) (lf 11208532105) (lf 11208532105)) (node (lf 7896134315035445444742) (lf 1116992771199696950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447000599) (lf 94563100622859) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 85767007715356) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 8043681241621995257920) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 828750302298767380) (lf 25233924200) (lf 25233924200))) (node (node (lf 15944730714125) (lf 5100748811) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307581975) (lf 981879282807029804) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868617) (lf 1117010363385823308) (lf 16711868617) (lf 16711868617)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 7305676349792728727578) (lf 286731)) (node (lf 6375612447) (lf 1053947875249963072) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925158) (lf 1026915279751970860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745549) (lf 1117024657037197388) (lf 745549) (lf 745549))) (node (node (lf 1400971) (lf 3342685) (lf 101166210383910) (lf 1400971)) (node (lf 8338730055520019054755) (lf 6641530511643681980440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197695665) (lf 8486466143189543338036) (lf 141300197695665) (lf 141300197695665)) (node (lf 56631493189671) (lf 720650714149552136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1543675923) (lf 83567984181255) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 8486466127796380549144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 8855491097756464660534) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792661942320) (lf 720652910756888588) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 98965106819124) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 8486403079600620503068) (lf 11879702701) (lf 11879702701)) (node (lf 131955422773392) (lf 1026926274868412480) (lf 131955422773392) (lf 131955422773392)) (node (lf 3162371) (lf 828747003898052630) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3473717) (lf 765699902146953248) (lf 1597579)) (node (lf 14966579351) (lf 117656804573260) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 1026915279752134700) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070935) (lf 9150612001129799385178) (lf 14967070935) (lf 14967070935))) (node (node (lf 385041) (lf 3359083) (lf 93465468239914) (lf 385041)) (node (lf 11611185285) (lf 8043555118842196099096) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 981884780365168694) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 999900281473581064) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 819740903148535836) (lf 1220629) (lf 1220629)) (node (lf 1351106279510458380) (lf 9150638986443679940632) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173196812426) (lf 119852807847994) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 88520954912905) (lf 1080962874132037643) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 8634058096983858167836) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1117002666804346952) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 936836688792551456) (lf 10000343173)) (node (lf 53330676293649) (lf 117656804655190) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058205) (lf 900818886352912436) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 8855491123045232099428) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3391859) (lf 12348883012) (lf 1433739)) (node (lf 10847144912193109417990) (lf 8412535036313332006936) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 8412616117599299239990) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630361895557480490) (lf 6124985642184786214924) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537345173) (lf 1053928084040663068) (lf 10537345173) (lf 10537345173)) (node (lf 8707709976289488486564) (lf 8412526031313100505116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 125351037239354) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 828744804740546580) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 100064887046198) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101716973740181) (lf 8043591158634331406380) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 8855464086054305038408) (lf 14430134423) (lf 14430134423)) (node (lf 3195157) (lf 101165136642070) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 7010555471708161441828) (lf 9739988966106397196292)) (node (lf 1335331) (lf 128649974775819) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 900818887963639860) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339076) (lf 666607518621007880) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5435957257) (lf 100064618266635) (lf 936857581124190278) (lf 5435957257)) (node (lf 12416589989) (lf 8043681219631762702360) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 8486466144289054965814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929871) (lf 6493929530858903093260) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 94564442800139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 1053928081825677340) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 963875879145537600) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105533) (lf 720657311219318804) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397525) (lf 9060483130) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437512780695877238806) (lf 1053936877918699564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2039961) (lf 1053962166686400588) (lf 2039961) (lf 2039961)) (node (lf 3490079) (lf 82470754910230) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548899) (lf 3326251) (lf 765696606430642202) (lf 548899)) (node (lf 4228112407) (lf 109960223096904) (lf 4228112407) (lf 4228112407)) (node (lf 9076653868811560468630) (lf 1116987273641558060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 1053959967663194198) (lf 630813) (lf 630813))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 29140078338053) (lf 702645109854011416) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595545776) (lf 8855419039062914973748) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214755541699262988326) (lf 7305658325498614562824) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5570224147) (lf 981868290979348504) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 981868288093667352) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829040083011) (lf 105559559241786) (lf 58829040083011) (lf 58829040083011)) (node (lf 140753663525072) (lf 720652913575460876) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 18143619751945) (lf 963869282075574283) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 85768350040092) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 1116998268757999680) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 6493974572352735019030) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 765699904562872352) (lf 7158066364012550996100)) (node (lf 18144022470681) (lf 125351037075463) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711688377) (lf 8634103141776224976940) (lf 16711688377) (lf 16711688377)) (node (lf 14967038159) (lf 1035953265466703968) (lf 14967038159) (lf 14967038159))) (node (node (lf 647179) (lf 3162479) (lf 891809487940780080) (lf 647179)) (node (lf 15369281669) (lf 9150359763266782461976) (lf 15369281669) (lf 15369281669)) (node (lf 1017928978064261315) (lf 1116992771199549494) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 62129454227529) (lf 936823494653018120) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 29139004497941) (lf 900805696441352220) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 7895981168451274506268) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 128649974612026) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 936849886958714892) (lf 1859763) (lf 1859763))) (node (node (lf 10805780617) (lf 100059450884107) (lf 10805780617) (lf 10805780617)) (node (lf 12282405043) (lf 1035913683048071196) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 981894676372734024) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 8191246169420499304480) (lf 11074183301)) (node (lf 88521357631641) (lf 119853210615819) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356244535) (lf 98962489425972) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 9150666053121420951658) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695879) (lf 3375481) (lf 108864000032838) (lf 1695879)) (node (lf 15503515811) (lf 83569326637080) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 9150485880549023481910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129758144512170) (lf 7010429357724455305228) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 10537312389) (lf 1116978478555529244) (lf 10537312389) (lf 10537312389)) (node (lf 8707709976289488437388) (lf 7379517370382741323804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 136347495694394) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 6272586620770541846548) (lf 2023607) (lf 2023607))) (node (node (lf 711654513434574986) (lf 1053942377691824182) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 103915996881045) (lf 7379517379178834346028) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 8855491107652069310536) (lf 14430036119) (lf 14430036119)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205143287027277830) (lf 3342667) (lf 891802890871013412) (lf 9740205143287027277830)) (node (lf 2886000675) (lf 131950724382816) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 9150485879449511854132) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 828744803935240200) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 9731940489) (lf 136348502523915) (lf 9731940489) (lf 9731940489)) (node (lf 828759099600830600) (lf 8633977029991542095896) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 8412697182392592056374) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 675616917301673996) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 100615582834835) (lf 1080958477897957420) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 7896071240443822080028) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418129) (lf 1035933474257207360) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577716415) (lf 6494019607249497178132) (lf 16577716415) (lf 16577716415))) (node (node (lf 103914654638229) (lf 125353654517818) (lf 103914654638229) (lf 103914654638229)) (node (lf 101717107957911) (lf 8412580083304722071596) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586587) (lf 126450683084876) (lf 6107586587) (lf 6107586587)) (node (lf 3277089) (lf 720660607338283034) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 6493992588950267789338) (lf 90117)) (node (lf 846764701413228684) (lf 900825487650652224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015642841239) (lf 900814489917128748) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1053967664244621388) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1138699) (lf 3260753) (lf 936838889426518052) (lf 1138699)) (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 1035926877187440692) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 828747002958528520) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 11879456905) (lf 810731505138958360) (lf 11879456905) (lf 11879456905)) (node (lf 101166882259080) (lf 1026904284635693080) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120437257) (lf 1026920777310273590) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 828747003226963980) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 98965106671668) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416605713) (lf 8633941003393546321948) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 963875879816708160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510599358) (lf 936849887495585812) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1335429) (lf 3178801) (lf 6494001599448057430048) (lf 1335429)) (node (lf 10805829783) (lf 109960223260744) (lf 10805829783) (lf 10805829783)) (node (lf 12953526455) (lf 8634040091381441675308) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 1026940568519573594) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95118293049477) (lf 3424613) (lf 7010555475006696325162) (lf 95118293049477)) (node (lf 11611185315) (lf 8633778871607937433624) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 1080962874132398132) (lf 1597507) (lf 1597507)) (node (lf 127008761233574) (lf 828759097586614280) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 14161191059) (lf 1026904287253135384) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981793255562) (lf 1035911484024815640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439491) (lf 109957605818426) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011597390000) (lf 828753600296828940) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 101715094462613) (lf 98962489376779) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 1116978477548535836) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794259) (lf 963880277192048712) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 720658410730946582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 891813892027105312) (lf 1409392645)) (node (lf 35736342732825) (lf 128649974611979) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371814629402) (lf 7379517383576880857140) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 1080990361923141728) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81605370723245044590002182) (lf 3342703) (lf 936845486496284720) (lf 81605370723245044590002182)) (node (lf 8412526040113556504708) (lf 810731500911099928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 864791190456238134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 936823496263729160) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190675) (lf 981870490002604060) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915728511141) (lf 9150359765465805717532) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1026938369496236090) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 7453376395475658784780) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 900819990360948790) (lf 32437673631771) (lf 32437673631771)) (node (lf 819754100241744018) (lf 8855464061865049227292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 65427317907479) (lf 1026930672914923592) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162383) (lf 828755799991205910) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3162439) (lf 828753601907441700) (lf 319495)) (node (lf 106113677861009) (lf 1117012563684425818) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638576148527) (lf 7896071253637961613364) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442819) (lf 6272523563778688778248) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 3506553) (lf 114361558171728) (lf 1187857)) (node (lf 8486322024707295297670) (lf 864774697781821464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 1035927976699068470) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726117) (lf 8191020978444014092300) (lf 15906726117) (lf 15906726117))) (node (node (lf 47830433718291) (lf 900814492802809900) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 8633895967397272535068) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 1053968763756265530) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 6051252713483388846100) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 105562176487482) (lf 18143888236565) (lf 18143888236565)) (node (lf 846777897163456660) (lf 8633895976193365557292) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761481) (lf 1026938369496236108) (lf 1761481) (lf 1761481)) (node (lf 3408153) (lf 82470351962134) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 828755800259641370) (lf 286727)) (node (lf 2214846491) (lf 105562176749632) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322647) (lf 963864884029259820) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 1117019159478976588) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 614411) (lf 3408215) (lf 828759099599880230) (lf 614411)) (node (lf 15235080355) (lf 1080992562758418538) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171377) (lf 8043744285419708792884) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616103) (lf 720650711733633032) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 864774700399067160) (lf 14027202705) (lf 14027202705)) (node (lf 58827831894059) (lf 1116976278525280280) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399367) (lf 1116992771199860790) (lf 14027399367) (lf 14027399367)) (node (lf 62129454063665) (lf 693631315408535564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 864790088797028363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11215908654132681342992) (lf 8043681221830785957916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955422773448) (lf 981890278326222912) (lf 131955422773448) (lf 131955422773448)) (node (lf 17249018097) (lf 7674755343157132083220) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7674593220167616217120) (lf 1597575)) (node (lf 12819095707) (lf 1035937874518523976) (lf 12819095707) (lf 12819095707)) (node (lf 16711622839) (lf 8634058105779951190060) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393488019486) (lf 1117012562409160794) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 774704907278172292) (lf 3457383) (lf 101166479114282) (lf 774704907278172292)) (node (lf 125905692565667) (lf 7084324427007554584600) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 9150666023434607001652) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 891813890416492552) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 1080947482781679640) (lf 12013756563) (lf 12013756563)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 1080973869248479290) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 7453250294686092181516) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1035926879402246196) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607889) (lf 981870487116922908) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1035937872303718472) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 828752501456273430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 101165808025632) (lf 4630683653)) (node (lf 35736342700049) (lf 136348502523980) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559213) (lf 819754094670823476) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1117024657037197408) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 3482023) (lf 108863999754308) (lf 1433745)) (node (lf 10846928735012479320070) (lf 7379517368183718068248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 7896107283534492270646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 5682263784414951669772) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147925139) (lf 1026906486276390940) (lf 12147925139) (lf 12147925139)) (node (lf 103915460010125) (lf 810733699934355484) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1035947767908483130) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 909804097925365772) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 100062001020935) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 169328347856916) (lf 7379508371979579588652) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 1117002666804510792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 7674638250666331865110) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3293511) (lf 7453250307880231714852) (lf 1368199)) (node (lf 864779649745649808) (lf 125353654517856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575607) (lf 900818886621462580) (lf 12953575607) (lf 12953575607)) (node (lf 57731139264549) (lf 5903624711100845686792) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5435957261) (lf 3416479) (lf 936857579513495620) (lf 5435957261)) (node (lf 12416589991) (lf 8855301930079440338968) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 8043744286519220420662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832446984211) (lf 94567328743468) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 981870486714007580) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 900825485033406528) (lf 1712209) (lf 1712209)) (node (lf 17249018041) (lf 720657308803399700) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143888187405) (lf 117653516009483) (lf 18143888187405) (lf 18143888187405)) (node (lf 11437260579116744491030) (lf 94564442914860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430052505) (lf 119853210615884) (lf 14430052505) (lf 14430052505)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 7453250302382673575962) (lf 548875)) (node (lf 2080595991) (lf 1080969473014235200) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925142) (lf 1035922479140929580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745501) (lf 981902372954128470) (lf 745501) (lf 745501))) (node (node (lf 1663115) (lf 3162463) (lf 891813892429758502) (lf 1663115)) (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 981883681256456244) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 83571944030232) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 8634040080386325397528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792520) (lf 900825483422728250) (lf 114362699792520) (lf 114362699792520)) (node (lf 1657386792259289136) (lf 7305631306099873546252) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143619768341) (lf 98961147199499) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 9150485866255372320796) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360086160) (lf 1035933474257371200) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3187075) (lf 6051252714582900473878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3506485) (lf 7305676353091263610912) (lf 1335443)) (node (lf 14966841503) (lf 119856096297036) (lf 14966841503) (lf 14966841503)) (node (lf 12416622745) (lf 1035922479141093420) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 8634112174264247173210) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647185) (lf 3391851) (lf 7674755355251759988778) (lf 647185)) (node (lf 15369347237) (lf 774702705234247704) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 100062001053750) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 101164197412872) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 15944596496403) (lf 819740903416971292) (lf 15944596496403) (lf 15944596496403)) (node (lf 1351104630041640972) (lf 6641602571436743295004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 6443073594) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 792710507210866700) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 1080962875944468532) (lf 10805780629) (lf 10805780629)) (node (lf 3959857203) (lf 8855419025868775440412) (lf 3959857203) (lf 3959857203)) (node (lf 1728661) (lf 8043744296414825070664) (lf 1728661) (lf 1728661)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 999887084515262496) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 117654187327499) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12684992669) (lf 98961147248692) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 9150639028225121796196) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695883) (lf 3424627) (lf 12348932164) (lf 1695883)) (node (lf 88859811120685952352403462) (lf 8633895965198249279512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8486403093894271664182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 6272559594774731063308) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516071190661) (lf 1080949681536499740) (lf 99516071190661) (lf 99516071190661)) (node (lf 8707655931444491223180) (lf 8486313007608072929308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 126450683084858) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 8191029990041315360788) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769747) (lf 1026920777309929483) (lf 87421711769747) (lf 87421711769747)) (node (lf 99517816152213) (lf 810742497369554988) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038151) (lf 9150611991234194735176) (lf 14967038151) (lf 14967038151)) (node (lf 3227925) (lf 891813891356016662) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 792723701350400036) (lf 79791760533807327459983364)) (node (lf 2617548835) (lf 128652189450336) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 8412616116499787612212) (lf 12819292319) (lf 12819292319)) (node (lf 1603338648727339044) (lf 5903633718300100444168) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288604689) (lf 9060171787) (lf 114356592115792) (lf 3288604689)) (node (lf 11879620745) (lf 900803494800850968) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 8634040096878999814198) (lf 1646665) (lf 1646665)) (node (lf 62129856897103) (lf 828744804203675660) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546404981246148614) (lf 94567328907308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702695) (lf 1080949679992553500) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 981890277923455040) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 6272631656766815633428) (lf 1941693) (lf 1941693))) (node (node (lf 88521223397517) (lf 6442926091) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512784544503480342) (lf 7379562415175108132908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711753881) (lf 1080983764853276748) (lf 16711753881) (lf 16711753881)) (node (lf 3178785) (lf 6051252716781923729434) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 101165405372442) (lf 77978150488493595035746308)) (node (lf 6375596055) (lf 109960491532360) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 8043744281021662281772) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567305452923486236) (lf 1080981565830070358) (lf 1567305452923486236) (lf 1567305452923486236))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 101166210678822) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 7895909108658213191704) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 9150566944242804670516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 127008828350631) (lf 747672311913824264) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570256915) (lf 83571944194072) (lf 5570256915) (lf 5570256915)) (node (lf 783720904639398026) (lf 8486484142194890063896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979623499) (lf 1026926274868150330) (lf 58829979623499) (lf 58829979623499)) (node (lf 140753663525040) (lf 6272631652368769122316) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1261025489527685140) (lf 981883683873701940) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953460909) (lf 1026906483658948636) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 8486529200181396406336) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 828750302432985110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3424567) (lf 792721499911225376) (lf 872488965)) (node (lf 35736342749209) (lf 125351037075467) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 8855464070661142249516) (lf 16711622809) (lf 16711622809)) (node (lf 14967038111) (lf 1053967664244621408) (lf 14967038111) (lf 14967038111))) (node (node (lf 385031) (lf 3244399) (lf 936845484885573680) (lf 385031)) (node (lf 99517413499013) (lf 6715425574329711493144) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715075) (lf 7379562420672666271798) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738633) (lf 74773770567688) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29138736029701) (lf 85767007469579) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915460059301) (lf 8043555121041219354652) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996997) (lf 131948912148538) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 101164465848332) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 100064886734902) (lf 12416458905) (lf 12416458905)) (node (lf 12148170915) (lf 1053928081825988636) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 8412697192288196706376) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178765) (lf 8191102048734865047574) (lf 3178765) (lf 3178765)))) (node (node (node (lf 738671712145571973) (lf 3195205) (lf 891800694129475616) (lf 738671712145571973)) (node (lf 106113677910173) (lf 119856096346202) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356244527) (lf 1035926877187293236) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433759) (lf 3408249) (lf 108864000081990) (lf 1433759)) (node (lf 12282355879) (lf 1026904284635545624) (lf 12282355879) (lf 12282355879)) (node (lf 113812943986883) (lf 963870381587398710) (lf 113812943986883) (lf 113812943986883)) (node (lf 129758144315562) (lf 666609715228344332) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 12147990677) (lf 810742494416699403) (lf 12147990677) (lf 12147990677)) (node (lf 1433647) (lf 819740899189112860) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1035953265466703930) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 6493947549655459119124) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043492070650799079562) (lf 1080963975187660854) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846777897163571364) (lf 819749695282135084) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16577650839) (lf 9150639012831959007304) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13490004101) (lf 3391821) (lf 936838887815807012) (lf 13490004101)) (node (lf 3422871587) (lf 136347495694343) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028272) (lf 963869282075770932) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497681061) (lf 7305586267904576503816) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10805715085) (lf 702645113813434392) (lf 10805715085) (lf 10805715085)) (node (lf 101166882275492) (lf 8855337958876459368472) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874311) (lf 8486484158687564480566) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143666995246) (lf 5903651734897633214476) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 1116987274648551468) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 8043645193033766928412) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1053947873035124800) (lf 62128917192777) (lf 62128917192777)) (node (lf 17181884638) (lf 828755799856988180) (lf 17181884638) (lf 17181884638))) (node (node (lf 103914654638221) (lf 128649974464523) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015777091751) (lf 8633941012189639344172) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 128649974775884) (lf 6107521051) (lf 6107521051)) (node (lf 3178789) (lf 7305631313796454940698) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 6272640667264605274138) (lf 155653)) (node (lf 846763051944411276) (lf 105562176585792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100617327796375) (lf 8412616112101741101100) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 1080989262411497548) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 106507) (lf 3342673) (lf 6494019617145101828134) (lf 106507)) (node (lf 15235063971) (lf 1080989263955099748) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 1053941275965358132) (lf 106115691389089) (lf 106115691389089)) (node (lf 15839568036) (lf 6125039683181291503624) (lf 15839568036) (lf 15839568036))) (node (node (lf 14026940553) (lf 819738704125280280) (lf 14026940553) (lf 14026940553)) (node (lf 1400875) (lf 1035911484024651800) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1035927976699232310) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 693631312992616460) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 98959939239947) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 8855301932278463594524) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 8412679173491640680512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105593) (lf 101165002719252) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597573) (lf 3211569) (lf 828753601639006240) (lf 1597573)) (node (lf 12819112095) (lf 109957605818379) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 981879283209945132) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909938767) (lf 1035947767908532314) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 7453277332776530870314) (lf 6346382602072256233604)) (node (lf 12148056227) (lf 8855139800492854706200) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 1116991671688233012) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 792708308187611144) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 1035911486239457304) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 1053925882802733080) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 1026930672914726970) (lf 129206509461699) (lf 129206509461699)) (node (lf 974947) (lf 6494019602851450667020) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 98965375418420) (lf 10268893333) (lf 10268893333)) (node (lf 12953460881) (lf 963856088607408156) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 981894675969966152) (lf 1728707) (lf 1728707)) (node (lf 3449251) (lf 720658411133599766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 909828290536620064) (lf 2483134469)) (node (lf 53328528777241) (lf 131948912148487) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814563866) (lf 819754093328646196) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 1117019159478976608) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187979) (lf 3408241) (lf 891817192172601406) (lf 1187979)) (node (lf 1368103) (lf 810731502253277208) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 8412580088802280210486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 999873891047030792) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10268876947) (lf 85770967449628) (lf 10268876947) (lf 10268876947)) (node (lf 97318390243469) (lf 6715425576528734748700) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 1053959967663112250) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 7674737324360576057356) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437539397651) (lf 100064618446902) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 8855473069064303984668) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1035937872303882312) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3211591) (lf 6494019616045590200356) (lf 581639)) (node (lf 7084274890716363292816) (lf 125351037239303) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576148511) (lf 8043645206227906461748) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772442787) (lf 6493884492663606050824) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 3539321) (lf 114361558220880) (lf 1140957193)) (node (lf 11879637157) (lf 8412580072309605793816) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044291) (lf 1053942375476985910) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 666609717644263436) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 94563100622855) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 8855256896282189807644) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 900825483691229248) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 6125039689778361270292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236557) (lf 105557411708939) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499191) (lf 900814488306401324) (lf 1499191) (lf 1499191)) (node (lf 2040023) (lf 1035945568885194828) (lf 2040023) (lf 2040023)) (node (lf 3424537) (lf 7453376400973216923670) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 7010528444612839030810) (lf 548871)) (node (lf 2214846487) (lf 1035933474257108999) (lf 2214846487) (lf 2214846487)) (node (lf 135801968320663) (lf 981879282807177260) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 1080992560946430028) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155211) (lf 3424599) (lf 7305703377987562766374) (lf 1155211)) (node (lf 12013887651) (lf 1117024658043895920) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 963869282746941492) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273252903) (lf 7305631303900850290696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7674638256168252833928) (lf 900803497418096664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58827831861283) (lf 963853889584152600) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614601) (lf 8486529194683838267446) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657386792662138960) (lf 6125039685380314759180) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551489900678) (lf 900818890580885556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11216124826914795126800) (lf 900805693824106524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912791167120) (lf 8412697187890150195264) (lf 114912791167120) (lf 114912791167120)) (node (lf 17249018049) (lf 6051225692985136201750) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3391797) (lf 8191102054232423186464) (lf 1204363)) (node (lf 14966579355) (lf 1080973870792310856) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 8855419034664868462636) (lf 12953526453) (lf 12953526453)) (node (lf 12913148743045081579550) (lf 8486529214475047567450) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 139275) (lf 3309929) (lf 7453340383171314171946) (lf 139275)) (node (lf 125906229436579) (lf 7379472332187444281368) (lf 125906229436579) (lf 125906229436579)) (node (lf 6644359235) (lf 900819985864540214) (lf 6644359235) (lf 6644359235)) (node (lf 66527500755045) (lf 909828288926007304) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 1116976279532273688) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 8634103130781108699160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 1117002666804314170) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 679987) (lf 765688909446594572) (lf 679987) (lf 679987))) (node (node (lf 10268893321) (lf 1053941278180196404) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320592) (lf 8412697168098940895260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 1053952271081635912) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 7674584207470803320854) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 101165808074784) (lf 4630814725)) (node (lf 53328528744465) (lf 136347495530507) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953559197) (lf 8412535051706494795828) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 8855473108646722584676) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695889) (lf 3539313) (lf 111063023042628) (lf 1695889)) (node (lf 10847144907794593103878) (lf 819738700165857304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8043681236124437119030) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 5903624713299868942348) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321931657349) (lf 1035913685262712860) (lf 86321931657349) (lf 86321931657349)) (node (lf 130303739076749) (lf 8043591149838238384156) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1080983764853276730) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 936825695286984716) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 100064618610742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387137825643986964) (lf 810742496027377708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248573974) (lf 8486529204579442917448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 792716004769005590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3342663) (lf 765702103586127908) (lf 1630343)) (node (lf 864779649745617040) (lf 126452897726560) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575599) (lf 7896107282434980642868) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 828743704423596040) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731785) (lf 3383707) (lf 108858631045188) (lf 2214731785)) (node (lf 11879637129) (lf 9150449835259330035736) (lf 11879637129) (lf 11879637129)) (node (lf 8486466154191170060422) (lf 963870382258569270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994218402152620) (lf 6051207673089068548108) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832447049751) (lf 981879286095626284) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 85768349892636) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 8412616123096857378880) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200477880) (lf 7305631310497920057364) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214830101) (lf 119856096297018) (lf 2214830101) (lf 2214830101)) (node (lf 11437512784544503578662) (lf 1026915279751823404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040009) (lf 1026940568519524428) (lf 2040009) (lf 2040009)) (node (lf 3244315) (lf 891795196973989910) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 7674611231267590848538) (lf 286739)) (node (lf 4228112411) (lf 1116998268757737479) (lf 4228112411) (lf 4228112411)) (node (lf 9076626847213796245654) (lf 1053936877918847020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 1026938369496318038) (lf 794701) (lf 794701))) (node (node (lf 1155085) (lf 3277151) (lf 909828290939273254) (lf 1155085)) (node (lf 29140078338083) (lf 7084252369413516525592) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197630113) (lf 8412697181293080428596) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 6493992579054663139336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 963853892201398296) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 8855401009271242670104) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 105558217064506) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 7674566187574735667212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13745439023113) (lf 98965375254580) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460911) (lf 963856087936237596) (lf 12953460911) (lf 12953460911)) (node (lf 131955422724240) (lf 1053947873035288640) (lf 131955422724240) (lf 131955422724240)) (node (lf 3195139) (lf 6125039690877872898070) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3522869) (lf 7453250305681208459296) (lf 1597587)) (node (lf 8191210140627843104918) (lf 6443073547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 1080958476085887020) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 9150639022727563657306) (lf 14967070927) (lf 14967070927))) (node (node (lf 253963) (lf 3441003) (lf 909820590197129258) (lf 253963)) (node (lf 12148056197) (lf 8412490000317058220056) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 101164197462024) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29138736029715) (lf 85770967138332) (lf 29138736029715) (lf 29138736029715)) (node (lf 1351106279510409228) (lf 7084324429206577840156) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 125351037075514) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 101164465553420) (lf 2023603) (lf 2023603))) (node (node (lf 10268876937) (lf 1116991672695062580) (lf 10268876937) (lf 10268876937)) (node (lf 3557187603) (lf 9150566931048665137180) (lf 3557187603) (lf 3557187603)) (node (lf 1720468) (lf 963880277863219272) (lf 1720468) (lf 1720468)) (node (lf 3260681) (lf 7010510428015306260502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 87967910101024) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 1035945571099918422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864795044384964764) (lf 963869282075623476) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504023779) (lf 9150666049822886068324) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302663) (lf 3539315) (lf 936857586492899398) (lf 1302663)) (node (lf 11745419427) (lf 900803493190123544) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 8633977046484216512566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10268876933) (lf 1080949681804935196) (lf 10268876933) (lf 10268876933)) (node (lf 8707709976289488486540) (lf 9150395794262824747036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 128649974775866) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 675621314945531924) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 1026920779927552054) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 9150395803058917769260) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038103) (lf 8855473093253559795784) (lf 14967038103) (lf 14967038103)) (node (lf 3277077) (lf 909828289865531414) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 936849888569327652) (lf 9740205138888510980100)) (node (lf 2885984291) (lf 131950455947360) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 8486403092794760036404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134550210374361710628) (lf 6124994647185017716744) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5436088337) (lf 109960223064075) (lf 5436088337) (lf 5436088337)) (node (lf 12416491657) (lf 8412616101106624823320) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897071) (lf 7305586270103599759372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546408279848181766) (lf 1053936877918584843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819243183) (lf 1116978477548388380) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 105559559340096) (lf 62127843418185) (lf 62127843418185)) (node (lf 17181802684) (lf 6493992585651732906004) (lf 17181802684) (lf 17181802684))) (node (node (lf 86322065875085) (lf 9328918586) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015777091763) (lf 864785691555921964) (lf 105015777091763) (lf 105015777091763)) (node (lf 136353804779672) (lf 1117012562409111628) (lf 136353804779672) (lf 136353804779672)) (node (lf 3211553) (lf 6272613645666841002010) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 738678304382681120) (lf 1106053)) (node (lf 6375858207) (lf 963880277192015879) (lf 6375858207) (lf 6375858207)) (node (lf 12416639157) (lf 963864884700430380) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1117010363385905238) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 101166210727974) (lf 81000834017446539126980612)) (node (lf 55528894275589) (lf 702645111196188696) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933595480224) (lf 1026919677798645812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10134659219) (lf 83569326358539) (lf 10134659219) (lf 10134659219)) (node (lf 8633859947400709554314) (lf 8855419023669752184856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 109956263641146) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506990543024) (lf 7010501415318493364236) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1261021641035644936) (lf 981883684142137396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11879686289) (lf 1035913683047907356) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 8634103152771341254720) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 7305631311597431685142) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 7674638256163890004000) (lf 1409359877)) (node (lf 53328528793625) (lf 125353654517836) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433594008) (lf 9150611975841031946284) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1004422578034032798) (lf 1080989262411497568) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 385055) (lf 3260783) (lf 96764003123248) (lf 385055)) (node (lf 125906229502117) (lf 810731499703140376) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 864791189114060854) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642313) (lf 7674737322161552801800) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004465157) (lf 85771235721244) (lf 29139004465157) (lf 29139004465157)) (node (lf 95119232770189) (lf 774704904257503260) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 136347495530554) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255098540210) (lf 891789696731480076) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12416393353) (lf 864791193073483830) (lf 12416393353) (lf 12416393353)) (node (lf 12148170899) (lf 1080949679992864796) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 8486484168583169130568) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 747680008495218710) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3227973) (lf 909815093041643552) (lf 1105927)) (node (lf 88521223381137) (lf 1026940571136852058) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356244511) (lf 1116991671687921716) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695903) (lf 3424633) (lf 936859785516154954) (lf 1695903)) (node (lf 15503581351) (lf 1080947480969297944) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 981884780365316150) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062978719843958954) (lf 7305577262904345001996) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12147925125) (lf 94561892663307) (lf 12147925125) (lf 12147925125)) (node (lf 3288719403) (lf 8043600157037493141532) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1053967664244621370) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 693635711039127572) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590655615114) (lf 1080963973643681803) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 846777897163571348) (lf 7896026213243641315372) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122609976631495) (lf 9150666034429723279432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 101165136986134) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13490069641) (lf 3178833) (lf 90166933356580) (lf 13490069641)) (node (lf 6644097059) (lf 136348502524000) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028256) (lf 981883680853688372) (lf 175926223028256) (lf 175926223028256)) (node (lf 15839568098) (lf 8191029983444245594120) (lf 15839568098) (lf 15839568098))) (node (node (lf 11879456909) (lf 702645114081869848) (lf 11879456909) (lf 11879456909)) (node (lf 96768164659336) (lf 963853888912982040) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453641) (lf 8634058111277509328950) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 6051225687487578062860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118208171548823) (lf 819754097288069172) (lf 118208171548823) (lf 118208171548823)) (node (lf 855780697969082534) (lf 864776896805077020) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 62127843385361) (lf 1080969471202000960) (lf 62127843385361) (lf 62127843385361)) (node (lf 17181884606) (lf 828759098391920660) (lf 17181884606) (lf 17181884606))) (node (node (lf 103914386137229) (lf 131948912001035) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015777091735) (lf 900814488574951468) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 131948912312396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7674566195271317061658) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 828753601236353050) (lf 286725)) (node (lf 846764701413179532) (lf 963875882433953856) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015642742935) (lf 8486403088396713525292) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 1117018059967332428) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 221195) (lf 3342675) (lf 828755801064947750) (lf 221195)) (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1080962874132234292) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 6272613635771236352008) (lf 1892455) (lf 1892455))) (node (node (lf 11879587985) (lf 83571943882776) (lf 11879587985) (lf 11879587985)) (node (lf 58827831877675) (lf 1053925882802569240) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874249) (lf 1053942375477149750) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913457) (lf 7305604284502109274124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 98965375107124) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672337) (lf 9150449837458353291292) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 8486466149786613104704) (lf 132505178595529) (lf 132505178595529)) (node (lf 2105585) (lf 101165002768404) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204359) (lf 3244337) (lf 747685503637438496) (lf 1204359)) (node (lf 14966595743) (lf 1026930675263766600) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 8412697176895033917484) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 1053962166686449754) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 702640716170477700) (lf 3539301) (lf 792726999885283370) (lf 702640716170477700)) (node (lf 15369281699) (lf 9150287705672744402968) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 8486529193584326639668) (lf 5033730115) (lf 5033730115)) (node (lf 135255433986214) (lf 855785093397463048) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 12013723795) (lf 1053925885017407512) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131685) (lf 1080947480969609240) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 1035937872303685690) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 1026919677798285323) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174817457) (lf 8486466129995403804700) (lf 16174817457) (lf 16174817457)) (node (lf 1728659) (lf 109957605851208) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3211583) (lf 936849888300892192) (lf 4630618117)) (node (lf 53328528777233) (lf 131950724382796) (lf 53328528777233) (lf 53328528777233)) (node (lf 1414162721943142426) (lf 7896026217641687826484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 1080992560946430048) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187975) (lf 3441009) (lf 104465953521726) (lf 1187975)) (node (lf 56628540137507) (lf 8412526029114077249560) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953940561512800755716) (lf 8633941017687197483062) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925227) (lf 74774173515784) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 85768349646859) (lf 99516339626131) (lf 99516339626131)) (node (lf 130304007577765) (lf 810733698726395932) (lf 130304007577765) (lf 130304007577765)) (node (lf 12248998395249496195084) (lf 119853210615866) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798679) (lf 891789699013197836) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 963870384875814966) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 8855491083462813499420) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 1053952271081799752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 8191120063133374562326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3227975) (lf 828755800930730020) (lf 1122439)) (node (lf 725166411895472272) (lf 125353386082400) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11732417495893935505438) (lf 864790090944610356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8634112179769926238370) (lf 630578721601978376) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731789) (lf 3187075) (lf 122058139566174) (lf 2214731789)) (node (lf 12416508069) (lf 8486367048604578218008) (lf 12416508069) (lf 12416508069)) (node (lf 127008023109831) (lf 1080963973643862070) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 666609718046916620) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836387863) (lf 94567060308012) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 9150404801462079504412) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7896107289032050409536) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 6272613642368306118676) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214830107) (lf 9060319290) (lf 2214830107) (lf 2214830107)) (node (lf 30239992635415) (lf 94563100737580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761433) (lf 1080981565829988428) (lf 1761433) (lf 1761433)) (node (lf 3490073) (lf 7674737329858134196246) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 765696603612069914) (lf 155659)) (node (lf 4228128799) (lf 1035933476472012864) (lf 4228128799) (lf 4228128799)) (node (lf 7010591510958326464662) (lf 94564443062316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794715) (lf 1117021358502264908) (lf 794715) (lf 794715))) (node (node (lf 1269899) (lf 3178845) (lf 855785095410728998) (lf 1269899)) (node (lf 15235113123) (lf 6346382606463792283672) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 8412679166894570913844) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365607) (lf 8191075019440519381000) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1204243) (lf 900803497686532120) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 8412679151501408124952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 8855464076158700388406) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662138928) (lf 6272613637970259607564) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7896026205551422750854) (lf 98961147199495) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11216124835161333678096) (lf 8412616103305648078876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360086160) (lf 9150566950839874437184) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248952513) (lf 6272586621870053474326) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3424565) (lf 747685506053357600) (lf 1335435)) (node (lf 12819095703) (lf 1117002667811340360) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 9150566939844758159404) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245099727) (lf 8855464095949909688410) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 253969) (lf 3342697) (lf 936842186350690346) (lf 253969)) (node (lf 12148121765) (lf 774702703892070424) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 100060658876470) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 936849886690279432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7748434236364146507923) (lf 810733704162213916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351106279510458404) (lf 8634112137980363456536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173398212746) (lf 117653516156986) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1666396739890462770) (lf 765688909849247756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393367) (lf 1080962875676033076) (lf 12416393367) (lf 12416393367)) (node (lf 1466419) (lf 8486484144393913319452) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1080973869248512072) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 738672809240461334) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 891800691847757856) (lf 9463472261)) (node (lf 53330676293657) (lf 136348770959436) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685058221) (lf 864790088797077556) (lf 12685058221) (lf 12685058221)) (node (lf 6778806339) (lf 9150621013826612281444) (lf 6778806339) (lf 6778806339))) (node (node (lf 1302667) (lf 3359091) (lf 114361557975108) (lf 1302667)) (node (lf 10847144912192639614982) (lf 819738701508034584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 900819987475267638) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545428901930) (lf 6051198665889813790732) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339658901) (lf 1035913685531148316) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936768500368374268044) (lf 810733701276532764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 1117012562409111610) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 6124994653782087483412) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897477251082) (lf 100062001020939) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 169328347742228) (lf 7896017206044386557996) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134471) (lf 8634103157169387765832) (lf 14430134471) (lf 14430134471)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3490121) (lf 765702103988781092) (lf 1122313)) (node (lf 864779649611399312) (lf 126450683084811) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12953575583) (lf 8043681235024925491252) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 8191020976244990836744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473609) (lf 98965106622475) (lf 114356189265988) (lf 3288473609)) (node (lf 12416508041) (lf 900803493458673688) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489772093574) (lf 8412679167994082541622) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84022336846697872777953286) (lf 94567060471852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 1026906483658801180) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 8486403099391829803072) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105581) (lf 8191075026037589147668) (lf 2105581) (lf 2105581))) (node (node (lf 1946329101) (lf 6442926087) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544503578646) (lf 1035922479140782124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1646745) (lf 1035947767908483148) (lf 1646745) (lf 1646745)) (node (lf 3277083) (lf 936831192845123606) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 765696606027989018) (lf 548883)) (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651826838) (lf 1080958476085723180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 1035945568885276758) (lf 794653) (lf 794653))) (node (node (lf 42334217805837) (lf 3318163) (lf 936849888703545382) (lf 42334217805837)) (node (lf 55528894275619) (lf 7379400274593406222360) (lf 55528894275619) (lf 55528894275619)) (node (lf 7121298999747529801888) (lf 8486484157588052852788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798886) (lf 828753600028393480) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 981868290710913048) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 9150548914451132366872) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829174317131) (lf 981890277923356730) (lf 58829174317131) (lf 58829174317131)) (node (lf 141303419117745) (lf 720652913172807692) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768329) (lf 963869285364187188) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686383) (lf 981870486714155036) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1080969471202164800) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 6272613643467817746454) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3359031) (lf 7674611234566125731872) (lf 1597603)) (node (lf 1318945) (lf 9328918604) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 1116987273641721900) (lf 12953526425) (lf 12953526425)) (node (lf 14967070879) (lf 9150666044325327929434) (lf 14967070879) (lf 14967070879))) (node (node (lf 385035) (lf 3457387) (lf 101166881767472) (lf 385035)) (node (lf 15369412773) (lf 8633850929201975492632) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 1053942375476838454) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 891787497708224520) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 85771235573788) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 774704902915325980) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 126450682921018) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 909828289194442764) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 100064618299446) (lf 12416393365) (lf 12416393365)) (node (lf 3959873587) (lf 1026906483659112476) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8412679177889687191624) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 747680006079299606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7674737335355692335136) (lf 11074117765)) (node (lf 87046201075363972919787536) (lf 1117010364392734806) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1564735) (lf 981883680853540916) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 9150666050922397696102) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433735) (lf 3252619) (lf 999907981276201030) (lf 1433735)) (node (lf 12282290339) (lf 83567984459800) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 8855337975369133785142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129758144512202) (lf 828743704692031500) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 12147957909) (lf 1116978477548142599) (lf 12147957909) (lf 12147957909)) (node (lf 8707709974640019669132) (lf 7084369465202851627036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 131948912312378) (lf 7449731147) (lf 7449731147)) (node (lf 2023639) (lf 6051225691885624573972) (lf 2023639) (lf 2023639))) (node (node (lf 120407060603027) (lf 1035927978913873974) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 819749694074175532) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 9150620998433449492552) (lf 16577650887) (lf 16577650887)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205143286557491204) (lf 3260747) (lf 101166076461092) (lf 9740205143286557491204)) (node (lf 3422855203) (lf 131948912312331) (lf 3422855203) (lf 3422855203)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 6272568599774962565128) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436219409) (lf 9060483083) (lf 5436219409) (lf 5436219409)) (node (lf 12416589961) (lf 8486403077401597247512) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 981884780768084022) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833871) (lf 675616916899020812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 84023517546408279781031942) (lf 1080958476085461003) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 864776895462899740) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 1026926274868248640) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248805055) (lf 828753600833699860) (lf 17248805055) (lf 17248805055))) (node (node (lf 88521223348365) (lf 125351036928011) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107957927) (lf 864785692898099244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 125351037239372) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 6493974574551758274586) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 7674584212968361459744) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 963880280480464968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974297) (lf 8412679162496524402732) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 8486529212276024311894) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 86321394720901) (lf 3375461) (lf 936839988938145830) (lf 86321394720901)) (node (lf 10773132750418740527108) (lf 8412417942723020161048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602264933327044768) (lf 1035926877187604532) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135255434215622) (lf 828755799051681800) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 10403094675) (lf 83572212629528) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438154) (lf 9150566928849641881624) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99740291179273090748661770) (lf 963880277192015930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153054011597390000) (lf 738667311682322444) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1261025489527685128) (lf 98962489376775) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16174686381) (lf 1053928081825824796) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 8855464081656258527296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 792721502327144480) (lf 2483101701)) (node (lf 53330676293663) (lf 126452897726540) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576050203) (lf 8634112148975479734316) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 1117018059967332448) (lf 6510338129) (lf 6510338129))) (node (node (lf 647199) (lf 3285391) (lf 7674737344151785357360) (lf 647199)) (node (lf 125905692565637) (lf 7084360455804573614104) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 7896071254737473241142) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044900) (lf 891787499989942280) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10182728842672787832836) (lf 963856091224653852) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130303739125925) (lf 8412490002516081475612) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996941) (lf 981902372551442490) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 936825693676273676) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 864791188308672523) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388643) (lf 1116978477548699676) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 8634058121173113978952) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244301) (lf 747680008897871894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3293509) (lf 936836690403262496) (lf 73735)) (node (lf 106113677893785) (lf 1035947770391609434) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356211759) (lf 7379562419573154644020) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 5903588682303826657288) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3449251) (lf 111063023288394) (lf 1695919)) (node (lf 15503646887) (lf 864774696439644184) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 100062001201206) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207784521898) (lf 7453151215494289850380) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6641530511650192507012) (lf 94567328596012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 819740900531290140) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1080989262411497530) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 7305604288900155785236) (lf 16577650871) (lf 16577650871))) (node (node (lf 981871590588432522) (lf 1080963975456096310) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 828761849185206420) (lf 8043600165833586163756) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 981902372551442508) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 936831191234412566) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490135177) (lf 3211601) (lf 7674737337554715590692) (lf 13490135177)) (node (lf 11208532131) (lf 136347495694347) (lf 11208532131) (lf 11208532131)) (node (lf 175926222913568) (lf 98962489573428) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741858980) (lf 675614717875765256) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 14026940557) (lf 774702708119928856) (lf 14026940557) (lf 14026940557)) (node (lf 101166211170440) (lf 981868287690899480) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 8855419040162426601526) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143398363182) (lf 6272586616372495335436) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118209782161559) (lf 819754091852234763) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 8412580074508629049372) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1116998268757835840) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753998954686) (lf 855785094202769428) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 720662262378037388) (lf 131950724382778) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 101717107859607) (lf 7896107278036934131756) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 136347495694412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260709) (lf 720660609754202138) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49be02780f9237149b6085926b8ac20382934c10b24cf158c0705265872a0382931c39701c11f5645f87d4a4c31c242c1525f90c61eba466c8cd10ae215423f52478956491a8dfd1bf018549761b2919090e723a443951c181220dc407047c380be030c3e188e70f5e01d4003919490cf030c8e081708f8f030c3e187c711ce235c3d7886700e600242694533812614ca92dc06b06e6038292cc5030b01495610a808724a914be04985670a5d495e1f491a4a4ab045c1f491f6a4a703bc2a99240a4a3017c27e84d4a49f03bc2ac868d2481493643e85828f9b1f34061524b81861f0c47387af00e9492602f819702e1491e3648520a48b190c88d52438f662202920c4ff0f33017c3cc521b832e486a91fc7c3018546568ca82cc9097212c061523d82b616d2468c8eb11a21cba91ac05f246948ee3d98826a47303b403cc05f00f148de0db8200a46b00fc0385233832e03b41af91a4a463017c8da522f88f20e3a8e6c6430b09469602f91cd112e202c1658015000e46928e6c05f0f6e1f7c8e651bfa37e0b42425c7c9117e212a916d1c30fd946a600d80c323521e5240bc897102d48ae03482310baa062242ec8d710b948a61408354a44f0474901486d909a21b28edd1db018548963e280c2a35710fc06191ab0395446e061858522361f0a911d21508fd48868fd8252a43f1ecc3df521d822e05ba187c089061d21064758840a437017c076820d04a605bc8e187f6a43322fc40a5217910a21343e0521591ba214a8b5c8970f3920fe8b5883e91bb237c46e47cb8f96030a899c3b30795203e4079133071545be23d916f107d484e1728410a42322241e4520f87660f22906c83510ae482e4729102a4130f2441a885711ca1d9a903c6ad2211462607d9188a40b0ecc221883f11da23643b2480381f2200a901c069045e0ff40c351f3876647ca900c311018646a440851ff84f21a4c16951fd91ae201a8fdc7f70f67235c3d951f9832e094a8fbc061018647040bb51f590460e3a8f9c3c922c2110a8f8c8ed107d47be1e491ed91121d928f5c81123960e320d8c051036147a61d9917ba2f61d923dec8e90f7946368c6838c81530234054519b8e5e466c44f51d38112018c13c91d30622479e40291e591d220428dfd1bf100d478e0468057015303fc05451e180c6474a8efc0930a5d4776061809b23b71f0c47387baa37703a4196838c9007023402780a48f47024c2af852e8f3f21b406187a30f991e4e401880b0f261e7c3d7886b237547663e380c28f33030c3e187c70f261e643d78867237746ec03a51d791ae219a8eac80b112e21aa8e9c2790599474625585c109b1473e084826ca39b01c4002816ea39723a441251c98126471e2af80e0a38b470406151bda37a030a8e1c8d70fb547063ed91bf91ae1f1a8dec7c9225605ba414c79f105146ee00484d4a37302340545189811a07dc8c447d791ce1f5a8dbc061007e03b40cb91b580e2462e061918b0f5d46ce45f87eea363023405351a1a342200a8d7c21302dd46b647388028fd723a43f5486391ce218a8d5c7eb235323a43e251a78fe609520eec08f03b91f763ee88bf101146960b7807123471f5c8d0c8e70f5d1fd63fa919f91d21f428cec04f2245466e47688cea32702448c951998f3e202a459c8eb1165465e07a8252a32b202c061879f0f95464e1bc831e83bf023c0ef519184f20b2a0efc12503bd463e1c5918d8186208c8c5c8e70f85462602a80a4919310ac3b647a78f4e23228c3c2b72279461604781de907b1e1c3be47ab8f5620f28b0d161107d0a26144828b0e79460e03e851282ff05fc20a51818e821ad43b15155a2aa20fa8bfc3b322fb1d9c8bdc3cb1113236c416c8eb10591e9646e87a510a611ea3d6c8890f5a23643b3517986fe11ea8bbc3b907b945d609883caa2e71e2c3b65171a24e00e28b7c7ad109d45b6127847ca2d71eb4427847ca2d311f48b3c3ef22cb213c41bc8ed106d458e12e8151040120be417847d0f4a214a8b0c8ed1055457e1d883caa2bb05a41f7515b9862185460851598c2e2cfa469c8d30e5d455e3a6877c8fcf042425047a98f521f9a8aac8ed11b1454e4768888a2a3237c417514f87560e64070514d806600d4333514b8e9605a42e4514986f20c6a8a3c389049611fa44cc37706392166260801b10b2239c3c8459591ba237c44c458b8b1603342ca51458f0a1db219dc28106760c6a8a0c5692281450e2ef85dd025d44662579118a283174c449513f812615942578532a27b10b489dc44907b544e689c913b0d561adc705513b9c221ab470451399c0e38143588e00a26f001c000835f059a44d61c688032267239c41151318f12112c3ba512f819a037413341b180ce04040d88080a25b21a4895c8bf0fb944a606980d90071449e14182850e794496036856509d1448e03381090372144404051218ac6224e113863c84df239c449426984de0324134511f8ac6164a88ec58110c6446e473887ca233024c2b2852aa22f0adc342511580ce158428684eaa227158428684e8a2230b041568038a21f114c3ba510d889a1dd2885c287063544263b28673220f236c450c8eb114144163a18766a2071d143b351018b4a169c01c50ff8ece1c9c1e450fd870a1c4a87dc3b708b2110287cc28706ee0b8a87bc385065d43d62ba857b1bfd) (ReplayFast.packedGroup 6 0x111a996c28106394cae04580892649290630a8a40a653237445a532787361262992c64d0da14c8e3ab8782a643018c43591d72332476400882cca63f022c2ab889ca63b023407d80e088d310fc234531b8f7a219298cc4ab09fe4c5e26a9315a4be01d2989c56904421774300863ca623089c0849266a61f01842e088cb225a05da986c04101de141403a530b8cba1b5a984c04109f21354983d25f00e518be31793058b521812981c229024a0762980c7050d121bf297fc12b03b14bf62e88604a5f711e41079220a5f308641f4816ea5ef17540c752f5823e08840f881d8a5e703ac023854301394a8637192a0a3d70c9c13a91eaa5e31ebc03a52ef844a09b293cc66524f14bb62d1860aa5d7199c39e52e989e2144a973c7590ef54b9625984b10e794b8e43684d2a35702241b391aaa5c311441ed51a1a3420b323edc3e90fb61f7416552df837609b296ec113027d123624a848d0ee94b6e2b084eaa5b31e1c3ba52d78c3e095296ac5d903154b4e398876ca3ab475416752d187720f6a967c50f01014b362b484f0a597153c44e52c980aa46e2245c48b0ee9487e01d85030a8601cc90f809aa58f06a413252c5890611d2961c7fb053d4b0632b867ca57f1b8436d52738736200a38bc06924e51c5638b87150ee94af61b491d8a577037c2c652b98f121df295bc23308e94ad607e8057068a46e2959c4530dd20d5a958c375046649a236ec65d0db94abe25284d2a55b04740c752ab831200d427452a9894a1e52953c2cd00321352205c40b08061cf2952c35f0d161c1c37e52a38ad2177c27752a18cae1b728ead1d509ad4a7e3ee82d0a3f747ec12a529d8766110294dc54301354a662b084e8a52f0f24416885108f51e6e0b8912b0f354a562b0858c86970d341a58774a527174c274513586be1a2c383913505994a462e08176a34f22748d3524d913a49320a3c147054a00e2947c7770ee948b60b8922d03994a362ea818ca5170f9423a52898c1e0732943c5b70d0e13c2942d12705854a0e3d98074a5031fc4415527f895219c293bc68d24db129426a525981be11d292ac7570ef5494e372835086a704740c3434f86a61dcc1a751eb86ba47ac188525181f646e2927c033024e0f74161524988ee11d2923c6e506a948fe10b889ca46701c48d191aea45f0fb441b882aa40b04242c651ff832e46ba053c055014d105e3af8410881f103c39a8416a3a70b448e8d1d509a9030e10d80c2901f0d74407519580c646528dfc063237d47363a29204a36f022c92948ed86be493a3c9c0650f2523ae10691b6893f018c24f48e981e24962473c54f2399237e1b0922e91af022c92348d58aba18b2469c36b24a9233e03291fe919715548e848c3841a49da460c06d24d922fe10692489173083491948b78a9a4942458c36523a501d602f807480e3017c038407780be01da039c05f00e50b2e03182ca813b021404e431181120c420e6c0870399074604381d089ab019426a4099810a026228fc08b0a3d134e03284d289b3019426c44d780ca135a0e7c087039d0b3e03182ce85a7018c16942d180c60b420bbc06102ed05c6030817082e701840b9417580c205d20b7c06102dd1476045851c8137021404d431381120c4a290c08b0a4122be46f88d2911b237c446483b91be20ea3f2c8df0fc9228e46f88a290f723ac43d481b91d6206a3cbc8d70f2d1f4e46b87d2913b239c91f479191ce1e42438c8e71171215e473887090ab215c42a483590ae20d2410c8571041087e44e821e9137227444d486f913a21ba456c8cb116d22ae46588aa914b232c45247f191da1fc2454c8ed1161213647688a88f4321343d0459f909a167a44bc84d1185225642688ae910b21344424861909a2182448c8971181223e44b88ac910f22fc44a47f9917e1fe23cac8e90f29216e474885a8ffb23a43fe472f91aa1cba3f8c8cf0e5d186e447861a8f43224430d459f910e167a10fc7f1043d006e3d0801a8f3b1e7400d479b8f36006a3cbc79700351e563ca801a8f231e4400d522181da017c910525d80c649728d7c11700c246ba0e5c20b039522660488898a29302448a4433b81220cea889c06d222549f6084911e8a57024c29540ab811a02aa296c0930a5914c6049853085c701ac171432381220c8a18dc09106350c76048831c863f024418f510b8122442a190c091064113ae03684ea830f01a40c3418d80d206320c7c069031d02060338080814b0234052418b80d2062a0c4c0690311076e04781da83b3023c0ec44ed80da13b2277c06d09dd13a603684e8a44f068c9135125895e449287cc06b21f1029e0fb80a6901f203c18847d18f6223a43e8813ea4f701a411181a9030d488691080708397021c08981e3039549e63318038a43b0ccc418881f9196207a8e5c0552361212e1b080f308f20e2a408d1cb10211f6e10a806307d248723e2c04f01f246c2053c08d01f6029a061c8131022235c47487db0f8a030c0b846258c4a212c2345219844e099a278c06d09e1464628585928187189406148078f0e1e023f7d2190fdd127e1b58215087e4644234880711ae212224bc49f0ee2125a43cc84d10f11fa647387e8a2d70214074832d008a0262405c01b22d6202a93bc111032605ba93ac08f045a49a2939c22301c10b3603182cc8f931f240615271864a)) (q (ReplayFast.packedGroup 6 0x56c307892713392506046808f27cd242646d882d226523f621c940911fa24244a090ad12da183c4b94941873625024c0c6190c2628ca4a0c987089602340488355069e1b9437582931302277c216894113652606149842d13021d9c46d88a1105a483c4d693f71351260639287451302275490786b7126f19cc491c8a51061242647e84392812023404889bb12be1d144c389ff1212236c3b286b7073627e4159834e921323f44af8439281226ec4918937105a24224c3c44b011a02441d19400921310dc2168909130e24be1d881390795248ea038293124604c41eb8987076248341e649238896240e046808f040923f621c940911fa26ec21b842d1212261c1d88903126e04e490683ca9207261c1d8808d011e113488188db105a50341e548fd887250249f9808d0122023c21688fd089a4f8c2478485120639dc49789229cef27444e4d0ad0c1e2722497c42d089a4f8c247848512060344049808d01060244017892f1d0e39dc774832d1dde0fa47904ee99f820fa48424e7785c60bbc73b4e87811a0244851832d1e5139de343821508c639dc7958eef1e4a3cb4731806101de3cbc3838a609cef1a1c19680451f823a7485390a500c20394854931f14c21ebc35e807494c3155c37f88910f9524be216844d27c6123c242890308ee024c0468091125e41a47d38f1b20d6419410a846300c203a4836906f0e0e254698f91f4925f24bc9058835241e18544ca492f81260244192801f005e0b0c95082e7089a4f8c2428a37215a4222481c3250126023400f8091005e0c1c497843f1e62240c78e492f860e0c94049801f012200bc780900312070b0c95089d9128226b247ec437120623f2491ceff1f1e402480683e9065a40141739000923345449074903819e031413348fd805a10dc00f842d02be10e4a0493f3012602444818933125e23f448c8923060e2544950894b05362506906920e924724bc4918927a41a44ca491c8fd01a6033c0628093003e0244856894312463e5c0b4819512823a1c2f180809247064c0cc8fc51cee17f40408fc70bc618f248cc0930122023c48c92a112a20c1c7c78f5903263fd248cc92f064a007c017808f0586252c14d8f571fe6064c7c64903805a10dc00f842d02be0c949f98093011a0244017808f1ece0c1c48c8f5b1fee3ba477d8193124e240c95082c312460a6c77e4919886e10b40e390ad133a071c016801f02be3d9c183832501260234048802f14c2246495081390586297414d8f6303ca3b3a7fbc329065607ac7fb82f11fe53d6e046808f1d960ca41958f5b05e23d5a798c32b064e3cc2838c8db105a483a780c08d011e0cac1938f009e3b3c741949070a7f719343394f6781224feca0781e503d23d9aa07d3fb011a024476981e31e1d29865308950a113024c04889d114b64224539540d826208128aec74b22b942b6049808f25d94226183851b215a3f141f49088a813024c0478a810c1e5022a05c64d060e146c3685003811a02440478efd20020ca48015409a5da298aa03c44d011a0244047834f091e080aa02c7890efd4fd622793f4a8071b9489854018dd20d529ffc307088e1b349fec8ad10894fee0468091011e3bfc7fa81eb1eb14c662a993188f570fbc3d5876494c3071c53053f98126024436d53f78c9a1adc33953f5855e0d5a9f9c0cf005a063c2f38186a7df1d149f753f1908220e29f7c3ef27db1d9c3d5c7ab11c94fae049808f27d316a430553e7889a097c10153e58e8a0edc22c9168a7c702340478202a7c31e7c26953dfa34605ba394c7250e52171a9eec28d051e1cf2054c0a908a646c29edc10b0b214f6603182730f214f5e08b8866a7ab01549e9c0fd067246e29e8c22b03b14f3e083822501c14f3608393cb844e03829e4c371066e4f1e140831aa78b11f487fc85110a620b446e90fea787014c04053c18d761adc6ea53bf8d621ad43568dd0a77b193488453bb8d6e19e49dcd1070ec94ede3268676a76b43e417e53b38e8a1d8a9d8c5390a6a3b6a9d7c70f275b1e9c47053aba672440a983d30709a54ea629586dea74f042407d8ee087e73fac7f6868b1f710fae1f5872707e54e962e9877aa3d71b248f553a380764e8629c809aa73f17f428e539d86ea11d29cdd2430b054e66048837901c14e5e08881171d954e568dc86e90b214e4e0959184a72313cc2c6538f8f2a1ec2433c06110cd4e3632f938b8eba1cf2408c35d0716204418753898ab61a2426a5387845204940c753858ad213ba9b6c56526d9471610691c502e94e0e1dc845107b94e06115837908e94dfe1a480fd23714df68a88852a6f7192c3395379855e0f6a217c157085e0f729bbc78d0ee94dd62d48606a6e7047c0ec53718dc21dd29b7c0ff0b214db625784eaa6d719c445188b4a6d31e2c3ba5367906a0f229b2c5a30b694d8e21783e2a6c31d7c2f0535f8ebe104a9aec78f074e1c6a9adc2a700714d662248774a6af0ee41ef535588920f729a9c84322a244ca9a8c6570dad16562ca8766a69f0ebc1e5534d8f1e0e9c250534b91b61d9a9a4c78f0ee94d0e9a183caa68f05642da53458cb6196401c53438e4e1d9a9a0c5a30c094cfe3998604a67b022c04486cea6771d9c99cd21508f94cde18a8474a66b056c1f04a6f870a0cc2520ca4114dd4cce15b83daa663195c33f532f8766) (q (ReplayFast.packedGroup 6 0x14142818e6f289d51f6196809ca89739bc036944b28bf517c875547b8dce3ca2a3cc8e10ed151de1f291be9cdf13fc27e84f909e639ba248c2b70879122e248848aa8eb09cc165547383e646c2437c30721f514264378508a8e303bc1af889d10ce1ebc0028070a8df009c00e844f08a6057aa36c279232951ae14d83cf28d3248c33c51e186ca4782a33c7fd10495196374877483fb031c00e81fca8c71d14a30d1ed22bd1ca63948694a8bf141c876545da26627c213ec8db105a457a13dc27d04f61fc2a2dc69128b31d8c3f888d8a8af13dc75c54558caa19fa437c86f11c5514e4398804a4af0dac92b54518c2e2562a27c4f301b2031c036858d21e139be73790ee8d4f20b41e746a38d4e1cc435152df81aa031c96f544d89f2433aa25c4f31cdd512600984d883fb07f4052542d8e2a0c02a14d3650c793c1e7838ffb03d23c4a783c1eb03c63c1aa12c1951ed9507632690010ed147161f4836b23894f5e139940c9d0313ec27e84f51d7539ae3aa942480570364015941c9cd312ac28e4e5f84264f5a484c9090ed1397672e8e6b1cb607947344e5d9cba397c0f48e809cbb07ac0f18e5ca84f0354063819104da3da2a0ec6e10a5945168658eaa8f2717943c94fa589f63aca3c9d41d284e45143c949d78856507a3c9d42d284e0354a1d80c7283a064413689d7285203c4036806b00d23e8c7ce8f950a9a1a343c993171f4a0b3298bc019000e4c5a7d2c36d1f4950b6a1380d52876031ca0e819104da01a4033942d285239caa16d427283a45168a281690bda287a8a2d4270e9a4514a15c42b0bda2702a14c5ed2851509e06a943b018e50740c8826d13ae1d348a294492856509ca258169085650b2a25c06d00d2019c73f84fb1cf5512603680690a0e13f47f5819720b550ae03680671d2213ec746541da83e10ec4eb94490e9a13cca1d80d5018e246c13694250bca507403686452856141c82d5449a83e10ec2f6890ca88f1b9c33e5445808201cc261944390b61ec27b4c06900ce3da2865c4fd0a06432aa20c7af10c6134aa1fd31b01351e363759130884f1d4c213878ca87b1bac3ba543b8e9a3d5aa1cc91b0af624a2a1bd2350f5e0b2444e529787624a5a984c4a5261150d673b937aa86748ec1c6543190b613027b4cf511ed239b40348067285f064c73c4f6980d23d440338e889ea33da40cb81991ea13da67b481951f35508e16987dd02ed50860cb90489cdf0364063858c941f01a40338e7d1d1e064c7374a0780da435a48bc60f122d275e2f889d71227246c30a891293af275ca11941f08561d347ab942d140e093c3a6806d00d2019c2f285ed14a2288c0b48e7b099a50945364a078e9a507c7ab842b13ae50b4a11942f141e01b403480670bca17b45038a0302d25082a17c74d284950b64e6824f1379275ea1180d50be2031c3a6941f1eae09b4215806d00d6019c7428e911d1a1a34a16942513ad50b63a685f101aa031c7ab826d2846019ca15806d1d1a3a440358e850d1a01a473981690d4e179452a542b80ce01b47468e9100d63a1434686a71249505e9ec9417113950a6511890d049e280aa11c5f1018e1d34a0f8f57085603642f285ed0b1a508aa13ca51049e281aa12c06d00d61a9aa11c0d5018e09b403494252846288c4868a031382287c12781691f3d5096036806b00d243c47f7905f032e1a9ca0e542380da13fc28290eaa843133473d541f8e9a4512821c06d00d2019c7e98eab032e410aa0ec925121a133448a541b80d601a41dc8414a83301a40338fd71d5e065c823541788be0fb2a0ac06d00d6504e32a86a4a82301ac034846b081d503e3da886909fa134c0048072a81b0d7c8ca54098f260b328b4c213042a45a28b2d16508f9501e39b873b0521501611493f98bb206b40c453f784e64fce1b682cca7cf16049b5d28311014d9e02780f901014b262a58535245b1474260885d10e9483632e86dea4171e1c3bd51f58eb21df28d0c601230942a6109811702ed429625b873ca147180c88c472186ca0b4a38ec71d0ede1c82844c1f526e5421610c8176a0df084c08b81e3032648b2835c0590d0541a61279065a6721da2806c203040e047c8c248a9915220aa804c1c10885400e0348189005a0382800c8db114219c27fbc7550ef53fd63a087629fe716847e3c75f0e793f1632686709f2f107c9c14f8f8eb211aca024f8d8b5218149b685e09ec712fc35d86709eb71adc7ad88a50ce61c94395876511120f327adc83111c20f3439387649eb308949cc4f5788721e32798c77304063cbe96482009e53195433e4f278c9a4dac3654f25877a052c1f04f218dde194436546dd8126024436e4f1d9d2e3c6e84884f921253c0684390950d92427277ec8a3118d3ba63a7878d8f1a1db2743c64d0ce639de9b388a693f3023404886eb057a0d5a4efc2af069d24f649e89df13e927b68d0807493bf183c85689ec92db42ac79d8329216d24f649e896d2811275622b89c98eaa20f24d6c4570ef926061968f268c13024c047860892db23f43c6874d0ed9250e3a7876c927b25b44d6893d215a260249ed0ad1286184449e49bb8dc24fe24d6c9ad13a126ce3738774935b1d14226808d011e0814098815b22fe26924b6c61712da27224d4c29b241d25b6856896d0c1e250a4b6d0ad011a023c22682050262) (ReplayFast.packedGroup 6 0x572e15c8680ab9312e401c55c78ede1df2ae2c0df0c791fd609f87f504a9570e37392d8ab8318547084e0f8c2a383aadfc2e70ed956f630a8df2ab771d7416f86550d4156e62cb872d22e956de3739368ab6b04c48be5175a2ea16d2ad9cc250c22303aad8ccf70c22337aab2c6bd297d222e416888a9bb31e14ab24dcf9bb21adc35e8dce9bb3394435d8dd8911322241e755adab5a56be30a860f1be156b671386111bf52ec6ad68617176156b6713861317752e7e5cf8bbaab4f56a4ad355ab8c2a36b2ad4c617173f18545cf55a79bf618645dd55a5872e0be2ad1c29b185138ae30a860f1bd937d66fa86110c1e37fa6face2b0c2a37d2ad0c2ed0d45567e0a885f4ab3b1d74acdc6610e792ed65da8e2b0c262efa5dac60f0c2e2ed2acccc7f0c22324aacbcc950c1e32725a6cb4d169e184c6494b4d8c1e185c5a65595876245f26bacd731aea18446c54d738c1e18546b955939bee1844711559196f6183c5be558fa2a256241e6558d8cb60a9c33f550d8ece0a4ca86558b8eb61cf2ac4c1310b69561e49b83ce96932d2430b8c66ab0b56145d18615177d561630c86171bfd560eac186150c2e2e6a5bbcb771aea18645be4b778c2a185c5bb55839bee18645db5581ab0231fc30c8b4eab03185430b8b4aaaff168cabec0590b69547e373951eaaf74544aaf47a58f4a1d929dcd3b91f892ec63078bb0aaf30ec4468934aaaef223c43552078c961d04903557587621d243f8517988ae45e2ab9c3a7093155c63ae8414a6b70ae49ad556f81b60992ab6c29b24234844881520987624822ab5c78b2acd529e1d394a6a4c70ea493155698492090c56255678ea62322ab2c74d0ef5558e02b80aaaac30a6caafc3b10791429625a90a4aabb1514199555b8e66181aaa7c3b12a9d55661cf8350aaaf0dfc1a855558d5a3fd2aa9c0ff2361554625b8666aa9f0a4c1e4554d86061f141ac554b8abe14b2aa4c39f0e45551e25785650a5955161598350a4230ec490855438eae1cf2aa0d13307960ec465a553f8492090c59054fd889653f2a9ed50d0ecd54ee39586d0911322243b455398d6e1aec63b54efa9de2dfa551c249154554de35b86b91bb54dde2259376aa6b22d44518fc4aa6711649d554e98f0a53a2517ce6f145d280e7378a02aa630cf419c82f8aa5f0704101552d87620f32a95d2230ecd54a61cf8358aa4f0964070552585be1a8aa91c7890ef55166328874128b154868b0929c8d531d54354551f896e19f2a63c741298e3c82a8ec6b11fe9546e0848592aa3348443b455178d6e1c3aa8ac8dd0ed1544e180833705fd54463a7869eaa1f485423f550d8d4e236aa85c5ad0e7954263a6920aaa0f16b40c19360aa0b4df423f524d81ee4932a81c0db04d954069979161241d53fe2668694915f22bc45a86d0a9fb0e6c1ac427d84fa440aa7dc2bf0d0553e611080e0a9ef1ad471c54f59cde2632a79c2b30d0953c6159867ea9df091457249399cde24e2548c24f152153b61438377064553ae28586a2a9d31d343bf54e7844209aaa1ac6ab28694f9e07893e6a74b175c9d252f784624bda0a3c2b5028d46ae10a91aaa49f0474927480f8112203a800c6ad2001503e078940ea593129c964530f84364c3a234c36708d14c062ad93008fb70dac3ed54b78ad652daa3ec04528f9520e0319482a89f13fca27539581fe4e529e0c6ad27814a6e075929aa79f0dd49e7521f81d6487a473c0f511cd237e07988de91af154c46b48d5843a2352467c369119d232e03288ca8a3b152c28e548180865202a02c125280910be224842ea9cb1aac9bd40a981fe02a2998c6e72661230e03088c2a9971e24a6553518dc64d428d0c22d23410cee1bc833a93f3113c4fc4f97829e3e5aa71c7871fed455e3c29156a2170ddc88554e1928e537e30c8a34a9bb4d948ef54dba9aa27daa6cc1ab225d535e3499408a9ab021c044932ea9a715a407054d185360ccaa67c76d0d420b9c34054cd8e861d8a4c9c9930c2a268aa65c46b23e91f1e3e3800300264c1aa64c7572571531e9948766a98b1ce435254c38cae1b8c33f54c1832e495aa5fc713275a1da2a5ec0ef281152ee8d18072a5df1214977484b864e212aa04d31728111c8613c8720a97318c49ba4e4f8d721acc35e8e4ea96f13f4a2f54b58ebe177c20a53bf8d561ae435b8dd69b9b374c9df8dcca34304b48d054b3835a52c62889366a95f09cc1b582caa95b168c30354ab845a4dcaa54c6610071529e3c7871e8a3b129c29a851c91330a1c44c52e7809a140433784c2a4074b9c23a440d824a480a202c09300d2103420282890e7a12dc01c54a584fe0b8aa51c25f089a1e2424d511b86c203dc385911aa0031d0432590010ec9528632586ad28b14fce34993f2a93f04c4a2b549d8c0e14caa4dc8050595526640282cca92f07b412a54958bee18f2a49c3e5270152464cb84cd1355523e10d948d8b8205c290ad2150ed1522e2428474a9130e1423f545fa8be140c28290f0a90f01b40348fea8f5b1d0c3d685c6a90b1ef404c548183d65202a41c08904f21e52a40c0e701351fb63e987eca8ff1cdc2da4e6f89e60364063858d1cdd51be2fa94578b4216d2737ce6f00da019ca3794571d6d51bea278ebb09ea3b0aa2bcebd0a023afa0fed46f03f9513e27d9456a8971ebc0384e6fa896)))) (q (q (ReplayFast.packedGroup 6 0x25169bd91071fe909de03580691f6609dcb8b8a7d0e8610a421989cd27da268213bc06900d65c5c53e87430b6e036406a85f509e63ecc13b8945026250a47dd494580d201b40358fb90ab216dcb8b8a7d123617d427980671cea1d0c47b805d04ee00f40cc8f9525be12142478fb51f6208740778361249509de0358069123601b47dc80671cea03540638f4f1f6e12940208277134210b40ad8a0b04da25141218f9484ef246c034806700d639d4b8b8a7d11ee0354063805d27da27342118a0b04da3e54a9e917d049609dc1da938fa71e01d29f6c3b127da0fc2b8bce6f0bda288ab8ac78723e95c4e1db845907d95c46374878f07461c6a341d47f0d055c3e9ee832288d30854234570b83265c2ab86c6e10db1053e228814ead0b1124b4254f38dd653caa3ec0e928f950de0319436a38b018c8e24a61811629828dec061237945a610591688187018406154cf8e9e533a8e8c69323a24fcab85c20d2d715c26281804100e5503e40487b500e2001c1665307832e503c27e912b117e005c00293069cbf021c72f5505aa0a44cab83c3a107260382b82c65f09d15c0e0288080ae031f3444b8700a6f3113c9bc56ff8dce5bf6b2989c8a6734ce43b256fb827245f2ae5c46f08da0382a0ac75d282a1954b2f95cb2d495be604780930c155bde3b88722adeb104c1738418ade737043078dca82f305e420a56f18e661cd409756ef872e1c72b76c75d05be1a82b75c6590cf95ba63739600adcf0bac20c56e58e721cc420956e385ae0a42b70c7eb0f6118be302860b0c5e08b407056dfa9ea28bc737921113815b760828300adb7168c2d39184adb3240c0a895daaa07032ca8156d7844246129f5d3eb2d6200e2a17d3c90646032c06f858d0e3916ae2d584b89ea30ee49c6432f860e0cba736cf511d1250bc73648a991521b32b6ac32708f55b4e2d285b4ada35b446a386111a655b4630786151a615b3e5f3861517d5428690783272539419e3b88206930342844c09066ad9b1dc438d569383ae5a4ab65c371063d5b261b8831aad8f0c1c22056c5819258a2b61c22903114a6e023929aad830a0419056bf845204940c356bd84564612b5dc5310cb21a0ab5cc11102e15ade1bc8322ad6b12d42955627882a1044a85c22f03113f1e7e3950b2c4d20be41783c883a7074c1008223025d3f1e1dc8fc6ad6316c40eb96b12d67584430556b18c0a181c29681d722515abe0ea8606ad5b1d74b52873cad571054b54c1290e79542e3af950aad4f0eec1de8038ad4b0efc1e08038a11b158c2c64fb1a11a17047d8547180c651c2b4cd6992ba15a8e0ad83e2ad431d7c2d683c10e790966103820504b246120bfc75f02fd053e0a783e2ad3f0f0c39e47c780ca1f1ab4ec18526c1048609081230e795a6e06680dd04d9549e1e0841084bb0974a935699844e0802b4bc3b3076232cab4ac0a104055a4e2d88606ad23321c2b98c76ab0f0a6cac3568f8d761adc66b5469a8d20f226c4ccc715d205a46c4568d97fa18446004c6f98de1844635568b8c9a3d8ab44d387040132ae65586b918f15a1e32686ca9caf1abc72b5685885a4d32b41c29b2d035464395966aacff59841ed54ff8dde53fab3ec439094159ee439887eacf30a6c73b56778c2a3202b3ac60f2c8559ce2f18db8ace31d6c39e94a98cbe52a2b06c6612c1959be28d8c7eacdb567401c566ba8f219caab9c78f2ae539de73b93b6acd30e1487e864508fd599e8a89589079d4a0614d83b12501599612781691f35598e3ab85f4acc30a9415a8038acbf1d7416f865f09ba1a92b2ec4372699596e2d5938cacb318447035657a42e1602b2ac6b72bfd594e3c394e30e364ac438c47bb90ae1eeaa3cc8a528f14b0e9ec8273258554d6a9a963eac9f593c3b455798e8a55e2b28c3a90b121c72b27d10727f5591e210964691170f2c44585c88c4f1f244438626ac9b17b463852818e964a04aaf564b8b2e563aabdc29b2af559260e082009dd310e4774564782b60f72b22c1310335590e30a8c0cac830e14b01521d85364872b1fc64d0d99248eaaf892327f53a1e14d8e86919b2334389563d9dfa1c4a9bed16d26fa0f2ab1dc82d0fc558e62b3863cac6f18547014da98c2a36a2b1ac43b283d58ce1278ab4ac6310d4a0f562fa5ca13c2b16c6ed0ee958ae2bd94beac5303742c654cf8caa533ab13c5ab2221589606f96238f12532431e8780ac4304a40c5561f8eaa1df2b0ec7550d3d586e2d59542a66710d49995619856e1a02b0bc5990c3e452ab0ac43b0ed9584e1c2870ea46f06ec91b56118ace14b2b07c6bd21f9583616c86a4ac1709d43cb8813061d573614095ccac13195434056078dce5152b02c6e70d09580e127847ea4a308049288204a71719549c5560185721a12affc3850f49487690e83c8abfb0ec43a283ecabf71a4ca0655f99cde57de50c8615144557d62bb857b18d557ce0a485b4abe3477caf7c5671bb157b632886ef0d9957aeacf85b4990b185464255e98c2a321aaf2c06700da031c06c95e4abcf126c178849cabcb16442895599abba5662af1c2250401578635e8c74abbf31c435e8ca2abbb18543078c7cabb70314067826d27c55766066863cabaf1d9c65fc7450e8632faaeac6150c1e2bfaae9c61515f95746100820501f609b2ae7c6150c1e3372ae6c3710639) (ReplayFast.packedGroup 6 0x20ac13d938e91e7226c13b91050e8626bc46d882d04ee39bc06a80c700da01ac0338f8f04da2634098917f13c623cc127823f07960f3c747902d20b2414c1da89c5894a3ed244dc2770f260354063806d00d601a4033805d136a23bc4be91050e863e3c46c88e311ca2624136898311362154127952b08fa3e843238e8f205a41641b080ef08ba16f40b1854d20a6489413d80412551266e22689da932f1bac794468f8d1e09da4c6c069141e26347b781971ea526360ca81991f4123d60c8827701aa031c034826d142e283c1278f6f032a3e8210fc61704ed00ae10f802b0e9a295c2f18a2e805700ac10f88f504ee035406380690e9a1d644f0898d125a09b421e9664931b1d3410f85ef145d23d63a68a16843f00ac10f88f5121626243b0873f0eb226f421e83b12b6a509a47ac02b143e087e13b8615043e1d644e2421f843e1cfc39983b12b1245f22e3c29305f9087e10f861d04ee1ccc3ac897d2206236c4208757132e187c4cd85c708b2260a2e3c9830c0e0edc804421f8eb2087a2ddc6151409087e3aa82770e7e1d9c4718a310c2e263446c9153106e236c4168e6f0b76064451f94f5138228ac47a83b12abe45f4533821f0b8e08fe472885511c6226c128864701ee11fa10fc23f02da11848b4821e94cf04442ce85c88b8f0124737806d00d6019c02e813f0f9e1f543da807314ce171c74c859b27b1299e26884cf282d0b261648696947f17bc2dd4a318b7600ac50fc5ef140526362dd8757131926de7ec94211d6116ee3b0802b0b761d6421e89b7284e1d5c48a49b78b761d6439f81310eae265caca89c68b771d6439f82770ec200ac3b388d9106e10f406380d504da01b43aa89b71202242c49289050b761de448384592e26432434990c4936f1cfc3b0876711b2454c41b88db105a39bc21e806920863da409889e7226626dc1d8816922960f347ee83f10b36281e2ad827323a1279e03489892cca25f22ddc06d00d601a40338fd921ae426475890490b7a065c49285bb1209276e3c79370939b210448d49ab84be05440df402b84ee299c4d5802a935f18544e249ab8e7e1d9c46d89ab0c2a279a4d5c82d226604c44c8c7330b69263673785ef143d24c61d896fa92370ecc221468f8c2a28c22ddc6912af10fce4ed857713890fae30b8930805709dc4e6873301b2031c0368069132e1e241f9861d0c3e266c1f585bb0b7218143038a3f005626bc4c885910aee3f9a1f5c9cd132e0fcc533861d0f121cfc3b388d9106e1a3c48d875912fa0fac22b87809237454c39f85cb0eaa29f44d5468f8e7e1d544d5875912fa1d9c46c861d00da17040b4890112360f9c21b87f10d1e436a48dc169120210dc48d43f38eb225f453389cd132e01b4035806907e626347dc8169120217bca7a498d939a299c1f9875912fa265c39f876711b220dc4c6872d0b7a0fc24c6c9cd0eaa52444c689cd132e1cfc533875912fa1d9c46c9153229617bc48043f38eb225f43aa89ab132e1cfc03483f30d261a44346876311b23fc42de83e70fe10fce3ac897d0eaa26ac036806b00d2281c3bc83f300da05a41f48901086e4312503c06d00d23fa45038169086e240253aca7515193d3e27c90ee94cf1d345334e7580ce0e9c03582fd003a00a49ae97110dce0b0a533c9cd14ae299c21189e1086e24b40b4806b00d21d545448e751e9e29f47df4f4f80d601a434486931f7939d6036806b00d20fca53ec0690d261a347f84a758aee292a533ca670eaa2a24546827701b2031c036806b149616442bb90d5212e1a4c8724a6780d6019c1d3830094a30e6c17c4a3f81aa009c3ba844d03b1288e30a8a4a9417185451f49cd9cde178cafb49a18c2a264213bce6f144609dc2f18a5084ef01b403582771e9d25be9d68764923701b403582c7a126170484c427784ee246c16389cc923709dcb8b8a7d0e8601ac03480671cea10a4211841d1236282c4d0910511ca215453a896f0d5a299ca2387390e62106422b847b08fa0dfc0c9950d05f925be53a8e752e2e29f4214891b220a239442a88db105a108c505841d1342031c06a826d04ee1d0c035806900ce3edc7dd845711120f2c14983af05fa10641cf873112de511c14d8a6694eb39d4b8b8a7d0852246c88288db105a108c20e89a1018e0354136827700ce29d4358945d1f7706540c98e909f6f01ac03387a508fa0dfc0c982fd1f630a4c4444e75ae2e29f43a1806b00d2019c180840f06fe115ca088a0b1cea29d435887a49ceb39d4035806705fe0a4cb8b8a7d288e481c5334e7580d601a439c8731082929b61d987f093e301ac034841d07721d6420a4675905a0eccadc87f0858f05a433a891a84ef09dc7358a6c84ef0b1c13b806d00d21a2c3468fec8ceb39bc2f78a22858f39bc51185ef1cea0b1c1db89f0858f39ac5369487099e09dc3488e75058e5c5c48d8a7d0e861d8c47187a911b620b445088d10b2e16747d8867501da23deac4819a8ceb39bc47b806900ba3ed49c7803d00820f3433a89a114ce0adc7d74fb5807e4f649784fb180d2019c73f4e7580da01ac73a8f4f8d4629b273ac9cd2e2e29f43a1876311b6236413b8e75290e1a447a78fb1083a268446883b313e13ec60358069082a0ebc3f84f4f84ee521c34980691fba5c5c53e87430ec6236c416841d2b72268273ac7591399)) (q (ReplayFast.packedGroup 6 0x1954340829312c905ae1288c1912ce302c3a1816b179a19ac5fe86bb0d6a304460986552c0e0a4c90496ed17b519ae60785ef0cd625941288c1912ce302c5578bf5220a239442a88e30f5213cc381824f22da11fc1b089a10b6a04c40d0803f01de50cc03a49a18b4626824b2c2511832259c605816b12ca2f324d0c60f181919ae0b58bcd04a230644b38c0b0cd6304437386850526259688288db105a2592335c3a702d62f341288c190bde2abc4b38c0b0d5a304c88288db105a19ac5ed842305be0bec1498965a41e2f9a335c25118321ab40b58bcd13420a7414b866b12ce302c0b4816b179a0ec41288c190e8625a44b2910527de236441b83f106d60b3440295790b3616743ca49a182d62f341289211183125ae12f844d2cb9259e2f1825118322ff435e8c170d7630444b589670d6a5bfc609480b85264842210c54b0b0509461288c0f283e10842158bda884317c4557941f02d62f343a5816908722fd4210845917cd10861d8916722d909462f28c0a82d705ac60c82511822202c3c58c170d721082405c16b1832094460884350eda1d3c60986af084317b45fe4251886a0adc12883db0ee61dc4969867e84a31cd439c876d0ede19fa0b5c9a108422f6c4b3896b0d0e26ac60886b70d76305c5fe89af052626f45fa965129c62724b29845704661b844e68c0b181e304460a864d0e8a25a44b2910311b6236447288a1108220dc42a93b717ce0edcb8990fb275611ec9f788d104f24784128913702d612a440549cd89c218e435182dd01c12716b53803902860f724dec96712d611241d39685085a55cc11296510e3a161c070850d86f61a8c2868300935f259c4b589af17ea112489e83a72d0a10b4ab987350e720bec181822505ba01f407084df0d3d26be5ed85ef155e303c12785e3181605a49f28be693570adcb0444219356306421087530eda1dc4968917700b226f460b83b912ce25ac9998c110d721aac5fe8c132cbe0b7cb30924f082926ae4d589a19342304a4d5c41d0772259c4b5875d05be104420a89c518221adc35d8c1717fa597c4d782b52cc226ac92749c5856e19541ed87730cfd26f62109172936b197c27286a4935f0f6c4d5c7732ca5268635686b11822305c4c4c2b72c09260e0ad938292fb1cdc303860b096e584248bc7570ef618c4489c5670a55242e2ba84bf0e1a3bf433848f98772591a47bc5350e19142628487629093112442448f18aea2e62476c5290c09230e1d983071cee151490e44279dd210e421390f905f5213e20d91769093106c968481981ee153c8c747e58c624c12347c29306b1188e1af94bc8b8f08840478109238d170e07b9260801703dc36483690a96021c00588790a6e147a005c8190f9a002c18845bf80be492a2decccd0c1e333a2dcc03d0226078c07681cd2dc201ca267c10500ce08cc93344ad8aa612ac26944818226082c0e6428f863e0c6c14786d688cf12242408774859f086c948427b8dca195ca78423f8cae1b6206bc425282102b64e68850805701a403389aa80531a3c3c9802b125a00a43a580ad122e09da056c9011186241a02ec0ef00e900ae014802b0bea39d4af2402b82d20f94737827701aa031c035806900ce09b421e8f6913ce3e6c73c8fb302620ec4127823d049a3f4450b804127de23cc1b5846725062122014ce6f04ee0354063806b00d2019c014861d0f2601741368913005625f4478843d137a27847b49043049e44143a181311f363a24812823f2a7a41040b189c48057244c3c9827700ba00ac2dd89a100d601a40338a23049e44143a188db11ca54ac416885506fe45b422b8419075e171c1e4405d80ba108ca08405d935e09da014c02b2a4616f413b864104ee00ac2de8913018e035413688ed0052280c4f185ed04ee187c5048a170e86230a014c5bd018e035413688f904ee00ac48988ed0c3e188c737806d00ce009c00e805d0b8617040b18e8d208606547b6815f209e0104a15802901de54aca828a008053078403680671d1a035c01480750f5e1ec43f491ad0f7a073492e8ffb206607d418d8f13064a026202ec5bd018e0354136806d00d23e742dc85bf00ce39cc7cd82770056244c47688f90c4239bc02e88f722da214c42787e504f6066c09d8135015a01d43d791ad05960b3c05b84cf271d02b6034827b00ce39cc0368f9d00ba02c405680ef05963e6440282f10f2a3e4c25683c70fe123de0338069018e03541368e7300da3e74737802b01b2115c1b5877f0f0e23d4a0480f10b223e7a47ac68d1f4523be3d488f691db18843118e6f00da01ac034806711de25f44c4824f130623e44858f9d1ce623d42df85b908fa11fc22b845b11da03bca748419281226d41d7945a9217093c47786210c4639bc036806700ba170474688f508fa11fc22d80ef209e4764020928291f301b403580691f2a170481448f5a9ea214c46e91050bda26d2479c74322fd230e8bf889b82624d922dece6f04ee0354063806900ce1e4c2de892d120224143a191051f1e236c46c826d1216241c4169153047e45fc907861714ce012409f87cf0faa1f5c3da80731d1e230c73e45c588b611ea2dec7931cde09dc06a80c700da01ac034806700ba226c47989e111f23e3c50b826d11ea280412781312a0a3e84747902d20b2414c89980ef0b7a058c2e28041094a) (q (ReplayFast.packedGroup 6 0x3d7a730ce631d2a39841938e649d2b0ca41958e94aa1b0344067893d08e9531639a94c4a9ff3b3c3378edaa64f112c99349ff884623f24bcc97915160c1c4ff4e9d87f611d2731ce631d260cb474e54fb8eaa197434f54f1806e00d41e1414f855e053a9b4c6e926d1535e22695c2a9a71d54acd4c0b8c16302c3024b6ba9a6351c30b8b6aa9a7184c3078b6ca99f564430b86131b1552f66298d3d242232baa4cc6150c322db2950c09101264a82a48c6eb29f5521e1ab80fd2361242e35c890aa90718c492a545d82024f0aa2dc46b127950ce35b86b1165550ae088821b02e150a631c877aa84f180c4494173822205caa10c74523da557aa0ec72b0791505e0e38b22a82b01dc9ecd25f0959167e2cf801aa337466c33853b786be0b329d9d25f00ed4eb6504860aa6bb0864b5c535b81e25c229a5c74526714cce31c920aa5e3162439152df8eba1062969c3b325a30c1c22352a98dc21e1438c90170e354a4684d8fdb07d2431a941c42d2ae523de37788f71e41499e32e86d8a4c3116487d847b060a555a927c64d249726a43b2521d8a1e13a2904c5d32249459e25a85ff0a65435e0908038a0830b7c570c65d208126a646d867511b1259e2088415045e5aac7f98188924f1e24225846b264d247e08d89668923182ca558604875326b423d41c79602435c0e3849116421d542da81310752198439e83bb077e2b145678ad9124e26a459443a98b6a2c040e38491164226a448f8149075126a65808b270bda2bcc2c584bf0d722b8248fc5b51602247c13b89a9007205641d449a989222c840e38b2716521adc58089a915e6162c25f8ae18aea43ba4d4c65f0eaa137434f43a98c322a720e3c4911642247c13b89c908ae459c39b865d0cbe19845708b2907522b3cb7e86e9156616d40e3803902ba55b456241c79566047c0a4814b12fa2a745628ad916320a6c0e391f28753272423883a929c608cc2488b21123e09dc58084bf15e60b7cb2894d30d450ea65708b2922ce197459286610cbe2724a71823309222c8448f82772dfa1ba45809611156626a416f84710d460c7456c8569060e0384b2883a915e61c7435d80ff1e5a14fc85a49a984ee247cb7e86e915662b8459491670cba2c944e494e3046612445908acf0e8a26a49dc86bb15e6474623a96ef238f0deca7549a988ae247c13b846d074e2b6438e8307076e4c44220968510862b148a889a895c3459c32e8b2509222c8448f8277283e5bf43748b010bda2bcc25f8ab32ad610d45678ae11589459e4e494e304661d548b38b29283e1a841fd837b1dd211d28b3c4911642471c3708b01164a474457986bb22cd47464e494e304661d5448f82770d3e1a8426f837b2ca203828e3c277123e5bf28b3caf3097e507289bc2932211435e30885a31631124632a84912c322b12248c4910caa435c5948acf10161a02248c65504ee247c24894152cbe4e2c2d3935b0d01435e2f6849184ee247cb7f8b2715e6124435e90c5165112465808277123e5bfc5938af30aea162c24890c321ae2ca4a0f910785e2582286bc491160209dc48f96ff164e2bcc2ba86550e26231c46e87630e8a5bb45674491892209dc48f96ff164e195486b8ae30eaa3d5c59486bd15e6586489b8ac5159e1d141d891672695124632a8277123e5bfc59390d715c61d542488af31eae2ca4b0c8ac5226e2b3c88383b111b6459e41683c922970a4cb0451378eaa108c23582df282a1042883d3b3159d435e1c28a671565173e375867e892309dc48f96ff09e6162c5808b270aea19543aa869f218a173c248873ca19304041334491875e431459487550caa1a8416290e307ee2b3c3a2876511b220dc1f684570efa1dbc3c4849128a943163c294ce8b9f13cc2e785f4a0b358f433c50538eae18ec3bf504985f60bf403f843ca0831d5435050338d6653fa73dc05f00c2019473d502d8ee6080a758ceb12469405e6ec92b122ad1fd6088820d0fe9402632e970c9fff1864a3e4123823e048c3034ffb883a4b427fcc68d14053fb60448087202d3fa63ad960d136a00e27f3c55b29ad3f6607280749fa315842774fbfa1f611648b74fb988460b7c17d4f6d897e19c2446c83b111a0fbc7b5c72d0b953c1678281e903c63c42782cf0503d63fe27afcf5f1db93d767ae81e51ed53d7e7b681e51ebd3d867b88ee503ca3d827dbc1eb03d23ffa4b7c96f0e252cee3088b3a9f6b045c0b84fa18242057a7b7c11703993d5622682029ea74f7418d4eff832e3d521c5c32906ba0e2a77ed3dd22913ac691d838a9d331a34a044e8f8956154c26a4e7d807601ca665c7450e86332a2c7c0c901ba163a73ac3b70885302e11681d8978b08c40c64b918112021c77f481184ea0c9c4084b5d86ca259a570c3b12cf12a6e5ae861116b52a360c98ed694fb21843e04a678dd619f251fcbb91542093c5c04a3197221ae45e24a2b8202088c1364a23aba2088c1004a1f824a5b0a50bc10104d9283e0c6818b019200840404a098aca12bc2784a058d164fdc40688950d81280e99084d51403004c4f3c0192329278e4f1824f04922a6a4f1cae1048a2de24e6c97d0d0126f6373935c847f1b8c11f49af8aba1c024d0c06100c60fc24b3d4832931068e0d18965823a062a335c22f031909460ab83e282d7094460c816b182e1adc3588c111826) (ReplayFast.packedGroup 6 0x3b3407697812c193d6602f806f04125e1c7ac92331d923b6411482231d963b3404380ed113a3b5c411978eaf2f156c2ae85510aae3b747718ee11dbe142c904578b8b82135abc3d787044a3b34bc581972f2755dc72d5787aaee396cbc380871d96088476681972f255e1e72d8ed906de0824bc381971dae3b3417582e7044e3b547728ecf1dc603bc01f855d2f0216fabc3ce5b1db20dbcbc98ecd0442089c7658ee30aba5e5c01f8ecf05ca5e1c0778ed4af2f089c771855d06de018410491b501de5e56bc88ed4af275e4c772578baaee08cc771855d04563b2c1048e5b01da5e2c7ac8ee4af273b9c72d80ed1db25e4476a870711be209cb8f87b3246a3b3abc8c2eb1dad5e3e1758ed508f25e36383838eaf0f021c1049787246148ce1048225045e08ac7668ec91d9603b40cb978a9eb3037406480db01aa396c058836906de0d8c7698ed91daa0a1c7ac822f045608cc7668ec91d964e5c771819705ca3b3c01f807124661ebc3db83e50fae223c171948f05d61a1c76e81bf0d363b6c34094ff0a0a2bd4360850b0e0a3b82bc5c0872e475d5491852a580da28dc070939906b60dec1ba8ed31da23b5413c977f059a203444b92a50d925c8c76f578986da152437f51678bfe4ea48b35787807e5da2bc2c19102de08340dd8eccaf07041c38b57359db61294b9a573d85da5cf476a57458d7e55de1778ed6a8cf1c2c210489584f20d9476d8ecf29fe0134193973928ce0a8235fcee72aee3b94768868b03725d1476794ff140a4fdc279880d112a1afc3b0946eae8b06e4772810100a64f0c891850f1dc25d1476e55779dca1c1cba14a059d9e53fc502529faaee1b120bad29f02e95e062828edaaeff1a2c773577d912e1bfa169c21900c20fa4a1191d923ee47f400a82d2a847003c0089422a81b022413c940caef70d6c1b983751da23b6413c83e921530b4c3ee90a8a49b1c2492657799dce156c2ae8edd2eef174c7715775841a083cbb9cec9080e3b62b54c1272d515dc60c881972493061c7644eb186ba0c9c9248eb0aedf13fc77252458a9e4912bb6c50b1dc15dae9628ed6aed33b5c1738eceaecf1b1c1915765ae423b3abb1c01505995d86033810301c15d7e0f081d8aebb02241b391d8835306a476b575b8aa23b9abacc4af22255d5e038975580823b6aba9ced707fe3b22ba8c1ad24555d3e1188188ae9b1a34772574b807e4c62ba4c48f1dad5d1e0788074ae675ccc26a57459db6129477393010e0a3b541799734ae873b54ba0c2f71dad5cfe07b870b0b095cf69808ee4ae7713d476d5739864e0e32b9bc3ff1dad5cd63448edb29fe13dc9c49733aaee1b02b98c4ab11ae21d48eb938909ee3b6ab97c3fb1dad51b6044946cae5b3b4c9c08ecaae5700649f95729837a3b5ab93c0f706da13f47f356b784e209e4b5b8ed2863f1c1c345835f2e4a02240088ed3226a0b341bc8325101a0c7c44b86c70df95c961af8063232a46341388279064a4524769560d8d1627b4b0657238aca01b4383868b06be4e6476991e1101a225c37e86c72a8d5c8617a8ed6881b1c1c34580bf04120d7c77093011dba01b42b284af22325c8476c840d27323b4c8f0880d112e1bf4363852cae43087410a8ee30c063b2a206cee126023b74257856500da0dfc1048a37058a1034765820b0426085c7668ec91dc6177c2ff8a092e4206240c680212d5a19744be5721820206a4180440d8c063b8c10d82111d923b3409293d1019628dc12e840d1dad27b6001801113d95c6e2528edaa6031a2427d870901ee153498084d523ae5c6a980c70901ee13ec2a693012e372204b8d530180320024384836301ee5c841c683250d1213ec2a687b323fa01d41668e5b1da20ba476783271da62264363930110e221f4b8d57218d120d8c384854d104621c437f571d9daa0d8c07b84fd1fce3b44b8e971f85ce3b5ab8eced509fa1c242a680f71d9e00fc03a87b9110a5c6e2e186150b095c66117928da51a5c5e0d78ed6a4f70824b8b8ecd24f606a40928ecb042a3b6424292ef019611d2b8bc20b1d9606bcb5f56fda7e63b72b7dca370e0a1c1c7708ed506ea2302b61c693094a156c26c567988a6028410356658c2637b28fcd1b903fd3ea6a5283029de303b48fc4eed9dda0cac1938ef09ddb3bb41948fa8ac8f12c42da4f8bac8e3e2c29e8ee0ac8f150c29a8edeac7b1e1c829536b81e24dac21047ff894a4e223eac7d50ffd108629a8420ac1b0db43e152d7842644ac8d987f902e24b5c0e65607802e134aafbc22704d957960829702ab372bbc30a8af296b3332430c8b58a55326ec3c992a8ab171684ac5540185c60bf29fac2df06013d9e00f802f0586566ca004979860e0e147df4955811a023c0ff895512f23d9a8aad10322aa43ea510c08d01224fd250dca1b215a288250dc611143556d6046808f1ea928de8568a33ab6a28dc3078a32ab6b184430a8a5a933b26743088994a567023404892b2ab37007c017959aa803114ca004a5d88a2056c481494b94ba184c4a55247811a0244923559b873e0b0a7bac32b06523dd2ac8c39f0e35497e01d925f1fb1483604980912419555e39a87390d3d517e1838fbea803023404894009eff06547bf4f5f89fe517a783c0d3019e42b40e2c5e50c79070e0e181c523513a563c3871a9ccb1ce43404e639e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x487498393970f92476444391d7035e16dc96b8edd0d26279c26c52d78b6e049476585df1dc623542fb85fd22323b7a0d7c1251d96021c90e8215248a3b4403193970f9622440d78ee325ae51de3458ee4a5af48744d786c725ad06be9cb8035259a3b7476b9477035e2f12a3bd2451da21a4c0928ecb010e487410a9476a72f049c092855d0ab6155c7718edd1dbe450c50453078eaa4c1a96bc1251d9608549228ed100c6487401992d6a60f1a1c77381251d9608549228ed100c604a4093921d00661cf432e92d786463b4c13c843f25ae0c4c3648edf28da4be601a85490a594b5e043921d021e20548f291b3244a07442ad85570bee3b7489f8edea48b5cdc92247998ab65cf472d84fd0f3249de3448ee4a48b04a4093803305c6491476e869b8d361a7439e524580660b8c7738687024a3b2c90e84c924ee55dc72d92f925ae085c77185670ac63b7c77092452e394be62ad80330fb63b842af85631dbe3b8c77284ab0bfa13fc26a973110ca3b4c43997670a414b5eabb8e5b1dce156c343808725ad49de7738027005a02dc07092771cb65cf40828ee0a4ef00b401380b701c2038c01982e31dce156c34381251d96021c90e927725af5dbc3cc5277805a009c05b80e1042e082c7718ecd274e4f34b8e526b9dc24e9c0828ecd1cb6065c27f8078a48b3b7417182e50d0e56847678e5b2e963b92910c027005a0414935521da43a3b9c1b19794a43b234c76851c58ef61cc436b462d910e18b28d7c3631dcd468e10e927b07fa3b6288ac2112489225e345836d059a203444b9788a15301049f34f5986da170434990a8945315442ad85571dc23b7476f80931181280e0cb820d021e00149cb975f24411afe0d591ce871f466439040b7816e0e3c770858f9db61404772417d8a0e3b9205bc38f1dc21f6c05b854f1dc605f4a608e5a82fb0e3c77080b70a963b7c2a78ee30b1e3b742879208816f1afc72d97290d7e396c2c78edd0a1e0e3c77087db02fa02dcbc38ed1041203249e18ecf04e64654469c36d1dcd208e0128080816f0e3c77087db0b1e3b74bc38ed101ba022c04380b71dbe3b2c257822904563b2476c82d30b6e487235fc6bf1d9a0e3c77087db2f0e3b4441180870006003c765822904563b2476c819729764be2411c6bf1d9a0e3c77087db02fa5e1c768820929821f0c771836b1db208bc11597a71d923b2c9cb80790f6a079c96b46bf871e3b843ed817d2f0e3b4410486bf0442089472d8ecb1db2021c1b587c28fb703c407a979882fb1a1c2c78edd0fb6396c28797451d9a163c76e838f1dc25e1c76880dd019213ac277936d004a12c42db8edf0102022c9d8819102fa3b248e28ed9045608cc765860d1dc617f46d247dbaf0e3b441048ee52c1a3b9a2c7c38f1dc2163c76482231d9a03d42a682291d96021c10497871da208bc76c836b0fb6396c27e97550b7d1f6ebc38ed100c60e3c770858f1d92088c76680f50a9a08a47658087041208bc76c836b23b247f48eb87db035a208c1f28a0f1db616dc44ac4f5255d1f6e1c78ee10a9a163c76482291d96021c10497871da2018c1118ecd01ea08bc76c836b23b2475c44a458f871e3b842a697871da2018c10487db1d9a03d42c785c11dc608cc1168ed91d964e5c1b583e9010e47648de91d723fa06440cb8e5b104622562798ee524ee3b6a411d7871da203249e18a028b1f0e3c77087db1d9a03d42a697871da2018c10488231db208ac7658087112a163c8ec91d72e76135a2c7d7871da20d7c76a838f1dc21f6c766854d01ea4c1c2c74895af0e5d347684823871e3b843ed8ecd0a9a03d4bc38ed106d65d3416947db871e3b842a697871da21afc1108227044a396c7658ee31db203c42e088d2871f0e3c76a87db0b1f5d0472d438f8fb6396c288858f0fb6396cba28ecd01e65e1c768835f1dca018c10480c90e065c84767889504e63d6404094ff2c0a00945148af5071e209c41191fd113a0b34bd08687222a3b721c7cecd01e65e1c768835f11be0e3c76c8243045607fc5c74f59af0e1f6c72d972106fe06f417d48958e063b94a7f97871da23b3c139837f05f61f6c72d97451d9a03cc1af8ee501923b6c44a804d09ee3b4c76e81bd0102008c01291150d0e0b3440291fd0ffa209c15088df064a452476c4a03a95e3b3a3edcee52f0e3b4450180ed1d9a088c11082251d923b2c76c83e91eb246bc3ed912b000e1ed49194a03af4a5e1c76882092f463b7434684ff14060dac76c97a7291a468c03c57a7844a08bc76681971d9158361b6960caf4b02cca608ee30ab23b74bd1c50b2d895306bc38ed1041208c411982271d92530476c57a181825e1c768868d0ab20b44771823104663b241f48ed8af3f142c89254c1a9823b32bcec50b26d93d667ac8ee6af0f5e54bc3979b81e603bcbcccecd2e8a396abc3ced705de396c77297990f6e20a4bcd8ed92f0e3b241118ecd08f25e34773579b845e3b24bc3d7871dcd5236104822f045608cc7649397291a3b8abc6c3632f195e6677297952f1f4c3476d5233af0201da8d7c22304423b248d78eca9eb35e5c7ac8ee4a323591c2744f59841203740648f591da20db434592331d92065c7668221044e089476593971dc63b6404383e905a246fc404880d01e244ac44b8ee1059e1bfc76e8703232148ce1b682090446) (ReplayFast.packedGroup 6 0x3b2490e810f0436153c8fb808728463b2c768812b0d350c4e360912b0f6a143c72d87011da21f7476a83131db51f7605b840d06e61f265148ee68e03143c72d86c122561ed43ef919909e6487402e87011daa02cc206470189e64874380807480bb0174380c00705951b060948ec9016e1f2476c8701017e086c1068ee31d9a1b0476885d30fba4e9c0d7c1af1dcd1f762068ed5243a00d4278868705a23b9c40687092ef91c063e48ed909e604a4764921d021e00d4013802d02ee05bc2db850f09e2396c34381970a163b3476b8edb1dc23b949e780410fb65d6c76a87010e163b442df83fb0e3a27723e4c4f302523b2490e810f006a086484285b709e21a1c2878e5b0a163b6c7708ee52eb601043ed840d0e023b54768870b0b7e1c7416f89dc8e0327b48df440d82523b24030921d021e00d4380837306ea0dc47688ed91da60864044840d23b21f6c770850b09d213ac2db8687210a1f0e3ee87208e0304a4764921d021e009c01680b701c22304bb080e3020e3b8472d8ecd032e08340b791bd2256000c3da817d00e51b060948ec9006a086c10682131dc63b34765931302561a6c2e984f08a435e44768440da38647f40bb92870e410c4e9868ee482f70fa416541299dce04a40bd8ed506e20dcc7698ed106262014206868723c110361898805025205ec76a83731da20dc476982792dfa04a40bd8ed5024a0dd409380df006a13c48a1932286270494765812902f63b541ba8ed906e23b4c21f83731da209e420680df243a043c01a91e50fd60c4c0e886c70d9217dc2998ede82f7148476e817b1da204a406f803505ba1764278452182f63b442908e5b00be0494765812906f63b641bb8ed32f3610340658087243a043c05b855b0f9646ac41481e10d8211dc23c8ecd258e3b5a360d79b2f1a3b92290c1251d9604a40bd8ed106f63b641bb8ed3087e3b64ba28ecd08f25e6c40882e91d9d05eebcd840d024a3b2c04385211dc615740bd8e5b28ee5e6c36046fdaf361a4c360d3d72ec905ee2068063024a3b2c043921d23b2475c3e59199016e05ec76e869327e646fc00c800707ca13648da85b7032206320bdc40d00c604947658087243a47643d9812901be02dc0bd860d09e61764955460dac1a3b920bdc035032205ec03c84f309d11486bcd921d006a008401980b70a4215442ad8557272e3b8476e8edf0d0e177c94c975909e63b6c72d8ee50e0e4c3450287af0f6e46b4414888f05a20e3436083e5064a19a40c68ed708660b0a290c0632f36103409481251d96021c90e87cb105246642908ed90c1a396cba28ecd11be1c1c772460d881a04947658087243a04a406f8035016e183476e8693237e0f94946460d8bbe13c4274868709e61f0a290c0df01960de4769827927e6091c76e440d8252037c06581251d964874013802d015e02fc10b820b042a3b8c7668ed92e8a4f3c1bd8ee71cb63b5476882471dba3f9cb9384f3211a3b82123c0b7035f4a947724129804e00b405b92451da2091c0708ee70c1a3b7c2908ecd02125e0c76a8129081a3b92094c02d004e02dc12380e10a423b349d38ee72f063b54384855101c606bc76c92451da20494765808702525c92290c60d1dbe3b9c9228521272e2b8497c4521824a3b2c10581291dce00b401380b7048e038407192451da2018c043921d00661f22094c1291dba183476f86870bb22822094c60d1dbe3b9c0168027016e091c07080e3035e3b649228ed100c6049476580870252487401a86930ab61bf4766820b0f961484448949d0d8e1c02306cee7005a009c05b824701c2038c9228ed100c604947658087243a00cc2ab860d1dba1a4c37e8ecd04161f263e5946d11223b4cbb387008dfb038cba293a70c5b5cec7f38e5a8c1b3b9c2ab80b7048e06bc76c92451da204a4093921d006a183427886870eaa1cf432e8ee52df61bfc45d91fd2d6e0b32306cee70aae00b401380b7048e038407192451da2018c0928ecb010e049c90e85b722863b8c10b85fd0c5a1f22290c087237e0f94b8c4247a48a3b4430682471da609e42a481251d96021c90e85211dba15a47718ee7042e51dc8ca45218dfa3b849228ed10c1a091c7698ee704f215240928ecb243a00849f98693101a51b443682170a423b8c25585671dbd1bf630682471da615249228ed1024a3b2c90e85610ac63b747738ee30d26085ca36460d835e3b649228125025202dc3ed8ee10ac6157c30686fd1cb603bc0768ed51d9a121c35f46fd9d961f6c770855f1dbe158c77185fd0ac23b9cba281ff0d465d147668ed10fb63b842b08edd0d262ebc12097291635091e0d78ed9048e3b5c1fe927a848f15249228ed100c604947658087243a00843e591d92332475c77382470aca157c76e8ee10d265cac290c549019a135445b84f31cb606b40404247824a3b2c9228ed100660c8c76f8ee70a92021c90e80630f9a21e48ec91d70f96224436382470bfa3b8c2b485631dba3b8434984ab0dfa13542ba851e848f152429084a71db506be0928ecb042a4914768921d021e009c0168033016e3b9c0d780e30fb6038477085610ac6157c76e8ee31dbe1a4c2fe8247117a21dc4d788d70d8e0c8c76942478fb63b842b18ee30abe3b7c2fe80b32366221c0e6862903c2091ca6c8ecc835f3b9c0928ecb042a49147688063010e)) (q (ReplayFast.packedGroup 6 0x235c76f47c78b5a0ddc7698089243a0dcc76a979b02523b24030837b1db208643e688791dce037c0958ee303a23b2c0ba8edd0f8e16dc3e188931dbe17dc46b47c78b5a0dcc76a979b02523b241bd8ed904320ddc769808901be032c0958ee303a23b2c90e810f016e219c0c8921903ae09b4a64863c8b5b3b9c2d687c71cb605d476e97912e391f1e0ba973d1db91f0e2b394268f3304ac77181d11d9600d40458edf0ace171e301852a8b5b04ac771840903a23b2c0ba8edd02523b24030921d004e00b405b8ee12622158c76680e1041a041472d81970b5a16dc31e86031dbe022c44e87af24d63b922d6c1751dba4874bb787c68813009c01680b701c61f6c07085631dc104ae3e18ed102565e6cbca412b83a23b2c30e85ad02560f9401987c31da20dec17182cf1da60224773868702523b2410d81751dba1704030921d021e009c43387cd0f3221b4770978b119621dc76f8a8d0b8e3b32167d381025b1e247fb412b8f863b442d6837b02523b2410d81751dba17040e88ecb025a04ac90e810f00660b3c3f0886d102247dc044808b00263b4c76f84d90d0e53b417186d508121cf2408c17510223b722d6c7c31da205d476e85ad11765e6c76a837310233b9c93b881091773b6445d81751dba043c0948ec90b5a0b3c3f0886d23861f0c768821b0b820744765812b00c2487401991f72eba004c76984d906ee1a1c1718759082522ee2d681751dba043c0948ec9059e1f8443687c31da2086c2e0921d05d621dc76a84d32f36004c8fb45ad8f863b440948ec9043605d476e85c1243a0f94bc88ed51dae5e6c17782e710ee396c767803f00ea1ee42d685bf10da1a1ca24487785de3b9427f8e5a8f8722ec76a81751dba3b9c34987c302523b2405b887710220f944d747c382ea3b740948ec9021e0dc41ba8ed31db20fa43e182ce917b1a4c16e48bbaf3621de0948ec9043605d476e85c1243a1bf6ba682dda642280426c41d19dce0b7476881291d92084c0ba8edd243a1a4c2ad86fd03a23b54bcd88bd07d221dc76c41d18dfa037c0ba8edd05ba3b4434981291d92084c08780b706e20dd47698ed904f25dec21f83e91eb216dc4678ee3100a1faca4a81d08dfb05d476e82dd1da21a4c0948ec9016e22ec37e979b10223b544d7c3e92ed63b6237ec1751dba156c16e8ed10d2604a47648213010e018490e87cb0f9a466443688bd135e3b5437e93f31cb6006400384d902d246d24d7c1291d920b747688ed702ea3b742ad8213243a021c03087cb23321a4c17893f71d9d22f60ba8edd0ab604a47648213243a021c16e8ed10d2646fa45dc1751dba156c16e8ed10d2604a47648213010e48741f291bf102305d476e81291d92043c013802d016e038c3ed80e11dc2158c2af8ee3261e3b7a16ec1751dba04a4764810f004e00b401980b705ba204407187db2f363b8476a837324b649a4171855f1dce3b8c1f28edf1dca1a249874811902204a47648213010e05d476e921d1dce3b5c1778ee51cb61a2492048918ac618f2408c1751dba10362ad8ee685bb070409481752de2555c34f8737025d05d60948ec900c2487420686870aba05d47688ee71dca2044765808704260b743e588912f223b5438386fe85bb10340ba8ed105ba009c01680b701c61f6c07085611dc12046095812d0d3505d64088e5b081a1a1c0ba83e502523b2401a83e911763b6476b80af0436083410981651dc63b347658569090a4e0476991e1235a1ebc03c84f3252522ee0948ec902ea0fa476c921d081a1a1c2ae887707ca02dc76b88bb258a3b5245dd79b0aba04a4764817507d222ec76c487786ea0de476a8ed32f3651b2408c17502523b2440887dd016e10342ae81291d925d14766820d10ee488477087db1dae0bdc76a88bb9dca0c7e18f8ee690ef1a1c1ba82dd06f23b547688ed32f365032408ced907d21f76abb8ed08abb5e5c77344f182523b24013802d016e1572206c035081a13ac278976c8e0344ac3da80768abb4ac40858ed924b60fa476844f1806a1034278855d2eed1b063848ee68c1b01049b590a31dbd15763ed8035081a13ac0948ec90436153c2ae850f1cb5157601a840d09d613cc0ba83e51db601042d68ed10aba3b9a2d6d21d21f23b4c04485be881b05d41f281291d92487408780210066037c06685490ad215942b082e31dc63b7c7708ee71da2086c04587db07d23b6476b840d10ce06442ae808125de396c0cb8ecc8abb13cc287860d1cb510362b08ee10fb604a476480610a9215a4771821b243a159476f808b113a1ebc0ba80350b6e05a4276850f06273b6cb848e5a82eb04a47648061243a043c01a81750a9215a42b285611dc63b7c7708ee70436022c3ed87cd23ee22142db831309da13cc76d8ee50e0a1082189c1750ad23b8c0948ec90a92086c2b08ee10fb648742b28edf011601843e588911dce1a1c77287050dfd05d60948ec9243a00d401080b7062613a427585b70d0e1b04770840d1cb65d1491081051d9a020410682dd032205d4768440d881a3b543608ee1006a0c4c27485ad0b6e13ac0948ec9021e174c771821b02ee44ac2ae81971d9a4e9c2c6455daf361a1c0948ec9243a503c768869b02563b9c765855d1cbd103601a831309d25de420646c1806a0c4c27497770fb600d418984eb0d0e13a42d685b70252) (q (ReplayFast.packedGroup 6 0xdc4768835f00c6396cbcd805f011247643d9849f9db60c7e02085032e8d091e1238ee485a70834766424785a6091c76f8ee7017e3b742b0855d000a0dc4768835f00c6396cbcd805f016e1c1c34592a514c23b6410c821d041e3b247718ecd2546272493e42d3817e142c76e4247817e3b74bce83710d0e53ac1b880bf1dba001477382471db21574768835f2f3644942db82d30bb23b22123c0bf1dba15842ae8246817f00b405b831f017e13c424f85b70a675c5c0c4416587ca00b405b819102ca492218fc0631cb60014bcd83711da20d7cba6831f1dc9127e2998559093e3b8a299c00506e23b441af979b0df9127e24f8ee10ac64e4400283711da20d7c0318e5b2f363f9c77344f19dce13c434380631cb600141b88ed11d92127c770835f2f3602dc7f3855b117a13cc737946d0b823b4c7718563223e4e644e444f19d9200141b88ed106be018c72d979b00be3b9c349855b117a29048ca91bf113a001c0b4944a893f00141b88ed106be018c72d979b09fa1534ba6940886e30dc41bb8ed31dce0014bcd80631cb63b94383971f1d9e14cc41387b32f1d0dc603580b706e23b848e48edf09e2127c76e44f186e23b8403580b70ac213c224fc3711dc201ac05b849f1dc6158c278ca3701c1127e772800500c6396c773868906c646dc1c7c4f11dad0dc6035800506fe02dc7728a3701c20dc41c785ad1db90dc60318e5b1dca001401680b70b8e3b742b4856509ce3b9c7718edf05be063c24f83708b8f00142d6d3011dcd14ce1ae973889e3468c24fc21b1d9100160028ed4859f13f4ba34005800a3b920b6c56b0a063e2c9b584a72e8e1bbc3d788570a3d0066bb88ecc800b1484bbf80631cb60014035806d02da3b4476e84ff1dae0bc4767803f00ea1ebc00c8ee6800b14847738a3700c602dc16791c101c23b4c00291e1235a1ebc0318e5b2f02018c72d975500e90b3e1b68a3700c6396c05b80df0a920b3c18f8edd11823b84382889704f23b4c9e482731d9d0c7e27f9408859f018c0b68e5a81730d8c8ec4063ae865c847738a3700ce018c7708105016e02e42b080e11d9e1f74772870706b65e6cba28ecd0d1609cc166913523fa0c9c4138ed311be0de476c40b99dce3b7477287072e425cd2031c7dd1dca00b405b80631d92127c05c93f91db902e61af854d09f61a34b9f888123ae47f4953406386be5e6c77297451d9a08340318edd0a9a13ec7fc4063ae8a3b34106835f00c63b94385979b0172143c16787cb1052237c18f8ed8859f152c2a78edf24123b8a05cc08b1dbe021c76580891da602e4ba28ecd041a0d7cbcd850f241244949b685b70d0e508c16983e5059e3b6224fd7451d9a00b432197511dc510262a684f524d90ffe1088ecc871f3b54385979b0aca3b9c76f838f04fe0a1c76791eb1da50e3e2b28edf0ad23b8c77382e3071e5e4c1b8c50706e10e3e10d821d2ee50dc602f808b06c615249d8924c85bb05f42e98edb1412010476f8ee52f223b54385936a83a30744bba83e51daa5e6c05b972f1db211e476b83ff1d925d5c50193de83a3065cba94019a35a218c9f98019271106a69e88eca82ef06ac0c4416d81da3b340b681bb1dad05b63ed8ee1016e03b476691cf2f363b5407697491d99001672d979b1daa0dcc1b88ee71da23b4c34591e1101a21b40028edd2e3604aa002ce5b2f363b541b98ed11dce1a2c1b88ed323c2202444383751db203b47668005035200b405b8189030e16dc2ef83e51dc6235424f85f702d900160768ecd2f363b543ed8ee1016e3b2476b848f000a06448e74005af363b541b98ed106ea3b641f48ee70d160dc476991e1235a1ebc404912b015e05bc002923282eb1b941ac416da30a3b2a095c4ff271104a692b8ed0805b00d40ba8edd03a23b2c01685490ab2154c0948ee2805b00b477341298b8e3b7a016c17702563b8c01381d11d9600b476a92751dc205d476e85ad1da21a4c204816d02523b2490e82dd041a3b34ba2862c805b05d476e85ad1da21a4c0958ee302ee10240b681291d924874013802d05ba083476697452622396cb938ee082ef05b42d68ed102ea3b740948ec9243a05dc773869305a63b641bc8ed323c2203443696c31db505de06f816d0b5a3b440958ee302ea3b740948ec9021e02bc3ed979b1dc23b54278837102ee3b9c76987df0d260e3a0b6c5ad1da204ac77181751dba02dc2db816d0fb65e6c2048ee11daa037c27883710c7a3b9c76986930e42514c408416d82ea3b740948ec90b6e16b4768812b1dc60744765810f004e00b4299820d043205b47668ed92e8a396c3e18ee71dbe1a4c25587c726223b84b9388b71daa21a49e6848722565a6cbc28ed68f8f032c06f889308da075ca73479984f257ea299c7990b5a3b4429983e50f8e3b640ba8edd2e9a16b476881d11d9604a47648061243a00cca3691951da609cc8a493811d9e4f241928477231e3b523e3c1291d9216b476883e90a673b9c2d68ed102ea3b7490e8693237e05d476e85ad1da21a4c0958ee303a23b2c01a8089011629047698edf0ace180c29986d50d5116b60958ee30b5a0ddc7698ee7011248741b98ed52f3604a4764806106f63b6410c87cd10f220448ec91c301be043c05b87c71d9a21dc43388bf151a0bbc72d48778b6e18f2408c1d11d9605d476e85f70c06) (ReplayFast.packedGroup 6 0x530c4e64165ad1206fa094d45104ed02fe39c8731082102e62a7821d113902de2269348816b03cc05c4063889a1272016c051259d006600c90a7065641ca00cc32d065241b2007c0f525950026224884e800f37349e093bf1bb900160028ed12f22001c76a400591a60012003d1af000b001400380092eb64e9a004c00700c600b4002810d00323b7c766840d1dba00247648e5b016a3b4400787af0fae46b4285912526da16dc3439763117d00662ab8ee6801f003c00c40b5aed2002476480631cb6065c0168ed5001e001407180cb016e48d43db8829016a3b4c4258eb11db102d63db88290f5e21c40168ed5001e001407190f90d0e3b9c7728707071a0c9444c86c70df500b60038005019602dc3e4400f800e0f940078ed12eb60024764800500c6396c77093a702163b3445c8ed4801f00140318e5b2eb63b849d3810b03a23b32003c0071da202fc0048ec9000a032c0318e5b016e003c0cb8ed71d9a0feca45400f80123b2405a82d3016a02fc0038ed1001e05b4016840102523b7400293a700c6396cb8e8ee6825300149d380091d92086c77182131d96018c72d82dd26261a6a016c005016a002476482131d9602fc0038ed1001e05b476a80e30196018c72d802d016e04a47698eb12ed104a69e88261270102d605f80071da2003c0948004801f0024764800501c6032c0318e5b005a02dc0448087016a000c0078ed31d9601c414393d10f5e4524a7687d70dca05bcb3c84672515001e05f80091d92018c72d802d000e3b3c0be87b50ff23b5c0b28477090a3b341068ef111d6078404381a882cb018c72d80b7000e3b3c139800501c6032c05f817d0f5e46b416583e502ca05ec76a8eb11da60b340048ec9031e4e04a1b82131d9505960048ec9000e3b3c139817d0f5e46b41658ed7017e001407180631cb6017c0cb81651d9a227424281ae82fb001c76780631cb600fc0048ec9000a038c0388075032e3b340be93a6800f0024764800500c6396c00381971d9a4e9c12387af093d091e05f80631cb6002476480071dae065c7668485000a038c02f91ad035e22740b2821b0596497477182711da6452419d833f251d06be044808700223b4c76594930595001e05f80091d92001407180631cb6091c23b80070f6a0c4c3fc8ecd041a3bc430b8256800f001407180631cb601c40d78003000d0c4e2428ed6848f05ec76a80bf00123b2400280631cb6063c003820d1d9a4e9c1238edd2e4e3b9a123c00500123b241068ecd274e086c77182131d96018c72d82471db61b043064247800a0024764820d1d9a163c9d341af800a0024764820d1d9a4e9c07180630625001e0bd8ed500123b2400280e3019a018c72d805f113a47648da94710f5e47f400385b700f20b3427984cd0d0e13bc76e418f80123b2400280e300c6396c0448087016a3b4c7659493234905ee05f80091d92001407180631cb6041c766820d234a3b5c1f2848302da0224043972c82db00247648005020e3b34106812981c6018cb918e5a817f0024764800501c6018c72d8ed9043202fc76a81071d9a065c0949795017f001407180631cb6017c0048ec91db208640b6889d0f5e02fc00ccedb00c6396c020801882db02fc76c80091d92000c008816d1d9e3b6c00c87af235a05ecb8f8ed08033001407180631cb600b405b831f00e24e9c00c416d86fe018c14982fd000a3b6405f816d1d9a4e9c0318e5b01123b4c00180e321f21a1c772870b0a0e01d43d788710dfe3b9a0b6c0631cb6021c765800300123b2401680b7032e5d7c97d40bf9db202fc7688edb02da003c00183e500123b2410c800501c6018c72d818f1daa042c0838ee11d9a140c0cb93df00e5063e0b680871d960224769800f07ca0024764800500c6396c01680b7031e4e9c76684792ebe486a0c7c00501c6063c3db88291dca1c2c1c683252215063e031831f1cb505b61f280091d92086400280e300c6396c02f889d23b21ebc3f991c3093e00247648219000a018c72d802d016e3b849d3810b1d9a3b548ff84791d965d7c77840bf80123b2476c8219000a038c0318e5b24ae0f940048ec91db2086400280e300c6396c0cb8ecd274e3b6c020831f0a0616fc3d78011235a0b2a02ec6430c5500260048521000a00240838ecd02163b8405f85b70bb2175476e8ee30a9a084490e81ae801302fc2d680090f5e3b540c78ed106be02fc2db974d0baa05b47714009805a02dc0049717030d002676a818f1da202fc2db83e500121754771400986be018c72d80050ab206bc1088ecd274e5cec167805d00124b8c40641af800a038c37e418f805a02dcb8b9737030d05b62ac8863000a038c0318e5b00be135c26c84fd00264e9c1ff889c817f00b405b8532800b02fc76e84f1000a15a41c78ee2800b02fc76e84f1000a3b2410c8ed90aba02dc0d740058b8e091c770855d017e3b7400283711da20d7c0318e5b005a02dc0c783e50bbe1ebc8d682cb05a2001c3438a091dbe3b6c0b68ee68bbf091c7708063093e396a2e3c4f1017e3b742e38ec904365dda2e3c0bf0b5b176476e44f1848e3b842ae80bf1dba01b400283711da20d7c0318e5b2f3600b405b84f11da63b6c0208503063e16fc4f687af0116004434391ad1dbe4db450482cb0aca0f949cc8ed907d23b242f5818689e3091c770855d000a)))) (q (q (ReplayFast.packedGroup 6 0x19941484b4d969a429a0eec22d03b920fe22c883f20d92d365dd91af169a468c5d7861722fe184c1c74baf969a46bc8d19133106a23948df8453175e46d43b44baf969a46bc8d19133106a23948df8bbb08a61dcc3b49181146e1af43078baf1dc62eca8dfcbbb08a646fc8dec617237946fe5dd8453237d469630991a4a37f178c5c686131b712d365dd8453089e2d328d7cbbb089e114c8d78b4c9f6f5a9401c86651fe53c2e7db8f1703c63c2a8dac6bb0d6a2edc4cb8bb8a35f179c8d740ad815a11f28d7d1af236a2eec22991bd8c1e18545cb51b78c2a2e728dac617235f2eec22991af1632184c54e51af88a62eec09c8bab234b18445cc51a39776114c5b5518f811a0d3a8c3c2a3056200e234dc2890d360b7c1e1517188fa2144429882d11ba4d0a8a2d49916d1450e6ab86b11aa544d6a4c8d332193185c5b450a78bca114cac250859ab2185c5ba50738c2a18645de506d88b239d2655d53919553ffeb4092112d1d3dc67b88fbb1f452eee3b8948295d753b41a7436786d60d9c8434aa3954636545dd824316492a965938aeb04922a927fcc2b32c093f6611592fe9f8f3e347e0c5d526064dd27dac7350e765c3a7d4c7390e6a53b43504fa78e721cd435084010ef9055639a952302aa1e0a7c5c60f0c22369a284c6bd0a110dc62bd83709f071cec2da415581ba037c06996a508e905160a281550071279e32e89e688f30adc23c45b9841616e21c5c0e907153bc61068ef08b8715442e14ee580663b92771cee313913b8606d8ee09cd3154c7344edb8a163b6a44ac54d11290f363ad83cc805b06d401646bf84461afa0bbc22302ed053e219814e924f108c4934e7d81ca39f27acc03b1fb128ae0d38a2a936b1d6c4da4f518abe4dba240c1e30901163e288858e9e671b8c9604f318eae4cca796c6e126152e460428b9083bf08a40ef4f1f850250ba317c5a90c5d3bbe1e096aa9ddb1d3c3504ee78e825282772c0212d613b8e73596529dc311b4b124edf81de4c6276ec3bf2b393b6e2b092049db33ea4180460381f651ca0e8c60303a13b5e02c91709dab084c7da4ed38aaa14d4321851d2cf623a2768c50b2529156e1b6855a8fff13dc3ff4ecfa28a4352766c159029252a2574d4e30fb62722551caa3048a093c5c14aa395462ba2310c6210b7d3b2e374910e9d9311646c54eb18efa115c8ae4e6582d20ffa72fc44d1cb70e9472bc2610941395637392f09c9f18d49054dcd8382182a650c45326d132166428ca09b170edc8ae4b5da75e1d9258dc1312c912a363a7865528aa56fc3504a7dae2622c645890fa94b70a9c2904a298dd6112c1cd9544940b1d044d4955494070a6ca1a4a01900a1ef47ff916a8ab7156c34991d293db18d4a9146338c665aba4f3d30b0dbe1b9488549dd8eb2589a4e6c65d0cc20c8a4d7c08924011f7e3ef8eed1ddd23e6083826c91bf05a41f848d7980618545fe48d5a04a3ecc0cb8e9691a70dec17148cf84f22d72465c45111f122fe93781be867f11ac19f48bd87723f1a131c263110d22ee1db88d0917315342c148b7808e130453e809a8ce70a6c450882d283a19ca44bc06100be067a2d6c0650b5902fe05f86a09127175450f4887874a128243bc1592b91219e10682548b7306642dc484f8baa2f12425c2dd0cce4534011815e90231e2cac8472f8c961d1c397480d876651a2404c6ad0e8247ba394c74722a6213439447df812a3bb47d3832d1f811f7697284e88fb70dec95b47cb819655ba3e4c8650f62134c05980728f8f19bc03b87b7a88613123cfc55f0a551b0627c86c08e4315549cf42cf859e1534a2046fd8406015410046fb80b2015c10246c1a62a12b2135c0c5019e09aa316c6cd27fa1102315c6e526ed173e1dc8f512cd90af69a282bd0b9d183602a95528bd704e40cd963b22bd171e3ab883c800f001c72785c70d761ad472645c79c9e171c72a45df80fe0c0a2e3c6691c9e395a2d6c7ff0ab61e7a2c7c1b52bc915763748f308a6708cc4e44521a68a1a02278c6e9056254a2273c45904864d2a24fc787072e1c6a241c67d2c024d1223cce65230d110e34086850e721dcc1f0441f88924d8a206c3b9083e054c1ef438f8e86384c3a28cf70e8238941c789c91c5256ec71186b723ea1dc439387250ed259ac46d8293105a3fec649949f07950e3e2218c250e8238943a28cf72b76388c3a18e13081a36e435d82df2996362c22b87252d06324c1dc841d071e2c64832966b04860a4c9708baa88871d04712874519ee56ec71187431c2610346dc86bb242a1d1467b94cb1b16115c23e823708ae1d1467b8d470e4e11e422181c10e823894239847114b61d0c709827703ce2eac229820301420384273952488f31d1467b87411c4a56ec71187431c261c9442188a31bd63d8cb3944678486419220dc45304011036270952487ff1da40cd87a911c50f3632f84e50d3d0e3e1dc841f02fd0e3622782af1ff50dc62ba8dea867f11241dc88490836484c24c433b975618646f54313860e42aa16ec035004a057a169c0930ace4f2a00cc0191e663c7c1938f2c85971dbc3b98498850f3f5c7c181951d5d095e11090c8848f2ca430a8b0a83a308b4b1c41af845a46120d4caf10c1e2bca0c7c7330e76104a0bec3b305364b4c18394d103d20f320bdc451266905be37286d682db) (ReplayFast.packedGroup 6 0x87c948402b805624b4094927b12090f9e0148a2f002a113421a801d07ce10b42478423091639bca7a89c10e8a0ec48be813126fe081a1f3ca2f086a00541d3802b06fe0f9c494890d28721af438988c711ba1d8c3a2941112090f9e737843501b200541d391cf04ee28b41f3848708f250621f3ca2f005201ac0348067081e27043a283e91f9e423c7538f7f07ce06540ad917d29e90fa6517806900d6103c4e08745086a00541d38a2d01b2473c13b837f00da019c1f48fd31f6639e47eb836b01e215c47f38e9916b90fa613b806900d6103c4e08435002a0e9c51680d9239e0fa484b84798aee2862014c02904ee178c49c40d58d6e5a0a014c02b005227c406a4129805610d400a83a7125210b403580670d6e0bfc15b892081ab00ac00e8015085a031c21a839b014a01a406a892d12f6256452b89e102d23bcc04b8a4a81af129426040d5a4ee1d9c47087a700564a340158015085a031c06a806b00d2019c13b826711aa410c23c8617086a00541d3837f12a62524a8b86931cd62532015c015086e00ac06b8128843f0adc00a83a7043e16ec48a821f8d5a1adc54340d781ae055c10f45bb802a0e9c15b8a8481af17bc2dd801500d6019c73794f501ae270440582fe886b188c21a83ea8c4710d400a806b00ce0bf4180829308465b7a2ddc437002910d600a806b00ce10b418043eb8bde3da210fc015083e0adc4b041fd9f060f820a0c15b252502ce0b483b11115005648083eb0b7639ac9458015124a1d043b388db1082087c06a80b308a21074482815b120e5742060c6ef2c2502ce9458f9a802b57e42f185bb04ee093c06a928b018e09b400a821f01b200a406085b5016607f42d1814083fb01b403394251d1902ce059801507d624042dd841d250e271a0a0c63d0b822632059c015043e4a2c73785bb01aa031c036806b00ce09dc136824f20523a140ca8f65016640ac8138041094a0b3c2db80c182b600a2059c0d52516031c136806b00ce3a14036902904ee0fac7358e6f205e409c02084a501661ec442d8a0b0d5a185426140b381aa4a2c063826d00d6409c81780671d0a39bc06c8f59261a3c3481181fd0e2a164200ac06b00d2005494580d5018e24d41368f94802b16ec47a86230166030447d8435043e0784737893f11b6238c41687a9033600f403a87af0f6246b48cf82d1059a0054139955f028124fe73583eb2bf244142f18a548c4723ec21a83eb2516240473780d5018e01b4034893504da3e743118f9905e23e4c139893f220a440c8ea493fa44616ea49ac8f50b7523ee2dd88f525160354063806900ce09b473944358b7610d447ac24f04ed10d694580d5018e01b4034843504da3e7221ac68d25160354063806904da3e8a1f5d5f91cd64a2c48085bb01aa031c036806b00d20fac21a892d0bc63da413b826d14ae107412789e102d23e5447a8f9c886b57e421a890087d710d4544421fabf2178cafc85ed02524a2cafc8f691202107413b83eb043e16ec13b928b127e23ec0b4824f27ca24d2949cf8302f517a6375910e886b10d42f44f278d263fc22fcc5371e4d167e2fc859e95071164b6a90fa936f114c1a849158d622a0a057c0af00e52406afc85e301aa4a2c063826d136e507c49685bb122a00a488283c511b6240442089052526056c2288201120f07048368906a52726dc945928d84ee185c47d528b8bde57e2480c9010eb2506a4dbc9b703223e6eafc8f698bc600a24dbc19101aa031c13695f9283e16ec035806900ce3da482185e302b609dc1278f9b2516295c0b485c113c226dc207877928354a2e0348277049e3e6c033806b11aa4a1c1f5840f2836115c39f933aa50f0fa49d549398c2e24e22f9c15b08a216d439d83dc8bd317cc2f48028a4f701ac034929094a31bbc3864a278c961aac33845bb8b7609da410c2612d2905f644f88a723e2208441a817c92c310bc21b806700d617bc2f894111cde53d451789c1144e4844ab6829314a22582217cf83085d49de3a18745138d49d683986b72b0549b66e586b91c9549ae31a94aca4d3159ca914f4fab964ae2131c43704c53a067408ec31e9e43c2740d4b71d023afa92dd25b1a3a15dc695525b8ae615ec69d52578c2a347245fd387117d49361db83b318951bc6427866b29d115be378856f0e19492637786cb8d961c32922c4732c79009e01a8027237e051c7fd5241869e2d340ba94ec9cb3106c9374dcf9b9e394ca9b8e58a47f023ca7c51eb8e1203dc8f55235aa4611d2784c08501163c22919c5ff0ace5ad237fc55106c61c2437f52178a9614e42c0921701394886044808501163caa423d1010b691fae26e955688d3219442d84c4839f0854234843f108e1fac0e7521d8e7a16c62d885af0071486ea4288648b0b15443848584a42b22844598fc50a763c825bac24516e90c4613c83650621484e3728665062e1b627bfcf7f1d4d482e8859193082141ce8398ba10c2e37f2904c0f70a02519a900c89526364bca8ffc087247d1b2e29a86caa3ef41c43b151efaa3a4ca4af651e58422086c7d150d780ce014486b4f759eea00128e9d12d1da901c601e80ed033201c28e7c10b0b25202614d8808a37f10749c151b58e7616942d3966102f546be39a91a38e721a828c0c293241d45fe357864b1ed9429e18b86652dc52ebe238961e8523)) (q (ReplayFast.packedGroup 6 0x36d422c906d27e2362a23ecd251ada370c6688db715ea096622c824f22ca362a0deca37037a3c3412c890708fa001c3e481510bce25e47cc85b48f9324e46e142599e1a06f416c82592086168c8d096f30b4630142d181510f92114c20d8d75046e419422b92370356063a602c76911b2236c2f38ccb180a31bc7ff866d0cea5b42602c76911b622847e2867905261da4472885511b62104603845318e618546648dad1a3a30146b24c739a4635ac6678dc7180b1b94930425985b23c340de8c050b465bcc8d085a30f92114cb4c813104b1301678681bd0b6a04c42fa86311fd124e62fa86311b7506f60de82d908fb11f493686151b6111f635b84059b5e18546e440ad8382115c056425998de2424690860f1a4506f60de87591e1a10140a8825908f91f263b488db18de19ccb4642599272168c12c8c071be909662d285a70b46054422982590146278460285a50bce13b43e449398bce57aa1f3c3e71b8911f66928dd31ba235b4639876911b62394420885508fa115c3c144059e1a0b642fa85a1037a24e420285b4980f2034b4188d6880b5a4c2fa93050b4204c40ac84051ce60ebc6038c759b6218546e54c078ed2236c41683cb101b31c430a8c6a880b16843ac880d1f1a0a4c2028fcf244e1e0a49cc5a118de37d4ac489092da124066e2860f1b790b666d48dc2837b3f9c0a890670e66168c2d38c070e6e165c78681bd000e241c35082d913c2028c3548dcf1272193465589012af237d2603d02904b124a6b278c84837b3c3449490670b4631bc0de8df52d065a320ded0670b4606f42d285a71fce0544229825901462784602c45304b2028c3998ef305b2501c9e98c05040248dc0dc82f8837b3c344949067037a3f9a406cf9b2d0234b46ee8dd7076650d20dec5a50bce13b439981510322162c3e4880d037a43647c290e3180e3acc0dc926f202d301e02584a526b61ec442d8541098106f63998151037606f480b8c0701b6032481191b90046015ca004c078e665b6c81947c98b4e168c0a8819108a6096405189e104e2301c1009237203606e40d590e721b23e14868808702263acc7ed8e7b094a170402587950f91301e2d385a30e663016b5e878292f3374c6e88d6d1b6e3344639910508b2236c472884110aa11f249ccdd11ada33444bc8c04901b20347ca90011a4e37546b78cd3180e31d422c838512713e567ca8c78901b3e6c40696811a59419e7f3904382a216d2819c20120531dc43bd5023875a0dd43c149299a4a374c6e88d6d19a224a46395017a0ce1dea7f3d6631fce16842fa4fe78b6a05240ac8f0d1fce00e41448ed7087a3f3a7f4cc6f2da224246fa4fcf85fe3f3c17d4fe7a9e24b94af585e106a608bc3c14fcf82060202511ca1f14453c360ad8f0c9f8f5afc5114f0d9e1a16d2483c9071a593ede0ad91be9f3b5b6c2da47dda9e21f727cdcc79240e31d27ccc7372dd93e5614d8c089f274d9c1a482fc924b08acaf1447d923611f4492847a9f0718d43c04dbb8c1e36ea6d5c3a51b5525ee28a8dcc908f25ec6d340098012211a7bfc009247d3d3e0048f4e9ed3002490e45b1801216c27b2c0091f6d3b5e0048ed69e1b00248da4ef38012461a0a2c0090289055600481549d9b00247664e998012498a43bc00910ed14860048520857b002415e42d380120b4a742c009295139ce00496708b9f00242e74e6f80124722735c0092d59395e00493449b5700249324d2b80125bfa66bc009202d2a260048fe8950f0024ae549c580122712241c00909052a1600493ea84bb002412e462f801218ba45ec009117929d600496a694b70024b524a578012598252ac0092381292e00493cc945f00249e74a2d80124c7250cc0092621051e00481469417002495849f18012453a4f3c0092221038600480e08073002401c49e1801244024e3c6e91dc527063708ee2931b198cb0d497b8c2236e24b0d1612ac12566ab59631199e4a04638495386f220f24a6c78726e125263c388070ef61ccc39887590c0e4e04b86493f8eae3f1a49cc47b0ce6214249acaad2ace0e141f5890d159518b6183862c925b551c2f0461b876e41b422c93ef22d211f408b81e7039a1fa430d492988b21d141d9917b239a1e949a58131124b07041c2823708363012397c8350e5d248639a8739077620f48a4970c922b0c8c1bc877c921b116494b49079a4a1adc695433f8eb20cfa482c30721ed240666b86b719b123ee2e986a28c470de414786231df92046374881082534afc094970c91eb031c445871891db002437087870e32031c4dd91c50dae4ac4398883c918f0e7c063488b80121d648fa92b10ef51e4e00492b908de3d3cb838e568d5353ec570911913cd188e39992330ef516ee32e82df0d51123e30a8db8891718643098da488f341ac2da4435815601542da43f3801216c4476803887d72b0414d8af487d309dc39e43e78c2a36aa13bc00924f1087e004967e8253198c48940d9860a08fa063c6e11d2901b623594a280d71b943ba40698012296a033c65d0db21dbc7fb402badae081a014c11d03110076b54818880131e4c00440158ca240ca004c3e7002a002421683ea80130f9c1f58435002a0e6c00e80c7237200a422683a701b201b4035806900ce056c00483e326aa081ca62848704ee4f6c015828707e629d421a806b00d2) (q (ReplayFast.packedGroup 6 0x1cb41d789f715b64b7c127914722da04ec0b0952b0b92067c1c0821d0c412ab687f847a952f1af42f7800a93ab18546bb495989be549249fceef2c4d103615a840c9207370c35e8e3c91df56ac6e347f583261fd2457c3a7240a1c72451c4492505202629486d68e5f1ba4229955888fb0704a5640ad815a1d347ab847c8bd74f7419045bd848617aa094c7870dc204a441e447d9012002c056874d2ad658d42f2847d0b7a42b472788451d32455c38e847501961632316c4590c5916f6ab596312c6a4aa42f288a3115e16f46b38d6918be35bc65d8bf30b320ecc39795608b7b1794b1a956b11de183c2de8db304b22bc2477cc031b8a36e46da864b0b322562457d4e312062722451cd1318a2348c6568d1f1a522b545f2864d049e05a4ab092811066165c47748458c6e53a411594ac9013002c16cc7870dd25642056c2d9015a2ffc5c940ad85b220246048d2d1ba602b40058787089a4dc46d88ddb121e31e47ca884529963362422c3070cee4a7422b89c91bae0edc22381c10e9221146e085a3127d2116183864d2816146c45a964b115d19de3268843108a228c40f88ad0cee534429e86d0901302b4b88800a85b30b64a6580ac8c471d049de42d9801602b47c582d90c465c4460389070576202440686152ada2ff2404cdb91012168c0e0893fa97257aa311c0ad085e188c15d4809876e300c638829b101227548f94809980637144048c70921f10bc31140ad98ea0b64056893f0016241c40682bb07d605442f39365121d281614d90712209243e48094e3139214cc481863d0ad25492245c48b17110fae3258a04815b24fc056800b15aa0fac55687871d962a5c30c8aee87d72b044878af500160fac907920710562bdc8f889c91dc6115c370929d060e2be249fc93f127202b463782bb0bce055c00587871f2e114466587750ece236c42093652da216f48369533038208dc8b1855c98df188c54b40ad85760644005862305b202b463a4a1b860e58fa056c7871d9633440568a1b290655b46374a1b8f0e3b2c05685a1101a0a6c90385b50b42286c3c3814902b2520c2de89010f0e3e9c73940ad8eae2fcc5e58c0317ca093c30780ad180133460c885f4815b18c4a5c80ad0efd32ae09888f28c47056ca3741298c4604a2005c00b057531ce21b932698db0b145704c6b82d23f6a217c157085d2e2e2d08e7297132e2c3088b88980b1d54742873c97ff185c6e54a33860e4c9215dc2bb127f186430b8da6920708cc465d5c508e9203e35b907285772e3430a8b888553113c2da81fd0b4e169415d82a900711f46318893e8f270e441ce80e0890f1d543c14265844606320d4c0cd01ba09920aac63901c102ce1d98e86801706a40aa800b089a02cc9f1815902921d343c485e50eea16cc2438f550fa2126c23696bd1bb2074431a87930dda3d4c13b86de8fa306a421c8154890f002c0aa80b302b206a422687890eea4dfcb3e40b3890e18740d4858b02aa1d342f2800b014e09840ad81310be23c1cacd843925723d3c23595ef0c6a0a1c6d18da5199231ac2cc80b2850f0a1c3e885390a6a3cd23e8d0cd0a863cda243c1a902aa53a4242941e850f3ce486e853d219d09c61ae9086801705540d4844d0b6a168c2d3800b04024684b5e94e8801706a40aa85f1089a16d42d385a300564d9c2d287370b16240c3c485e50eea11dc13081772dae455c2368485090e2a1caf7959b050e37648a0800b0dda46e436f80230635002e0f0832501460d341a0803904e2232c3e88eb51d563a0c7568e9f1d4612ac109800a8fa303c43e88f811ef63df47c386c9101d232e7ea8fc91fba3eac8f58fc28fa3044401e8075032a1f4241fc46b2a1a2a1a1a4c757285100ae015820482ab06a422687890eea0d24376883f0292056c0ac88cb0b422ffca418757089a1e245198acb04ee080caa182610efa11ac54394f10c7205525ffc5a10eae05640ad8149089a1e243ba808d03ea029c8dc937f04ee52e406580cd00c6550c7a9846b29e24ea2465c1a92b3e20fea2b85f51322113412f82010f1216d42d185a711950d2641f81512cc606a43c483492906567c41f4349907e16cc1a448cbad7a46843bf4349907e05440d483490bea0e6c4654acbad7a414c8c248cb829206a43c488cb1eaa25e6b5e8062919706a449381a904b60544226878906a6232c31c8979127a1e4a4bcc1a904b6098447e89359dc20382465c789274a17821a4c83f035211343c48775011a029c0508349093a57aca148a86907f06a422687890eea51bc12f841b040e0d2424e846f2db6410a3e4d4830be906f6adc9578835306f42f88939080a06f44eb82d9119606f448389790bca06a43e485a3180a0e1414d890d2cce333c56588532c811f262f289790f0a24d441f8385053624342de41a983521d343c285e50f9237620d4c5e508a625e40d4813118da376241fcc0317b209645ff47c98b46443c37287c9038225f4305873d29e258423e4c83f0f9130166028c0298db5a648d085b4835306a4899882b106e0ecc603845926fa45746da4c07999e18546644c0597b22ffc12c8aac92f331c46218ac104b217946364907a4ae348a059c74b0165232e0de815b1196179422885f11bb25a6448389399aca18546b5490783821f2492b883f8c2a3324577824f107d1f266918af3199e) (ReplayFast.packedGroup 6 0x365c6848c350816355a342c7890eaa342461a8e471aae557c32dc307105647c44d6929c88170c1c8aa4401946e271a1fdce850d41048e0d981b70935002e00594f3001628dc1fd82a70572278409185b4843b0ba417a84148247002c6b7865b146e0fec15382b90d0a532c6dd8d1d043a395c0a48455026219ec20584570eea1ddc0918c76843b28dc0058d6f07f60a9c15c86851a3a087432d8dbb08e611c422b94cb13c21d6439e83af0782296c20083f50b6a057c0988dbd2b322c546dc876711ca215423d837f060201f428780e10a4621da6decb1522f936ee51b800b07f60a9c15c89e10eb236ec39c8e572dea04742da4dbb80161d64ae3867c9b73319c30a8c60962b1d0c3a08d6c8d0b1954b2f8b1487f7002c6b78d1d043a196c2058a372c121a04a6587370b6a04c4342845708e211cc1fd807d00f603842908da9023e18cc63bd58120e635d43588c1122e10fee34086592c1231dc1fd4db7823a5d3a6d9c0db2b8936b62cc87ac9b5328dc0a485209adf196c10e8d138ec217d232dc5ef001608743b08a370816196c15c82a713c257ac689465b8cb6002a693c10507f531dea7983ad019a042c974440b8dce102a445c05700b2081a205c787146e1c64445871a843b178c693800b0eb208742058c3318ed349e0058759043a102c51b86e70f0e49147988da72dd23a64b75958d01c200e472a8183186636bcacc440b8bc6102a1fdc30307f60bf2342c6850ede47d2628cc5106a1240630a860f1b4a1af46f9440b801635bc2d087591b5236b41498db30ede19ec2da8131120218c46d7840b0efd2406a9e874112021af46934db3801636a42d08dad057228dc33e8e570b6a05246894daf8c623e326d6c00b146e16d4689814902b214826d4ca370dce1e1c9228f311d321c6a6d3c4712e2935be3ac800b043b1954b5085a12c12087416f89b49953327c30a8c8298670adc6194c7798ee1ac4af04c7798ee1ad46544d1d856e34726b6cde50c2a385a5dcc6150c322ee25cecb9d0c2e37e26b5cde50c322e9a6b3c617164535960a484828cb728dc34087370cb2196c0a285b49a531dcc2414c3398661dcc7fd4d278d6a349672186151c11347e15c82a70071347651b86810886196432d85ce843b28dc10e4d1385761af483947e7a7b61f9c2c84c51a9da0bf2097c1d7025d30ceac68a37083a0ee415b867f07be19642e74c11947e090c1248b2297fb1ad44f3cbfd18bd22f64f3865911792ad630c8c8293532e0447ac6191af1002e55a800b0f0e23d46288c1119b202b47db8ecb0bc6230c71c8e3b193a354470a87410ca226a488248c38d5a390464f8c331aa637e414d88c299b31aeca7b4c1198a2002c47a8759156a33647db85e3140a58dc3c38ecb0c2a38ac6f18c811a6a304472785a3220a23cc46d8131108253746e692d2940b1ab43c38ecb0c2a37946098d37140a320a66ccab5015a1aec35a8cd38c2a3802628cc512b0523d63c38a370dc223d2628c6ad156a314462f4ccba29a5a8263cc6151a692d4630b8b5098bf317c5dc4c6f8c2a2c1262fc6191bf1314655a8bff8d5a2ff630b91b68dfb16842f04633a95a159c5cd41d584b611340ea86fd23723d522d4c5a90c652f9601b831a85971e3c165871a9737168c248441393c21cf2170c185046906063ae841108260b840c09002972711cc23885889713168c39e4b1d8ee65bda58ac9e11cd516262c3858901c12be623880e095ef1dccb664af580aa0d62578cb4d06ad0ff61dc83fd031204741ee4addab061aec15d4ad594161c622e7c15d0b9d1a7e35186a10ad25c122eec7370bba1a7a12ec25d029a06fa560c14b1d092ad60058ab505be23eca714ab580160b7c3ae8a3729c6272423984710d421a8c32f856909d2594407049d598e21aec64e472d93aa3642212c5a30e5904eeb3b8c9c804f08cc070400b804e002c35d80ac804f178c00586ad0d6e009c09d8e42804f002c35d8027015901b6212806c833f1cec9a38a5a804f17bc005880f2996002c35b9041004e365c30a8d7c804f009c00586b7033e2a5eaf48ca2833f002c35b819f1c36391c6ab8743220a19341d988f311b604c446893650b3238a20cfc00b0d6e2a5c0cf8aad8c2a379a0cfc743220a236c472882d10aa183c8b68457033e0a4ca9e920f02624d946a64a9795ba2c5447981310c1e4d9458e45cf829600e20bccbad0c222e6a0a3c75d05be10a40a3840d0b9d02fe3ae8375017d051e1e081788017002c48185e300163854ac18e3d0d6238e40138c9d220a236c4168d51226604c49b29592804f1d747cb8451077228dc8df8027083a3fec16f8147082210544da950a8017002c4acc6151c09002eac18fb72996002a396d57f2509002e005813b8ec2185489c400b952e2754ac186bd0016256416f8a370276115c239847101c259dc03e872d05260bf41bf80fd020e11ec4288853105a210446e87670c2a1c9c1e5813103fe070448d8d348e5b4f145568237049e0e1456d8ab523e6114c050952e827704ecb3b46218292002209dc6bd0016178c09d421d9dae16d209dc13b043a17240cfd10511c61ea43a1965f05be28dc127952b06fe0bf4037807b033e296c0b092de8b931854581413b85be1af4149813b043b18546f1413b8e864414a9e88db11b2238c472882d22a61ea442a83c9241e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a273cb6f17590d9634384e713aa560c5bb8365215a168c9b2815d0296124474295472c390d963a282d90ed2236441b88db10822ec4b6893bd0c9a5c4c8369155009a22ec13c83650952247a273c2d90ed2236c45089d52b062ddc7e295a9173e2c942738d5487cf532431c8a8685b30f9c16c86b10016202c4d9cd050c2a338a405cb5b2c12334c4058655001628dc4d982a713c200240a48c5e99a734745adc2d907ce1adc0058c7687cf0f9c2f78b5a98c738acac94b5b96b60b6435886b718c6334c51cca3914cb17245904a398e8a1d9c46c8a650c2a378c7018c81147628e46704a658e8a1d9c46c8c9d14ca29a471d8e1519c30ec4908827d009204d609a836a99a7178c1f34c63946e3c3416c86b716b6560a5d6cb210c2e2a7a5b7c16918c62edc5bf860f049e2dbc5d64c638c2e184c6c88e232a7e2dbeb2293648ca72dbc30b8d5082cb113421b825f02c90dae41b816922ba0fc4139836b059a20143ca86530b361fc25adcb5b1a3a202cb0482930caa002c90895990b464d940a482a718bf0f0c62ac7550e792f1e3aa8f6883ab03240ea4b5b85b21ac468e8b7319512ab61db92d085b30f9c2f782d8938b2714019821e8b971dbc3b8835082870adc5a0843307be0f6c0a18d2885b30b640058c1707ce178c2e546919d92355a2e5c2d916b62a5c55686910b962c9c352c61516111a4672386151c19172e3a2876711b220dc1d8816907e20b1413e813122a6236c4168bc705b256e42da95790b961ccc39b86910c9a13243528e4c955b2ab470d4b5b946e3c345ad4bc785b2002c5e38c179b9234225e3ca3716b62d9416c8a9716e709f49088131052616d439b868096cb056c0a082ad8b6a0b041564b418e72586220fcb65178e2d045c2886f16e5054e15a8153083d05e60bc86192cc926ce15c9608901756045ad86b1101626ca5ffc7c52769202e4f3800b2c12202c4ea401b803621842624bcf8c1e2e625d9c56324692d6e16c907296471d0c3a28cee94171d0c3a28cf4940b34246cb861b1aad26ce16c92748553056c154437b94161dea16cc2d906f524d631d925491871d143a08d0c8c8f483caaf8cb489e3114c05184f086f70f9c1bd86471e62161c68783a70bde230a323c3e72ca20dec1f385ef0c8e178c68788c386f634945ad800b0d0a1d9c46d88d9108220dc49a8cd31b3e230c70a8b211d92364249acb5b06f634940058a050c2a31e40b58ce11aee21bc701464780162d6c1f3837b1a4a17bc2f186850f0e28dc678910d074e2a1c12d8063126a063407082370e3a201c2d1856b0b6a18740ac81f12312182caa5803706420b0c1be82c50b2a334c32387df27da2f4a323ccd30c8e1ab470a81691641191e70b8169164516562ca864686f71e1c1bd8bb30dce445c4d94bb396b62ecc5ff95829767560c3568c5e961f32146318c55179e21bc623437b937a0dea2c3c5870e3915763568b0e86f7002c5ad83e706f63324005958313aa56043568bb3182d096e064846f04b615741168806936711544d94d9f9aa21ab46a946858e821a12692c6e7146e511cb0087372be6395a687ca371e1933c621685f299a7002c68286ad1a052b7656e89d4999301fc21b82ca86f75a1421688a3044a0b2c03f807d04cd0b2e1d38303060252941bd82ca996f32cc61dc615195d2ff6642829b2422483c65b4b5b80160f9c5fe89c929c608cc8e849d593aa2d6a1bad4e3139208cc3aa8ae908ea1a8435183752dde197c270911306012b3e1218ace97fb2ff41f34b5b96b618545af4c17aada05ac30a8b3c97fb27242378bfc8bbf10dc2ef4bfd946e0e9c2368b158b121c72487cd770c322dfa342c7430e8a33c21f3c685121e2c541f386b10809243e58a8bfd182e114c4874c1797fa305c37394d7162a5bacb008c3b146e241c477958d00723b946ba840b2d1930ee0058a371992563430880391dca333260bcb1501592ff615d8b15962a1af435a86851a492c563428b15182e1ad435d84532b862ff260bcb150d0a305c37394d72c025bac35a800b146e563401c8ee5187656b46698cd98c2218547124cd3982635e42058d369877573c6824c178d6a1aec3428bfd99a633625d9c7451262359a58ac68517f9243eae180ac908f127c17146858d0a02b44d58846855b0ab44f04847962a1a14005890f015a19543aa88470b462e24a788ee507860a243504901aa8e1f92423c901108d22fe21b88be921f51ec4874b158d0a0aea487c6850159240e4818ba10c222eca481c6190c2637ca3e4ce511a1e30ec6af840b1b3d1a164818997121e1a1435e800b162a1af44878685001637246e686151c1a305c2058d7c8d0b240c68e8dc71206243c35e800b0f121f24aef914b0d091f2648787610f9224026e6c6151a75372630a8ce69b8f243c35e800b086e41cc45fc44d0bce054412f8207117e0802481c90f0d7a1aec4ac89029b8b1bb48864dc39ebe513c75b85011d7936f628d8307012e3caa6b7c6190c263372487ca371a56243a4eac61713a92b76908958093ab186466f490f921e002c3aa878729c62ba434f93a50d45243e56e89d50ec2243a56ec9d5085e5a1489788ae93ab1aec56e967713a92b7656e8d6f0e8a1d84aca813112d651ba6ddd6371c7531e663c8d509adf002c35d8c779a0618546704b6196c218646704b159c8e) (ReplayFast.packedGroup 6 0x56e4aba4135a42204d413e44679c422cbc6d08ec91ac50e0e5e78b96863b062c0c6803301b60c72193c24308ce11fc44b846108be0e0c193932514c258fa548c1311cc92a2e5a987c9178128fe5c2824f177923d651f8c1111e90af62278f25057a05740fe492b899a43620ded2110cda06f21b9c92b2a7e53bc6c840bf86e602fa53cc76f290517763ad85dc9043112c410458581ee161202ec54f00b90f1e2b383c694af29745b249f98f120cfa4aac787290524d608495f6926300d477248af810e3c2243bc5b310ed070e04381c28f8f017c9c7403f807e1f1a446c74b11190b3e27e82ce8d83010436044b58e8a24c2007c211001d0176108805c878f12d48b342bd93f20af200ac7470029058e68980d10ec210f416c876911b620b4457893507fe058cb04829312aa483ca5e416381a222bc689893507fe0b643b488d911b6058c1e38c7714735a0c3268bdd17ae1fc63a18674878f1d8421e8c7708a65b643b488db114219349fd876911b620b446c95b914721d0c3f883af078e3e142d98ecd18a928e666d89ab8c2a33b20b1c0d1115e344c49a8761087a0b642798cc715a633cc683824f0c1e058c50243ff8ec210f416c84f31882311c55d8c4b049e183c62485a30b6a058e825876911c61ea40f0813103ee07c41ff81a11e76406c0b181671eb25b840e6493581a20b643b488db108226ac4cb8b73126a2c3a4d5c9ab01a20b643438a570f9228e252bc27d142704c45024a0b95063572496c2d90ed2236441b9683125a2fea502d3652b59277e4b28fc6935703444d54973955221bc55e49358ec210f416c959926ca04c44b289351fb618544b949ab85b21d8421e959926ca04c44b289351fb61854646897382d22b124aac9972c1243442a0854521c6478c79d493585b231ec6308ac31cca093c63f4135809220dc1d889a1026924b655b8be318463b245f844bb8976193c338492b96fe2a7c1278bb6915f034416c8761087a09a4825876911b620b4457960905265604aaf89d4915f2a8c16c88af11ff560c3e488ff15922d5c1228cc291ff23fc30b8ace91ff2d7c1278a92915f2d24405d56915222d3a3e4c76911b620b4348c64d037905fe86890d909ea438a068c0d102fe0946219844f055e0942319c35906ae0e4419144e18c621f9420ad5470df9104ead68fc518c50e265cd852d01ba4dcc31943658eaa104a0bfc0d1055e05fc216913d073633c41818fa90f8a277a0bfc0d1055e05044cb838d06c903464d5838907721d7420e82df01a210540bf94e30bde1a7a20ac3b9083a1d7416f8411082a08bca718da70d4652d42b4869f2ca2400a228c93d074e5a14219844908a10dd639d85a70b4a295c1ef41478eaa538c5748375028e1a7a1c4c0d107121124216893d074e5a14228d573083f538c2368a190e390ff6b4285e31e6222ba1c4c3fd071203421fec14701a10f5eb6582fa87132724a7182330eaa2ba423a869f0d46142cb7741478f0e24d44e48ae908ea1a8c06596ef09c24a52068c389085e0f5c1c480d11f2e055c0a3826b12a90f5e1c4842f071203441eb8a0b08660b643b188db11ca210442a83fd0be6107a1fec6170c26186450243d78bce0e261eb8b5b07ae0ee43ae841d05be104420a822f01a20e241fe845120e50e263ae83b9083a0b7c208841512ce197c22b82d903060e244958a1320d229e21ebcb3901a2202c50582d90ec6236c46c8841106e0f5c2f9869088273a1420946918d22185c20f43d79016034416c8a0b0ec6236441b88db108222843e483d70d22185c0a0841e8d232c9c70d8d970d2234221ebc293054a0ad41eb93fb15162782405c80b01a223fc83984512d4523fe2d080d105b20a4c3e488ff123f0f4c2da48ffab161924b35480b925a202a1ebc3d70b6915be5c186171b29034648f80d10ade344c51b8147883a055c9ab82a5081a27840a3456f81a20ee4b2d841d05be1d5420a8183146e0e2652b88fe81a32ce4068891f0712275421985f2871302b4343843302ae4d941c443a98c2a36421c4cd750be60b643a2876311ca215446c883711c21e9c46d884116d62ec48aa953308b241b4b89856f01120c2c186847b04160e248ca40d181a2247c689434991ca21541c283a881a3179c0688755085a112495c8789069220fc1d284a1020225ca539c5cf14ae0f8a4b9c93d15820ef42168303079a295a068c0d1125b168491e40d1923e02b416c880b125a007c06280d101a6164c1d6808121c60c0c2bd829314d6593c539492d8b421d544b98bb10c621f947e0892c92e71d542d085eb05b225cc1dd85a10b6a0f342e7497384d21684ac594d311fe192432f82930b9e0f745dd8b6b21563e14825966b060e07b459f48ff8b42562ca6983df0cbe173a405c5a1101654345d6480b8eaa202c5d886310f05202e16c8c5f215a202ca678b6b081611644b9906911fd317e2d08bad975a0f442da4bad8b42562ca69865f0b9e16d25cfc1691ed645725b7c2d9277127162198a751389247e687891e96b710b43ae83b905be11ac2084ac18eaa087c216913d26aa1cf415a8ac0923f247c59cc44913a1087e21684490e76169c2d2821e93a31bb4499c7890ee9247e2f783650eba0ee416f841d082210542f1822f003a062439b814b0b69202e499861713a118e6205906d08b254cc0f38b391b16)) (q (ReplayFast.packedGroup 6 0x56c20a3c3611031046e08d81ed049a2a8ca998146849b04cc08d81872b5907b608d8d950c2a35ea0a3cb710c2e355208dc11b05b21d140f6876311c21e9c0a380d1049a04cc18785e320e60aec4f394c70182294429b857b181d046e08d8147057b0adc15e41ed823626240a3c24d02660b643b0843d028e1d143b188db105a178c2c59581057609a483990e322be412c2bd857503da2e62187cb77049b046c68e824d023604cc18786550ec210f416c87450ec6236c420882d0b6e562c1d794f1030e14c4acc96d121be457c22c906d2a664fbc2fd906e861f093416c87450ec6239442a88db108220b40f081330b6e178c18796d12b320edc22c906d2a66557c8af93ef08f603cc024906f0c1e1fd2164c57b14a109360998d75030f1d5c49885a90fca18c40c38414828f440c46d882d0ec204cc08d843d028e1b9cac6849f05c65ba42f1830f1f9e5b448c09598823704cc12680d10592343cac182d90e8a4ee42f193bd009a440c46d88b32656193445085b7015a0c3c25d8b6b2206236441b88db10821d141db906d22aa0c3445d89a10236167a187c7571b5e5afca5c42c99a1e2dda126c2d9049a0b241878a6505b204cc12682c9061e1d143b188db105a0c7412786152a6634d218ec5a1193a56248af430f8e8a1d8c46d882d11423f140de80ad2d162b0c63f824f2a66314a164c5e30265055631d81548553579427c8eb2849b04cc16c85e30e8a1d8c056824d18c21f246bb424d91b62284b4583a8847b1f2c51641638b121c8a09ac18d270e2594064822323f104ce09981630d0a0b643b188e510aa04d4a79823d13b22b4c6638d0717c6093c307948919fa344430b93650dce35945b1423d826627540b18133026a344c68e83ff0d0a26cc16c876311b620b4adc88d90ca2516433a8c3b2d2d04d609981351a0e18546724135826a04cc4ea423b9ade2a6a09acd0f026a04cc16c823b168a185c625423b84d21d8421e88ff209508e63778f210a6e1c3209ac1331a26058c34282d90ec6236c46c8c77026a28e41ff4135864a04cc0b189b305b2058c342876311b622847e293fb009a04cc459882d026a0a5c1f595b928b20ed461d932b1396337c25e853b0f3a5a1c99288170df20c3a09ac13307fe344a099c1630d0a0b643b188d9106e236c420876102663474a79843d16e63214587813512e63b2462c861518a504d66428abf1792313c0b483071fb60c7485541338266343c09a823905b21cb43e48db8847304d409981630d0a0b643b188db105a367411c8bfb1a1e2ff211cca111b120b643b084530552277c21e8fda826b04cc0b1868505b21d8c46d88410ec208e409a823b1a1e10f454f865111b220dc46d884105b211fc4b98ec918b231ac307818b178a5a4c62b423b9552343c55b4135847204cc68981630d0a114cb6c82a9047a13cc16c876311c61ea447088ab11b622cc45081350ca20b2431c847f04762b1cacb8c9d26ca093c548423ba7f63f14995804d2b324d94098823b04972b1430a8ac2826b1d8c46c81350f9232a2120cde30c2a385211ec2d90ec60b64530865108fe323430a8c7a847304cc0b1868505b21d8c472885511b6210441682391a1e3214496955f141630e211cc13302c61a1416c876311b620b43b0845313be5b6411c82a9087a321416c8fdb02d22cbc59681bd200108e65898e19049e54cc6a241339a26058c16c813304722ddc342876311c222ac233823d0c720f84328826911c61ea447087a711b622cc3b0847f048210f4405904a848305a432884f3056e110cb02813112ca41cc732819d1fc61bbc3869249049e42a211ec2690ec23044825843d056e2aec221423985b204cc3b08269064e2a8c825843d056e110c098856f2a660dac5b841339a26058c34282d90266093412584e7121e1d8c47088ab0c720b2427988e30f5223648a988db116622849fd8fc52656013411e82410ec6238445586390592238c3d4823902624d94a67423d847a2a52273cb790c3235c2125c24d0266344c0b1868505b21d8c47187a908ce139c342876311c222ac31c82c909e6238c3d488d9106e236c45988a127f63f14995804d04960f861f08a9d0c2a2a62233c467174a18545ca424d8ade0c9c551953316e20dac09893651761090630b8ae2847305a4732819d047209042df423d82d22df4b0b8b7b26ca04c4732819d049a08f42df43e18c32185c580424b9d920f8411dc1691cca067411d824b0b7d18e632886f709a21a52233c6190c2e3782164c6510df20b221b5c2d91cca185c59243279752185c70c413382c61a1416c876311b220dc233836b026626a43b188db114222cc47187a911ca2154193876311b220dc46d88410c722a841f0c13126ca2daa193cc211b0e2e9c5888e1f04864feca44832686d71a143b188d906d604d454587c915690dae5d38c91096a2c42099c1630d0a0b643b188db1142236441b84671482113c1578d6b157a2e045738a0d1b364fec7e2804d158204c409983e1075e0daa560ce65048a364a55ec2d902c635ac157844f03fa2aee0988aa1982239946b38aa0956f0b643e48b0e9553307c4378d42953f0b643b188d9106e236c4208a61026a1f244b98ec918b504d65208b2b026a329a549c7871d95298664887c91c3d074e0c5818d024e074a44bd6eb09d911fe46d882d11b2) (q (ReplayFast.packedGroup 6 0xcfe30b8dea843f032c1ed41538dc21b5a0a1c0350dd9048e06d80c9075902963c4833f0246114449e80a5077a01fc3c484490286054c157962c82a71e242248653073658b2091c449085a1e2449e83bd0246396c0a983a72ae6161c5434123885a048c224875507c60abc05282b7127a0ef424c82cb13a1048e21683e3054a0ad449e84490c7610b42f9812282a711243c483e3055e029415b962c824710b41de8449127a0f8c3c480a509320ff495c846f043e048c1ee93650e72054c496863d0ef5054e1d28f4f09b6197c2894123806a10b4224893d056a0adc15782a50f120f4c1b282cb2c59029649e8789089210b4052815304c62714317873526f20f7409180370fd5048e3c481228c5f198c01b8f4f0c5e14940b740a5885a17cc052462fa5723d3c8a4879c89331e2403e82f3125a2a1c24c40a587c60abc2248789085a0ad437b873507ba02943e582b7054a0ff41de893d13b658c431d87550f1221248a4862f1412149454387e72305212689c849b093244bc17987e70a2612bc14347cb885a17cc3e547eba2921e7454347cb8f960f8c224842d056a1bdc39a83dd054a24f4b18863b0f462ed23e5c3e3089210b415a86f70e6a0f7415b82a5127a18ec3d187550e7e0a4c3b188db114205e49bd84828f4714a45cd479d8a4a18ba37bc42d089224f41f182a5056a18ec10f8663123e1cf2228c3bd00fe10b422882ca8ddb14a46054653885a0c0a317c6630dbd125e2d4879d0c5d10c624a8f54885f137c32e93a887c710b41de844910920f8c89d893d0e6a1ce41dd849721ae10bc1d388a305f61fac469442f885a11241f1913b0e6a0eec424893d092e0ef403e8b410e7610bc3c492b908da3d3c250892d03ee4d641ed914908621bb224bc42d060610be216844907c6057421744318e721cd4a9185670dbd10be1d2842d22761ce439a873b109224f41de8a751e9e136c93484b887fb178c1dec42d07790f6e1a783590dca5c3a1dec3db085e0ef417984490dee243a1edc3bd08920f8c0d8890f077a11241f18051020606d404043bd99e227e421683bd07fa0adc2c587a2877b10c41de83db074a24f4216844907c644ec0ae873514ea138c7a743bd885a0f6c1ca83bd07fa125c15b858b0f95125e89d82ff07760b8a1dec93d085a10c4224849709ca194cac583bd077629ca24bc93d07b610b421884490ca6562c1de83bb14e6009424b82e51511125e21683fd0b1658243e543db885a10c4224842f07b60f8c15288ff092d24b6897890f8f12128247fc44907c60ad449e83dd079a29d21edc3db085a0f4c18143db8296057449e842f085a10c422483db17160a9424b43fd87fa10c2475cf7103323bfa3f2c7e51cfd1c8e3708722910f1974ac54819a0aa3aec0cb8fe28def517437b45779bba36c42bb8dca902f3eec73f436d86da23aa405cafb15de15dc57947e59fde140c7f1449786023b6446984968fab1a5405647c98f922c9c2ba8b008f3b148c07046eb8f3a3a5a218c42f086217d224bc6eb092d1f2e2fd80ac8c7729d431d47c98ae615ec58447a38b3e02b2346c7a30d161a3486d47a3a1261a2484e479da12613f484b46f98db21b6c04982768def06c41f1432ba0c63c8c19590868dd7032c06d8266866f0cdcae646c981965c3a34acdc31d011a0e7608ea10d923b1a2cfc59f0d06141c2808ea88d073acc28190d08cbf1e8c25c40a5a312221c05245fb9d9e17eca268eae84e709cc50093b6886310c4a0f46538e72197c330863b8b9e0f7231cd3851bb1186e2b98e108bf7432c7d245bf821216422cfd0e31d5e1414867458982b24d92241ccd91bde183c6fc44438a6e102e1c182c98c2e184c6f54015859200546f043e187c2186459d43e1966e184c60643d5a15a252a1abd38d1d0a39aa160d3252c7e129c2ab922c83df1d640f742bd8d3e538a08dc293066502ae055811b13aa0544156d36503d902ae15680ab2b4d0ab6055811b02a22812128c091011a0d5a0f7c7870efd06f63758482829f19545e34141a6565a1c99283692c1502ae0de814f02360f8416c814114ae055c15e825105820f540558f851e7607bc15694990c2a102c59e42ad96d2102c59b4251823606f40a08157029e1dcc341414f823606f40a08157146e0ab40fe414185b20f840de811b02ae05040a782510ca6102c8ac8c30829f1d143b288db0c9a4d942da8b6b0b2e22ea0a0c2d90e8a0f840de81410886046c0a781bc828305049de45378c32184430a8baa87df03c403941bd837a046cac0836b2b3106f61f081bd0236064429b874505b21d9446d88e510aa21041f786170c32184c30d8d3287df0b6433483ef228914de16c811b03220f840de866903c20fbc29b96d08adf34bc30a8d4087df50843a2876511b620b48af80490762236441b884108161164836915507de045c13a82a10faa04fa29bc2d909cf1d143b288db105a11fe44d915e88cf0c148f741bd85b2046c0de813b05b2046c0de87450eca236c416915f082b04c49b28c62837b1d143b288db105a4ee40de958102a21052221cc790816456a20ac7c926ca56621ffc64d23350f865bb811b02a24d946ba43a98b465acca564141852605021b5c15126c90c9e1228bf6863b1954ac5430f848628fa126c4572c3d04ce0ac81491cad046e08d89d5023604cc0c381edab9e) (ReplayFast.packedGroup 6 0xeae30483f280d300bc034403f8a0a00fa1d1d55b2a450e663c488ed018e1b841d1839907561c64737846f100e18dc3f3491f94e21854521490fa9e24292475d609002b23ac00a440b81d6485a00ad4c3014a1bb44908769002a228c48f840a802b2484376876911c21e9c45588db1166530c3f5890f2b4e41cc00a85ef057524864058455814a3fe422a95c28647015419147eb8fd6102c3f58536923f236c45988e10f4e243ead38239847241ca00ac01513cd240e2cc8a6c91ff1b5c919878291e3097c25048eb8d0228dc099c737026616d2469c02102b200aa451c41d26c9202ea65816c889306d422447dfaa4e5d3c20745218c623e3a0b6d4c301561e3429081ed0dda029429094c302da1f7c2c480ab089a32dc3b488db105a2104899813124a20704405861519ca4b4c5ed480b9a0e4b4c5f048098c2a32ca3efcc450f9318546254521a986148437680a50e8a56641d8876511b656b441696092b72516424147c1acea56ca290c16d0b12530c0558931127a14823d5c1870be91e8e30a8c588f431134499477f8272518a3b8c10306b11c1e3ab84da8df72cf430c8c0e8df315d4afa8c70883b0b741c442c988ae4a720b6c41d0df20b240b6838285931be40b682c8883b1be40b68536847308e45dc416d82da10749b246f9a98602aa191c3fd2396032c19146eda9860b6236ec6950a2602b236dce571ed119262398af88c470324aec46138eb21064915877e8693198c1a492be8b9f49748f383108b634db436d452da24e4baa26ec6fb24a1136e9ee8914889f1e24236961e88671d141db87aa885f1374217441d8f124dcca55841c885b3ccc16c441d88de1e02206cee1278d0f8e383832e85c3597c01c42a981c2055423982e082ff436486882a902fd055e4a9815687c3031404040a59a1e02921efc4910a5a584406e93730c0d055e3c3815710790f6626d8e5287a30f4401c438d8af623c2052d63101490c4e0aa877a856f213c3bd42b59e0a3d7400242af8a363f92152c79f0e3108ee73184ff1cb907f68c9877c82f311d43be40a5814a56120aecbc50efd029668780a481a318dcb5740a581a20e3405280ab02f21b94510844f055e05741fe83170b9e1e8c18286ec82f30344157844f03f9055e95b877a82971f2440540d181a230cc06880a5056e02aa0a1cf751ee503460a1814b01a2054e370920d1dc5052e11d815302ae0ad44c187eb0016052c14981792b4e188c241415782a608ec1dc82b502ae0f6416b87592416260c005814b2ac60b94309896d07c1052e15a823b02a60ee49ab81571306052c20e87592416002cad396d106260f820abc1530476055c9ab82a5081a28dc00443d98eb227748a6893e87a316c421643758df2024413b880900710ad60a1878713760dd415282b526e20f64004437587be050a0a9c0a50156050c1f182a507a204a442483750e62054c292970d278e452406d863d100d0f8e0a180a501560f7e4dd86e1047624841ef92e102ba052c37c827722161b5c21986e1137605740a582770dae1be43c380a50f46252429385cf0c6e0c6474c80e10e3e041417c43758dc21e1c1ba88490e3e1cc4b64970c86eb21243cf83e286931e1c489852b100e0374901414382860ee411d83490eba0b7c068865d0e7a259c0ab917706ea1dcc36e43d5849e1f7a1ddc09b0f421f021a4c1430eb208ec4c1800b07720eec1a48293054a0ad4309864900160f52309c5a317124d94aa8849086930eec11d81430772260c9ab814b02ae10747fd80a50ee21d640058903299e0f841a48768883b1d643f58b891736277416b9550877710741dd8293028608ec4c1800b11460f561ea8945129e184c52f48a38286002c20e83bb05260ad4152823b13061d641dc864993c21cf4324966b02f110761dd829302861d6411d898300160ee45c486492cd6560a1ddc14304760ee49ab8ffb02ba052c0ab87730776024437c43bb8eb209dc39e896705ae27820e6c64b0d2d019e3aa865d0d4219743aa910b00ce1b643ed95c68287343c2218d0f0286055c9b24143814a02ac0e685a3028642b43aa865d17120eec2e79364839b02940e6423b814a1074055823b07a21f9e37088490e625c3436b84338dc21e1c06387192d9200dc3cf43d1937602944a486370c6a3a64063423b9a1e107405280ab086608ec0e687550cba2e241e8936483cf52e43188fd9090d073605587eb16ee560c34287670bee1b1c472885511b220dc46d884120e627543f3953320da079c0e647e7a9321f9a3f5c5e30fa108ee05586a92b061fac11d94ce8fd71d04241423b87c2240c5b587eb047504a63c3875712aa04a2424c787025304a43bd4817876e11649f747eb88b259520e6c7452a660edc8aa845920da5c4c9f796550416045c0e687ef06211f9e5f38d332c822b5a3efc24316791f2e1738ae08f3b18546b843ad875a1e741278bbe8f3b2bb41d68b868def07d48e546ed96ee27548aa8b6a846b08d43c982fc8cbf596471846538fbe0654730436586ca2a9a31dc8eb102e39c2317cfd10e3115de4c89172856f0adca6144db9ac20c1c61e44b9a5ca44a4b1744998c1216c430344519c8a185470542cf8b6e0b3a224d26f0372081a0a9c66302a510b629484b887fb521c1a843e38e62054a1eed0f50aed0eb612282431b310d96594824915d9)))) (q (q (ReplayFast.packedGroup 6 0x816103876d0409234eb4d951a919f032c95d482389de13b4066882290130d7c40448bfa70a1dea458d41f0be9203e5fc963318610f5eb6083d68fbf1d6423587df1f1d202650094748feb47b41e746918e661a423e4c1372b091f06019802105851eae849855921311e9617283548cfb04cc33e438d971a0e345de476d844223e22ffcef3069d11ce3c38759107a08fc3bd935108e63bf42b385ff0c791d4e3a9876d0ede3ca2121c24317491e8eabe82c28bbf1d742ef477f8c2e4a22002c0051eea0cb47bc47238052288a0c7c185044e063c9b04719986e2ae41228b428e0f1dbc3b984a085470efc15142d79c1e3922148c3bf05ae449c9ee82908df7570472546918e6e1cec49f43d1a6ca05640a4827707a11a163ac883d0dc22e4c254417d853605f230dc57520b10f761ee8e4b0c3637721fed3dd07f90a8e15190a68ccf18d4070462180b20b0a2efd571023a589a2e3c3170499165e048808d06a915ae16f89b51f9e296c2b58ef28b2b028c469456b830655c229bc091231d016e05182b100f6056402d41578e661cdc0ab44a98f0e1c6223fc82d108211fa1d5c2a3056218847794119814a0462126d6930755046608c824d08960b6437287a0849b046416c844b1336046435b8a970d6e0934ab68c16849b09340b543138cde54b20eac7570625071e31a8ff68233046422581d5038e1e84372876911b620b425487450a6e15ac899924f02624d94ad7456b8ed2236c41686911a7114de699924f1bf512a641684a9195d096e226843711e1071e0ea811904b6112c3d086e50ed2236c41685370e8a0ec42b58615038e44cc9278a12838f236441b88e10f4e236c45988a10f1219a46aa8fc52d1623dc0568d530bc617bc3aa81c71d6235022b5c7450ad6493c30a8e468ad718546ab4537905a2024254d133055b04c4156447fa2662c6c48d41d58ed2236c08c867303aa20b45f3913307db04c49b287c083ab1da446d81190ce607543b488db0ce620b430a847f2b65093630a8c3483ab18545f041198ed2236c450844b0f4207541cd86e5190a19349fd8fc5049a31143a2804d05261e8437283251326236441b88db0f12113462983b71176165c25485b502a22b0c29b849d08ae10cc1f68119258514de0988237014e39941a7870718f5093612d876911b6228422587a103aa1b9464286692d1602b42f785e30f921da446d88a11f8a236441b88e10f4e22cc3c48a9711ee1e8c30a8ac5191a327c1268d8a83ab112c12d853718fe311445f8ac3190e1e843b488d9106e1e24629959903aa29e40c68c7b1b16115c2b581690e8a1e24226849d046e1e0430e85951f9a1c247f845378ed21f2422588d9106e454c3d088bf0f460edc3a295990c2a075453c8ac5031a32346c5816908ae14dc1f8456b9f06125a29bcac50f4229e464681690e8a1e243c0877d0c3a1d542e68f27193d12d630a8c7c84b7112c33483a70a6e161c12d9651107d096e2c387a104b611344ed8a930f1e272424e85c72c4608dc34288070e3a168c30e856b0b6a04c405381f102b20ea401b8321058600642ca84b517a514de334844b089a2a4c4ed893d12d61d8405687ab0a6e0e9c3c7844d29c6107c38e908d01fe188c7aa820702922b2a29bc1ed0e8a1d8c46d88a12b3219cc29b968b18260fac5f34537987e45fc60a415782ae5c32273cb4d129912ee5a38307166512d68f48bea8897029409b829315b905f60be93fa826f04dc475958287071e1c3914323864618ca19fc2df0ccd04de052844b026e002cac0913512960d4419f83828897029409b800b2b0244d429b8351913624221a4c65d1cd508e61a4970c826f112c4078239026e029405586c72b025a0c4ea8b772d021d141a842398896203c09b80a52b02185430c89d516ee5a043a2829d28c244d422c934b0f4a08e4219444b826e02ac370844b146e12d43568ee3173912d64ea8745026e2ddc0529581089602ac36396812d060d463b288db11b221041a88837200229f489a444b826e02ac37080a52b02185430c89d516ee28dc22586ad1dc62ee2225c7450d8e5a0c3b288db11b2210441b8b6d2e260fac4584351905a19b433a95b911a20ec4657423981e61fd209ec6e10e3504de47595830f121bec225813700d60b6209bc9670df604dc493861713aa139c1c141378df60e6c493878911d608e4343896706a22e6466f874528c612d43b1813d026e505c46d88d90bbe31cc4508841106e02b422b84bb2bfa34cc467929c86a31bec4b3892713aa139c29b42398df6112c493878912ce0d444a9823916022e643bf8cde92a710dc4a942398ed2236c47088b30f4e08e403595a693074d946a343518df6249c37483508df71bec16c86b7073241ca4b9c3a7299624f457b841f2cb91bee4b3897312ce1da446d86730df525ce30a897292a70e6c4a9830305f61f1457546cb91b6238445987a70d9525ce4b99683181d25ce30b9683166d259e052958092a7112c1cd86e52a99253e1d38fb886a30e6c22594fd17fe0d4224bc3a5072a24f407040318062125a1c1c537070501a601180689297183c8d243c78e6e0f1a34dc0a50d3525163a58b9e83030f040c04877829221da499c0a52091107e20f89c884bb007c12e434d869a3e4a496c0a5250916b627b85ac924303d488a467782b236a21f9c29b0ced) (ReplayFast.packedGroup 6 0x1614490887f10fa40943de889d017247fc080821b211e401c74b8fb3007604945038652817b03f407c83008003000405e8f2301fa14e205ed099000202f474b81030a73422c205c363213902f605e810b212e153c50780e30816422c08390250a723ddc0cc81eb23f639f2205ca0f081622043d98f588a73042c84b854f141e038c00687b9110a2842006c06f141e032473e819111aa176401440018216425c84c854f141e000479180f901fa03ec845800d1d2e017c812810b212e153c50780e310fa14e48ff819111aa401c2ec8a1e8a73017c440887d0f66003c00180728817283c085800d212d000608590972132153c50780e3010a00047d980610436227450940018216425c84c854f141e038c06680cb018a000481281012f063a5c845803b00ea1ee4442800dae7e426a000c0850216425c84c854f141e032c31385b7143a215c007805f0002003474b81032116288484a85390816147c192832d06521b1c831932d210d288602f8e9700fa449250eca0f0216425c0718a1390fa28462c08a078a864242313d0990422021408590970a9e283c0718a11113a189c43e85f70b0214e45034a11941e017c74b807d0bb22872507c10b212e426c2809090940f446484a49b7a12e424c4a0c4fb213524668038fb3035a224a3ddc1ad1f651c8627f909a8ddb141484d410b82165b72362c19111aa06642ea8db71eed135e74b90251cfa064446a81991eee00a42db85d909ae424a329c09b03c24f422fdc0291eed171ea408f7686a7409474b88d503320d4c7bb455b8f0a1d346ec92b70ef9112614d841688831e1cb8a91790e35105e19789191039101e0059682872b0dfc8b7844085db52fc322950e81471b94229835924a6028c2e342d185261bb2122c245154904160828592851f296c20b4265a4764c3212ec0ed234d094e253853d0e421eec04d40278ac6009a107c3e502d2068e0c884f30346208c2768fd1006a062c3f241a383223fac13281a3141e416c7c481991d7d059637489b680d300cc034414d98ce328c1c28bd28287322430a8ca4800b194c002814280ff022495e406d873601b4226844880db059421b83a700da13cc2fd8563239d01b61d283a700da158c2c840798e0a4e24344973310d6046444786c480db01e4036825f086e0e9c744904700fe10148258705209901e6036843700f205347558165928205920a6c079074e01fc2028437029a15a4a518233128236aa0a6d0d521b21c1486d407980f201b421b819103c20e9c23b84ab04a63a3c0a6886910d61fe48cc828f232e083c106825d1d4d094e264825305da0bcc34690772136281c87442539d6a1a24759414d84660e9c21b8079095601b40c881e108ee3a3c434886b0ff24664129828f232e083412e814d1cf1097603f840504ba06b47ee428f9d5e439417682f3212e4fdc83a425383220f9412991971d5e4394176855b212d094e1f280bd041a0b44129807f05da101484e909704bb1c1450842539cf2101c74b416584be10dc226839b074a0e542b4825d1b5505362ea814c80f301b45098437074e3ab486e807f080a437c38290e080db288403c806f0baa01b40a6d2ad02c901e6037825f086e0e6c1d281bf029a01e407680e501e246e478a407984be10dc03781bf1442284c0c881e100f21ebc3d888630f7a094c147808f03ea36ac51c8569208a28fc9d19046947f3c4c255812b1e2d0a3e129819100f21ec43de87af1426097c0f0839b072a290c8168a5714be0a3c51f4a5f9ffa4e8c77d428f9472017c109931f06d20a3c81b93a31e1d295e12f84372089290e12f843700de06fc0a6839b074a46e2129c19100f21ed43fc843703c211dc1298ef104163e440c880790f6a1fe40f084771de21ec43de87af10c6097c21b806f037e2884509808f03ea36ac2b48fd514863be477a84ab02563bda521c03b013614e47eb4a3f9f3e4e8c7754a39a0ba3c6401d93a120c1288e3828582944301bc12f8437089a0e6c1d2839501ba0976119822d0462126c12e91b90861284e12f8437089a0e6c1d280930ace36ac119822d09363cbc2184a11835a3f6a26bd2af09ae434c3499090941b1d5ca914a0b860e2816a90913291530c1c454913294030acc47549f99b4618546da49e7852623aa4efc65d1e5a4494a8849d98cd202b24eac8eb01590f8600f83e0857f0afc155803893971cc439c96e72dc927169e4871a933b3ccca8f9611100d19664ce94470cb2195caa58512933b551c32b9446832f065c9ad475d80ca022c2a991d8861f0d7ca3a4245947e09141878d96856f1d343c282b682a71d740a982d88ebb054c4d4875d12bd24a6b40892892bf054c4d482df0d4202943348737138a5be47b392b30b6a04c44ce96831212257a4e2c73713673b342da49a9823202aa152c787054a23b2478c6e70cf90a9637082a48fcf23c427b85051d1912a614080a505850dee3c389bb0dc223b406384a90216157c3f389a92e1a1cc41bd883c9353295431b89488fbb1f7427440a985b21d9202bc057015203fc9ca92d90b2126862a1911d0811262606580c908e923a62a5853511d122e627a88b881ef03dc938918c92a7215c28e494b8fae218c2e085592c0e523a26ec04100e64d6c076902a86970d2c26e493f844a089ca7448f793c62c32478d04f09fe3a2a3b6d69b2409)) (q (ReplayFast.packedGroup 6 0x340808f2305e6418c2a1801710ba4b9c252805c802f150c07587bf110202f494d400d9e46422c17d8543001a150c02380eb110221fc42e87bd013a0c941949087095219a4263400f832200040078e97002e3ecc0c98f77005a01442c790932122425c25284f5014a03d4073900702163c8c0f280ce8217005c7d9819103263ddc0078e9700a20004848858f212e00b484984a509ea029407a80e7200e045c043854d041a018400dd09b000246e400d909b21160bec38580f7067a09c200dc2f327a6418c843804d0cde09d400d40e7823e057c0f081f51e46033e2a188b6802f426c0c88017143e16dcb5f800f1d2e000400594051126033c84990910f56425c27b92af0a2221ac9e1888f20c619bc34686c2819f287c2db94051126424c848909909ee22548eb888111ce0076382909c802f003c74b81910002005c848801d0042020427985110a1e425c84d9093094a01bc047c84f0016424c84e868d27121c1494f406f8002007401080810a1e424c28890970a9a03d42799091200e3ddc0f182372132190c0858f231cb21f1200ed091200e3ddc08981e30416021c9159099003a13cc288850f212e426c84987ab01ea190c032810b1e46178c0c4818b299608bc847911b2356422c843833903de048a00ed22b21323ddc00090910096401c0f1823727864d9c0408f2303fe00940738253212a426c831922b212219bc00e81890316449406e86912126527427b94c3171d007602585b70bb2424c3d584a509ee11a49574017801e3a5c0c8800100a2047404080170bc65d3a00bd099023a06440078e9700a200040528081026205842f1818b0bda426c288800b033a425c3f1864313ba20b49a78ca4801f08dc0c8806f033223547bb811d001e426400e80170bb24b540c48a1f0bbe03748038a0909de424484a850b0bfa3b4c84b4017803a01bc11b800f213206647bb88d5023a03b40c89093011e401c0e78017295a424478e8041094a02940af82dd00aa3c8c0f28253116e150c84a879f212d005e11781e101b6033c84c8211023a03b400b89dd0315005e0378f1d2122423c80387ab2126047402f85b70ba2176c1478f2300aa005c1f4970e839f01bc11b800f0f56424c0cc8f7711aa04740768191031216dc8488f1d00824c54957409984a64252047c06f046e003c3d5801d213208440cc8f7711aa04740768191000208a437b8f232ebe287c2e885b72d7e08a4849811d00de00ec04c9095011e10fc84884ad0a7a50fa047c5b70ebe023c84981cf00b222f449690911e3a0c9490d92ae8133287c2e896bf0ebe08a4047811d214a3b5c04c81cfa5c2076204cc085143e16dc114805f000210fc84892af10ca475c3de91d925360d6c7379096803b01bc11b800f213208440cc8f7711aa0474076805f0322000439d87350e720a347918085007610241f28403077e0ee48479091087e126484987ab003a073c803808f03be4c0c1148a1f260a07840188e6f0b6e026476b9097065648020e7d099042203b40f281ce803b036c1ad801d23b216dc8eb92ae839f423c01d909900be0d4c04c908706ce073a04cc08506360c9484e809906de476a24cc5d9143e401c0f28253212a1a84504443fa12200ec03784f31e3a140c2ec9125212e4a6450f909505ba401c0f0825288130a34791806f046e003c0cc8f7711aa04740c8896525aa16dc84987ab1e3a0d4e848828f894a497c269428d80de08dc0079099042206647bb88d5023a03b402f819100020154147822f0452401c1a9896525aa46c43d590930b6e021c8478055011a078400b828d0072128c20484d323ae47641b093d52115102600084f32c521baa00bd093210e46acbae801723ae3c7426943538452401c043822f211e036c02a808d2132084408e83e5077e0ee452d818502be128c0f0849906a6421c1b3843f039e34fc2fe9095095e424c3d58f1d27c1073e21f80870c4a073a1a9d53106350a3e02a808d0e721cd400788d503220d4c00e8403051e16dc2ec908f2112128c84987ab200e021c78e84d323ae4764137c36f2139049e09385d902ed042e2a196572535041e1378628820717dc28e405d8a1e424a006c5c321390006085909701c6003484980011e460174081908b2122150c84d870b01fb22e444091d70d1a102204dc9d9098501760008f23001a424c74b805d0216425c2a68a0f01c6026c7ac40f98b6e225204dc03b0f621ee43de8885013602f630b858080bb000402e8f228003000450780f901f63a5c812800f2472042c84b800d01fa422c3d788712136427434686fe801f40943628e96801b003405e8f22801b426c8488a0f0216425c0718543001e422c08381031d2e003426bd09d01731544511400da04a220443f87b30f7a00342e3400fa122042c84b85432136283c1bf870b0172143c74b800f0203154484e40b98e3a1012007ca0f0216425c071909b1eb21c2c9cd40018002042c84b90990c86409408081070601000684c8001212602f40078f2280bb042c5039096801f427405c908b02063a5c083902500ca283c08590970192003c26b88e7110221f43d9826f1cfa01740c888d5033216dc2fd44d78216425c2a78a0f01c61bd44d09090801f409410880850216425c2a78a0f01c6032400791d90f5e475c26b40b9810a019408590970a9e283c07183630e12) (q (ReplayFast.packedGroup 6 0x6e0dc800100ee3c8c02780810a1e424c2a69091094a019484d84f3005a3ddc3019007010e044c00d8217042642640478fb282570004027802d1eee4244025800d2362180c0f092dd200d033e848800d01d61ebc9ad8e970372033a075c5b72122218c3eb88952126174c0c59098819f16dc03b8f23212200b47bb800d009e4d9c279850f21260194252854d0c06401c0438113019e006c7d982170baa426203bc02d28ae00b47bb8077200e07a407c812b017306e428880b90be901de848802d1eee00340928fb302221f0c84c80772f3e424c3d5948f0b821f8443692af09ee426a03bc1251f661f0c84c821b005a3ddc0888061010a4244025800d0002425c07581a50a9e424c2b291251efe13cc287835b231601da0d2c4f50a9a0666a4785c10fc221b49574125824a05da0cbd3d900e503e684b802d1eee010c0069091243e4a6c74b87bf23ae1f4c09f802d1eee04440898fb3200e06b4a028a1f01f2424a0c5c02d1eee00342db85d928563eca0c4c68d213504ae0168f77200e07a474b800d0002424490f90971da2424c78e84a51cfa426c3d78863025642720c0c78b128505860009295211a0b1a0a3c02d1eee5c2c3ec87bd0a7e5202093c55f0002051c0938e96828f424c03887af10c6424484d87ff213901c601680711eed049e288858c824716dc2e0811d143e3eca08ec5c10f75042e0168f77001a08c4113822d1f66409480381e310cd02fe05f8300820707843e240f7a6b6490c47440e5814a057a03bce97001a01da06bc56903a208b484a81030c79033e8e9889480bb06d4b81403f96062c2c3568b04805b017401f9097013200fc84b9091005a003406785e7036a3a5c020935b0f62216c06b84c12126129c8929094819f00fc84b9091005a003400097031d2e01049ad87b110b62764263402d800213d42819093005a3a5a02ec05d212200fc84b800d0bde178c2a08afc80bb00fc84b800d0b6e01742f785ed01322c2c3a1876711b620b400685ed0bde2c2c84881312136029416c800b15863ccc5668313160502662a0909080bb424401f9097001a000402e9093005a449474b90950a0601049ad8535094e026202ed091007e425c00084f5094a01740a881a5036606d48e58fb3204a3a5c7918041032e150c04cd4310f610176006800115de17d40a585431e4601548e58ca1237100fe000803f252a162c2c6908d212642642c78f1d1e6227e42e08dd91f6606942fa403fa122017484a84a7001a163c2f785ed1d2e426c01f9063019e3ccc04c40cfa12a003416c8b0b166214f428d8f23163e4d0431a80568133426c84a88ed15c244e4180853d256a3c8a02ed091001a00042af858d0b22163c2858e972136424c252803f20c60174aa5894d018e0e641a1837a80bb163c74b800d212200042af858d2136142c84984a5007e418c2c886590bda17bc2d9805d05b2091a02ec4b7006e0294b8695130f4500ee588855d162d003e49a878f24f9003602e8f23019e3a5c0069097001e40940c880010076099c90c822321323ecc04c84f30a16424c3d590910b820a3a04cc00f204a00040c8800d212e00ecb628266807707840079025001a425c02e8f23019e3a5c07b81f103f2401c848942d007613cc2858f592136424c3d784a510c64e2484e403b80ba3c8c0678e970076039400690970002447c2c990990abe026207bc00f204a033c74b8f77032a3ecc111800d212e1afc02e8f230322424405e84f30a163d6484d830121261ebc51b8dab094a218c346854909a9033e0069097032214442c780bda8de02e62bb858a80bb003c812805d03ee3ddc0fd800d212e000405c8e97007a3b6c84980bd0b1a162c2af8715212a427484d908b0d123b7a05ec0b9017a4ad417f40bd801a425c007902500ba07dc7bb80b91d2e3b6c8499091094a426c2798191032a3ecc35f80cf0f5607cc803803d010e044c84580ef0f8e1a3498b40b9801a425c0c894b080bb003c81281910002099c3e28e97001e409411180b91f65003605e805d21260194006800f204a0644000826704d208241108227044a11dc8039099211e021c07b880324e60c940a3908a81ef003c8128001032202f413382231f66003474b80b9832a02e205ec05d212600340079025032200040fb8f77017a3a5c0ca8fb3044609b484884a5044600f4167819101cf532c0c640cf8baa1f7c42740bd832201748498065001a003c81281f71eee033c05e8fb32122129402781f3200e084c043936709e61534089801a819f0034027800f204a0174067937f0919033e84d902521261534032908b03e6401c04381fb03ee1c2c0678489211e08541b080f6819f0d2c17d40bd801e28ac812405d801a064402e850f26cd0176006800f204a017405cc0a71eed017674b90910a0603c40079025032206547d985d902ee287c01a9007213601749668a092132425484e85fd0a6a1474b3d80b880bb064400790251d2e06547d982230bb20634848812702ee00d402e800d011a000426f8181013b28bc180405d831a1a4428184ed271602b2006d091001a014e280909a801b3c8c0068e970a86011c080831f27ce1ec43de861725350036791800d00a601448318f77213619bc2a1804700ba2174263405d801e40940c887bf253607840f48257200d005e0bb8fb2801b426c0c880010102) (ReplayFast.packedGroup 6 0x200ec00100be424400d8e970002005c84a800d0ac215a484b90990a064d6c07b89f90f5e187c4a9401b803a425c000801b204a005c006850f03724d9c848828700a62bba00ec01b204a00b4a2b80b88003006c812802d003a000402781a70a2202f2027ce971e3600b47bb803d009e005c84a9093001a5052000c04f2126005c84a802d1eee003484b89b7095a21b43dc80011d2e00f41f740018002078407c8f23003640944db8017212a013c84984ad10ca467c09540018036409400e8223000206ac133404f8b6e006c812801d044606ac0c6801b204a00043ef826c803b005c84a90930956154c00d902500023ecc02b801d0b6e170484c82270372486413681e100de013c9b3912309e6532c84b909b00f24272037c01b204a00b479180b901f1007600b909521263ecc00e806f0956154c0c484d880df00b47bb8111002e4254255855300364094006886510d221cc895851f02e6523c76a935d0d8e0f9484c9007211e3c048d0938109121de426d40579f66424c00b9095005a3ddc0068e97007a015c78e806f0959015e74b801d1f66424c2db85c121321c840168f77007a005c84a90930956154c0068057212e03c403987af0f72218c42b88851d1e147c2c186ef2139015e00d90252126005c84a91210bee426c734887523ae1a34747401d805a3ddc7d98111002e425484985530036409400680010132425c848853d1e46023400e8f1d033242642b18a190b22015cad2406f90d221b489587b9015e5ae200ec01b233a409200dd091003a01dc791801b212e190c00b90950aaa0844006853501ee3a5c02980f50b02220c3fc810304a9007600d8211002e42540168f77001a4244025801d00de13cc288850b1d2e424c07680730f661d72037c02d1eee4244025801b002e4254006806f200e044c0f185fd00cb019409f406fad8a00b47ce40658fda120200ec0651d2e007428880010b6e01bc8499299004a02040d681611f6501be00d861d005a048c2e0811d00dd01960589091002e425400d8555001a01c42858065212501c600e85b7005a424400d80712126591c94c4071801a02c400b90950aaa1324032c18926110076058802d1eee42440258017212a003400e8fb300ca3a5c038807f21263c740cb407f8bb21bb44fc4071805a3ddc848804b002e425400d8555001a13cc03987af10c64abc285909280cb019484383692139019600e8fb30816422c1ad9091002e42540168f77012242741b7908f045e230484994b31e4614f484d948126361ffa00ec0bb002e425484884a7005a3ddc025801b0422022c00681112e161e6c00e8e97028e3c8c29c804f05e6418c13a807e803b44ac3da80708037426400d909300ca00744a09096803b007484c406580ca426203fd3d3210d01de0168f7703d603e200ec001003901960008065003b158c00e858c80cb005c84a801b2126154c255801d212201dc43f87b100fe135403282370116003484b84dd01ea108474b808f244a082c1068918811f1bd484e407f803a005c84a801b212612ac4328077805a3ddc0258017212a000403b908d212d01de42d85350135007600b90950036424c2a9800d212200742888e97213603b43469308803b006c8488017212a425c29a80f52126426c00e80fc8037005c84a808b005a3ddc00685d32122012c253801b212e03d42a5853500ee13cc2878e9721364d6ca2287af0f7219bc3f48857110a418c28f80d724121b1c803908b066e044c10581cb24621f1c184908680ef174c2b4805f89d212c401685b48037174c2b4850b2321005e0168f77002e409402f8f2303d6006c07c405f802e4094848802d1eee0034000801b212e03d402f80dd0a92159c84c80770422190c12a81e103c61f148d890071d2e00849ad81db0f5e17dc083405f8036425c00b9025212200b47bb807f00be16dc2e985d521263ecc2a684f5255e44b4b85405f80fe006c84b8017204a00b47bb805f011e424c88c9125214617dc28790070b723a5a047c08f1d2e49bc3e2807f002e00b40e8841a811f006c84b8017204a1914006801b212e42449ad87b50ff21534032807f002e409407a8093005a3ddc000810b01c20d6c04781d1200d023e043820b03c6097203fc017204a006c84b80f5005a3ddc00690990422190ca4b8077a12200343fb87f30f6603ac9ad8e9700ee424c287912480ef1fcc075805f001a42443fb87b326b63a5c8eb9099002e40940168895024604744a5806f80de3eca02fd09109e613d489290928037005c812802d024e4d9488c4017805a3ddc848804b002e157c76d9205212613cc288909b213a1ffc74b800d2765005e8488093001a000484b801b1d2e017c078935b0f5e005c849856500ee03841698f7f044a4264803908f0a9e09bc8ff4077800200340499097019e006c00b90930aca282403b8fb321223a5c9ad87b301b6425c74b80f100be000404e908f04320c040808a552eba421a03bc1ab0446063405f8716802f0034848801b1d2e4d6c3d980f100be033c03b8f230002005c7d9817703560494111818d0042401c043807f042e085484c908f08e20b4a03fc54d23b2427403f8363210e4f4c84540178a9a033c00b800d2122006c74b935b0f5e1f5c3d980f100be0004a47909903a20b4c803835b010e084c8ec4017805a3ddc0878111002d))))) (q (q (q (ReplayFast.packedGroup 6 0x5605e8d59002a32cc0528c591a66184413e81311305007600a8cb3014a31643a282d90eca236c416954f02d900563ac80a518b200542f68d59017e035c6a880eb11b61a9c41683cb076a0ebc395801d002a02d42f68d59014a3164005968317d60e7c14e829301d6236c45988a113de27d409b84f102ca34cc30886711a8e12f429d85a326ca178c0a093dd0292355425c83d0803b029462c8015016a17b46ac80bf01ae354400580eb11b61a9c149801c81d7029462c800b2d062fac05a89f52aaa271c6a940d7802a02d42f68d590016029462c947b2c0a354c14987410fe902fe09880be816b02d46ac80bd8bda005205acd572996346400580bd014a316405a8d511f6223aa05ac0150bc602f40528c591eb60a7414b8d33001602fc89a815115b25b442d1814902b2005427989ef13e627d46a08743299a45f446d88e111c6239439583af076a22843d387a910aa19c41ab9147097a15046a987970f8e1c34389819d03421bcc0b380b4817f4d94b6840bd81ea34ca00ac0bd1ab2033c00a8cb3014a2dcc62c4015819e56ec05e8d590016033c6918d53017e355c37380151a82225c26690d9085217d200ac0cf1aa602fc6ab80bd1ab2002c3a0876311b620b400a8293014a31641e78d330dce5bacac696e91e66179c56c86110272351c5428b6c817f02f46ac800b0e82033c6918d3311d615d4159896f17d6532c1c28d18817b033c69180bf01ae559c215876f0ea6179444b8d53017a24ac6a040d7817e033c6ab8d231966035c77485f1132e346456c8beb1a66162c1c285750bca3504a0f8169056e441c7e540d7817e355c2f280ea817f02fc067c0d71ab2033c21585f10bca22c2067c0d71ab2029462c8d5101e2033a06bcd231aa2029407b91351a6631646a886bb097e5a0c8008beb1aa61da446d8a931142355c7b6968b0aea1c946aa8509099216ea067c5f115b2035c05e85ed0bca033a06bc0d7017e35446a985e50bda348c35780cf9a82354c6598d23099a033a05fc5e5017e035a05ecd531aae450c35980bd1ab103de62c8d2319661aec699946301eb04c4308898281e332cca0f85ed1a4603d407882930f96248c6aa40f589e61d3c35c8d570bca3ba4a7189c90fb61a7a078c5f11dd213cc56c8cb31a320adc2f28d41014a05a462c8faf0b7a0a6c5b68beb152634cc2c58d570aea3fba075ccb30bda348c6a08d53099a1acc06780d78be22b62067c19102d2068c86c88231fa2167a05fcd410bda348c0c889f50dce1e2cab596eb196605a45468d530c5e133405296e92b1a316401c80bf105624bc5b6954f1a6655ac3c586e726621dd46aa893108a6351cb5d8135055d02fe6a08cb302d21d2c41b9153128a173422b861d29d102f62f68d22817702ec5188bc081771abc3598bc28173347c47540b783e608f2058cec51d7e3a947638e671d423a6c8f28559010a1e6204dd05b20aa13e474840998bda37d2047c139177d00ee2f785ed048e17bc047803b0d4a0262047c08f0016026c225409d852604da04dc08f05b21b84216800b0bde026c8048153060a2b4456d9155016e2b9204dc08f05b202642f7809d01362a4c1bd409d811e17bc04c86ad18dd023e2f7808f2c0a0a4ca2380a504962224098947e811f17bc04785c90131026ea6b85c8811f02642f7808f08961da446d8615014a2a4c1258673155d023e04d80990bde023c05281530496185458283eb15ad023e3b488db114204dc14993fb011d026e4dd8684813317bc2f18b0d160202743088b1926ca32ac56c403b8bc617bc01d8b0d0e86441446d88d901322c94a0b80a50ca2092c2f7867515b102662f7803b1e662c84a0b80a504960fac56c403b8bc617b42f78099013602c479980a50076236c41694330496483cb408ada80771da4882803a81630a4c05885ef11d61722058c5ef013631bc2f780a504960fac2f780af8c2a2b5a04dc0a50eaa026432e86a1058a026c3a180af0ec6236441b85ef0162115c3be87890c2a0b7c5668adf2e262b5a058c0af0bde092c3aa80990cba1a84162809b0e861d8c46c88372bfa0b7c30a8acc815f026c04c85ef00161adc2168ad1014a2b84a7d824b058a132488288db11b220b441b95fd08ae121c30e95b90f59026e2f185ef2ba502662f185ef2ba60b642f787430ec6236c47088d9105a210445988ab0f4e026430a809b014a092c307870d0e1e15c42bf863f015e4cf44888b052baa57b479086510e52168c1ae85151cd21a5c305887510f22b5c0e091fd0f9a0ecc48d8465061e0f22057c5ef160d0276052824a813717bc04c8615160e1bbc58240998c2a0b643a1876311b602642f782d90ec6236c46c8b03160e1934052824b0cea2b5a04cc82d0bde582414980a50496483c56b408f8c2a2c1a03fca93026d01e6266820e80ef1b844e2823e80e7287c44992fc80e30e9c57b934c80af0e9c02b406f8cd6057202fc9652c42074a02bcee3083e1c1a029d3672e0607fa016c44f0059013e5b78c84807b015408f81f502bd00b632a86e3047e4f1c33f401d92be04da00dcec927e221ba00bd6bf178a5884303400d87ce2832000c01d09e6006c74b8001002e4254006850b212e426c84880f126b614d43dc888509ad007600d8e9721221bb40279099003a00b47bb801b1d2e00f4000800d0e02062a027c01d0ba6) (ReplayFast.packedGroup 6 0xce41018431025623e20d4c0a701420aa20d3c0071bea1da446d882d079656620d2c0590e7205ba0c7c293031e37d20d1c05928ae056422185e303ce1f420d0d6992d3a57420c1c3c1035e5a748c24145a6ce1dc40404059a8ae3fcc3318665110e02943af8183028a178c2f385e50736198c3328b4d033201640ac8269026e065c32b839f000e162c1ee905e833300e4aed815e828b2d342d09247028a0fa40ac81a283072d342f1806b03061ddc44386e52a0e06842d84183814a221c7f981490306272c0cc41a19fe61b540a48b9b088506663af85a10bce2d340d181990342541a0d1c6e5248e0b7476b8af502bd068639c81a10e3a1d7c2ea841926be0b9c306924083432d349238f330bca179c2f1875f000e02b43c1811d0baa1064b7a82ef05b6490436e80ff02a906662e98782832f0eb41b2401d809e483c00e418f80160636444959883173ed41aa4189a26600520bfcc090d5e30f20bbc93f142d05ce0b98a8f15560924559417387aa0c9c59a416d8f161ba4aa44167897e059c2f685e5199e1abc35c8d051a12277c68396971ced059e2f68ccf02ce19e425f8cde82cf229c41a920f0029059630a80f482c30ec4917915e816f02dc0f981a882bb114c035414f814a10f20a6c00b0ec9051e3a28141a2a22374aaf82d10ec902be0578014827300ec2fa41358d7212fc30d409b8fce026a05bc221016d04ae112818e824f114c2ca410381ba040a084c109211904961098f6e824708ac9c9411d89e605fa089c6ab2429043e34e869a820f1ccc47f410381be2eca080c00b0ed103e630a801480ef01dca6140f5812a329402780f901e903de02780f501ee329407cc0f902323274159880a81ef03dc64280f50c56013a07bc0f701f3532c02740f7809e03d407b8c9d01f232944cb8a2908ce327a07cc0f501ee3274027839b14520acc21340f7809e046465280958e9a0252075c58b1fdd02567ab804f8202327c07a8997009e03e46518c9d01ee013c64e80f9194631fc2f68c710df2162c25f90ee809f040464f8095190a03e465180f5194a0b64055804f02050256ac080f50202327c08180f50dca443c08380950f0a31fc63884bf01f2328c35c86f901ea114c65280eb297e1c941bf868f2775025663f810718e212fc07c8ca30d721be407a86e50202327c04a810f194a4c2c3b4851511b621ec2a3410f81ea1b943c2910e820f17b463380f5134a1b940808c9f194a499c9858305002a455462595990b46162429483488207265c64e40f98202327c4d280f91a56327207cc107194a040407c8c9e8203040407a8103194a1ac416c88c71945040e08080f529e63274357964c8203040c0808ca3020f204407a4103994a1d040808ca301ea2a4c0818c9d0c9644dc09b41039ff203d2080c101020631c407a864b18fe45fc48588a50dde56044708c8508a601ac3c28ff51949040e2f68ca501ea0404aaa920711b60a4c63f8137242a566464293650b121b94909814906e9040664e94f301eb03d4652964d020e006e08080f5194a1d343c288c901ea32943c284f302061d3445f8c9f191a1334125801b19461acc62586f102d2083c7e9410b8de23f4a083c0f50be2329200dc0f5194a4aa400d4103803603d465292a901ea329400d915708ae1e147fb865d0e9e3ba44eb95112c2a319c0a68c4b0992174c1258c8d02d211ec446885281ef1ae4b26401b8202323407a8ca501ee3ba46338c8517a658d44eb824b1896006c00a410181ea179465240f781ea329464f81030ea23d5c63389d701ee328c64286ef0ca22f4c62581010029040e64f80f5194a03dc6518c8d020610ac21d8c4b049605a4078964c820703d4a0f8ca481ef03dc00a4101a49a18b207bcc8501ea32945e9956b189650ecb1a8c670496006c2f28c8c81eb560407a8c9f17a6040464e90012aaa236c45980f7190a005418393250a7631fa07bc0f5193e040464e955511ca215446d88411142481c07e8c6717a6269408180151506312c34280f68207327c64e955511c21e9c80086ad194643f42a08c7e820303d464f874117a6269408086e311d61e841498c6711e2328c35880d98eca236c40d80d921ed040607a8c9f0e822f4c64282d90eca0054472830710aa47bc65194d70dce319c22080aa81fb532c08c40f798e245fc63f40f581ea327407b89a9134a270407a8c9d01ee04646338c7f13521b1c625874517a61a1c4cf89a31946053435b965512de2d7422f84610ada15e4b8040f7a08203dc07a8c9d01f3054cac040f79946002c07a8c9d009e321207acf3301ee328c5e98c8505b203d400a830711d60a4ca658c6721ee545440e40f5ab021d544d288eb01ea24c415382b90786053a07bc9a51a5503d65e98015015611344d48c9d190a0c1c07a8c9f23de570c65140f599262f4c00a89a9193a0b64642830711d65b0485582e7282644fcb3790b481e31acc26681a2809f31fc02789d70dde327c32686c718fe2694652958101d6566449885a30b123b7417040eb98e251e47b1404f8c9a242c63880eb194a013c3a185e31919013e32686c70eca1b2c02740eb8c9a242cb2640d7847e4d4418282c91339012e14d864d07660c1c90795011cee20c4415804b103e22b48f894d1065e1b34368929d01d207a429e836f0aae08548ee40bfa9e2263205ec9ad2d8d)) (q (ReplayFast.packedGroup 6 0xb6485b8f3b215625b41ae838b17de30fc4138825061a47f43de82cd00020ba4053d07722d6078409b409191320f5a039c24b226602ba02ac18901e901464ac8e3c801b2d3400686e500aa179c3d0805100e6081419c947f0db101ce0398b4d00aa179c00686e50f42576c00780310eae02942d08159029200f40cc8ed7062e2bc2039cb4d00aa179c00686e50f42003c01880a50b424d1c039814924260662039c5e70eae01ca028cb4d00aa179c00686e50f42576c00780310eae16840289347242600e40a48073aba25a64492878280a3003437280550f42179c0078031014a2d342d085b502b2052401e80510331015600785e3001a179402a84e7012201cc3ab80a50b42179c7d085b48123195c32e80070bce053c134904b0896065a039c00d001e029401180210786221c3f54055a8060032018c0a5017d00362f2800f00aa02ac3c494830886003c02a80ab0bce061c039800f00aa02ac3c485e90bce061c3d08347001a56d4018400d935202ac130800d011b29ac30a8a3c801b00340554073873614dc01882610019015600795850bce061c6fa40318f12168403185b5029200c44108a8701be0752028d22906b100c6b6b89788057024436c400f8bc6532c046875f001e53cc018802b00a22d349f183ab05ea4b943ea808d1526162a028c02b011a179c01894f3001e1d7c5a696d92d360eac97282f500a900ae02885e7006253cc00780590ebe16847f9852d096616d401581b12d36015690287d48057023401894f30b421d7c00785e7224e01640288ff32aa216d429684b3199617945a685b700e60154005800708a21ba405385a912fa422401540a78cbe1abcb794073a6ce08741748203082201ccb5e408d80a2179ca79800f00b216847f980a5109616d202ad04b1d66436486f80d321a1014601882b10b42003c9c6875f0062449c2f394f30bca2d342da813100a23b5c89480c50b1a039452e808d2bb501462d0800f271a016408f814900a100c62f385e30b4200c42da40518752110a018d4f30bca00c43748055014e0144003858b015a04741778694814f029c028c0310dd253cc2d0858b00aa1dbc3af8b4d175e1b74028808126ce0e741ed40a780621ba42c594f3015a01640078ff30ebe0154052884b02b2332c3b78b4d0b423f3c1a686130d2a11c417b83da80ab00c43b793a4806301645a6803100460152018d4f3001e01643af85a11fe602dc0188289067d00c605b8031169a094401c81490bca1f22018c0db00621d7c0078ff3016e2d340a294f30bca0f942d083250cc24f74275936d25b62bc40668549014e1bdc79880ad000e1f947f68123021a20640a590ee82473a8474d86830b9d0436281908320be427c1b690f281b700c43af800f08322d3494786fc816f003c7f98031169a1d7c25986fd0eea02dc3bb8418816f003c018875f1fe612cc37e803700b2029405b82dc81a703b436040b7969a0b6c128863301420552018c0b700b21d7c5a685a100620c8a05bd4f300b205642ec8b4d028a04ac049c58b0db9015602a86328063008c1fe400f8e72299c2f285e30bce003c049945702b20efc1e08b4d27c600e406981230062032c04082db06020fd41fc80db00b21d7c270918504060cf41be4031801e024ca2b8159077e0f045a693e30072034c09180591f6a00c406480a104060d548c286e91202162c08682f50ad602b4003811c8063024c06985a100b2003ca2b813102b20ee45a693e3077e00c401e83c100720204549858b0552138c36e4031877e0f041dc8b4d27c600e401881231f6a0ebc101835503061ba405b4123969a0bc4172834507220e7410180310246077c20740d3a8ae024c0ac83bf0782003c5a693e3007201643af85a10256057c1c8839d0062034a0afc15f26ce087c040415f82be0bf2095c6e9073e051462840d381261684a2b8159077e0f041dc800f169a4f8c01c81310b16034c9b3803d025602b20afc3f7060504ae2cf869507f20fdc1fa85d309c608d2069c3b9075e2d341018183016f13940d3409387720164451844280570e7c78f8354801f003c02c80250b4216d40ac83df0885003ea6585e72a06003c015875f0ef500ae1df80932996179c1348b4d2d360f0439c8059044e28b431891df0056450443b4093969a02440af8a29169a034c0af89870b7e17941dc85a10b6a04c4046c987012602341cd84230a6e0a1c1498a47149e28f47ad8994801f1dbc5a6800f14b6165c24a815e801f1dbc89885e7001e1dbc02c8b4d04d202dc09581f70316036c0c282251f6a1e94207412b8bce09a4007876f00b22d342d09647034204ac301818b84da23e4065818a816f0efc2f382690ede01645a685a1016d003e3b783c1077e01645a685a10926057c01c85e7001e09a405bc633014e02dcb2381a082bf5b64135400f89260fe43b780590ebe2d342d085e704d2003c0af96470bc2068417882270c060d54364826c82bf4bd49f483f50e721d7c2d591410f05003e2f385e305ea0fe43af85a1095e178400782b30db901660528059077e0f04a2b81310346069404980390a5217940c785a1034601641e080a528ae0efc0d28093007212bc2f3815f0dca443c29481830a4a1ce43af8b4d0db20c540d583f90bc206a419c8a4b040506a63728b4d035106ae5a681ab035306a41ac41ab969a) (q (ReplayFast.packedGroup 6 0x11dc0558083014e34ac04a938b11d6169c2d28293057e02a406689768153005c16c802d011602140448a6f12b625d4a9d9518812b005c05b88db1082029416c808701120ebc05388eb05265464223898480631b8c054402d814a264c00b809501b6046407280fd021a036c00b8a0100621d1401689fd29aa0504421402d81ca025400b876505b21ac40168a408063005c0438089006226e2086c0952996039404a8017023226f407ed10313a5039604a80db002e04640728a690c2a28ea072c017140203944b4861512e1039607e80a501c903f646d881b0112021419982931082535400b811911d627da072c0170232236c40d80850112269c08d88eb002d036ea658094806b535401a40d3990a53544fd40cd802e021404480cc819f0294053d4db134d025604a80a6819b279c1994031806223aa04ac8db1082029404a40b7802e0b643b440a7802e440c3b4800b137d02564c594d513c9005e00b861729be005e00b80b7128d00c61499500802f025400b8030806b005430a89e8806337648ab8035019e00c431895f08063029c0188035019a033c11995ef0e9a18f44be83c7010e022439e80d307ea402a069c089010e40643ed90051dda290450486932021033e01a8031014e03341e38089010e40641198b912bde1d3404185e50c7a14a4067873d268e46e452d8988819f021c044865d1482282480886891fd903363a6915724663bf2053c0350bca07446ec4035806a455c05381f504563e72053d157006200d43c2874d0106021c0458089202607f48a48efd06f2008c01980371bb2156c8dc8f650b46188a01ad157010a022c0448f2b115e033c9c040319bb2029c2298031045a089c1014031819a1d340538087010a034c2b3852f122618f401a90a5006206bc78183f522ad034e3a688af2726468439e81c5010a022c0448f2b01be15a44e68f4b1e8629043448f48819f10ac79b40cd814e114c2f285a30e9a1e1403584db172248840e8877a814f114c043808b0112033405287850eea328403583411326404c7a895ef202a537480781310a82029a066c78503e607d4229815d19421dd41a085ed019a16d49b285a50a6103362c5808b011240d48598645146a29dc2ba8a24817f41b44bf40a7817e27a200bc0a7002d02fe9a994d4802f005c52c8611146902de30b86151275025604a8a7e802f005c053d43b012b1854526401794fe53843a680a5012a1e2422694cb0eea273c2f285a30be217b45298017123a28940b480a712e202dc37189db14d2109453b858b146a0a6c2ba8fac816f02242f584391f85029e2f68a250bd2328451a8a6914ee12fc35c8fe2814719b433a4091807e1d8408c89a90146112c00680908147028c00f8119135200fc3638669014e2fdc5f08c030e8a1aec25f87652002236c46c8841106e29f406740a78c2a028e00f811913521b1c0518bdb181e05ac3a2876511b6236442088370e8a2fd45f391552e2641b4a9988170622082c08b881523661dfa051c44b0ec200fc08c800d1352024622996d92bd601c62d385a30b4a484c0938038807f01c408c85e3007e32fc4d4844b0ec2575c46c88370bde053c2f98db901221854661801515c65a5c1f5816907e231b46c94091823200fc22587610bde053c2f98db91352178caeb88d9106e01c465f8cbd1a2a2b7c1d883eb02d20fc46368d7880e304642f1803f00bf1e746c1403f8bc6017c2b7805f007e178c4d5803f08b2185402f803f0bc626a42258119003e1d8460e86e50bde053c2f980f507d6385c30881531c26386c2d186b724ce034499b90c680bf00fc02f861500e201f422581190ec217bc0a785f301ea0faca0b407d82d2205a038c743089604643b085ef029e17cc92680f5055a45f202fc0f9007f112c2f18119003e1d8401f86ad012201c46578be70bde114c0a7805f00f901c6aaa88d9106e236c356864b0e8226a4363844b03c2007c03880a507d63112038c84108b243ec8369713117610cc18885990fde049201fc5e3007e01c4048cde119b634bc2f7845920d22bf2038c03f13521b1c00f87430eca236c46c8841106e01c45ed8a7d17cd01c6225803f0bc604643b084530bde053c02f8071195e01f66358ad680e3046422589a908a65b6437280a5003e00fc3a1876511b220dc46d88410d8e29f40f68c4519c616242d188f30eaa499c9ee8131001100fe2f1844b0cd21d8435b85ef00e200fc0a98d3b19ce37f412c8b08807f34dc6718df904b200fa038cde502a6379a017c0a3062a028431b8666803f03f4017801f2d060b64192800b06f61adc30a956d19cd00be07e80a5064a00bc16c86b706f62a5a017c01f014a1da446d88e111ca228442087a710aa259c30a802f2cd22a5c0a995dd18a6320c2d1937b1506410c622824b20d2015e22b9714805f03f40528db8803f029407a801f080e046200fc0a501ea007cb41800b0d6e55b4684401f864a007c1bd80aa803f029420380f480030e64b88800128f6015c017801f127a0b0c4a7405780ae000600094cb059500061d3800100fa161c41f95730a222c72000d711012250ec1d3847703224d9c00080a728ba01c2053c19126ce5c44048943b074e11dcb0280a705b205fc4c083d90d5e34b41838dda814f42dc79d90ab12da0e2c41287bd20ee029c61e947d181212fc868400188a2) (ReplayFast.packedGroup 6 0x1152043c6e70f42033c04385a326ca1244a8f8388819f26f49a8951f0f0e245c23982a5047e4d444ce938106f24adca5640cd801658aa05bc0b72935000e00188588187000c2d640bf800646a205ec003018502de00187948153000c3c840a7a4b60052045ce6d037e091a044d5f52d2100fead18c968037179401f801b28760e5cab5808929d202a423a4089806213cc01f801b00fe18e43a6917305ee3c1c66b869480ff060417594e311f6022a00dc089014a01fc018963518fa185400d407f806201fc35780bd011200fca0f96352ad6029c14d85e5016d029e044803100fe1abc01f92a92ad6029c615892317bd029e018807f0d5e00fcab5864b014e337430a816680ff02f40528c97007e01fc05e956b19f502f605e80bf007d01fe05e803f076201fc05fd4e30e3a1794448407f807e4aa404480311c6630a414d807f1ced02f60549156816f2ac45ef8079183502a61198dd8814f0a6c49b955e814714cca714095845608b4a74408b8e9a0af2044c03f02da00c427996c5001a1e143a688910ef5020e846950880ff12fc6f7403f8be200fc037cb190c2a2bfa01fc089283e10e42f2842b007e016401886b90f0a1d3403f8e131b0233ac1d8806f032a1df422b937c80ff00c421580590d7201bc0b481ec80df00c40c887850e9a01bc279837101d500fe215819100b200c435c84f3087200fc9b3817705ea0bdc17785e50de201fc041808b02d233dc1278cc081173ebc7de8ef71f9a09cc34380f081073e8c78b9021205e40fc0b4880880ff179401884f31c2636042bd824f0b16417a01fc439032200c402c86b909e617943788e7f00fe05a4709803f1b0101fe0c884f319ee330401fc57b049e3b0c4698e90806300c401f807f1c6e17b4202407f806200fc03f8099015901fe041807f11e2110a03fc5ed14c500fe02c803f00fe021ea6b844280ff532c08c8056807f016404180a52b325b4401f807f052623ac02b407f807e483c415883523e2239403f838f1c461d9406b82d880ff483c41591f1007e0ecc03f80d71c5501fe16c9518807f35d401f80a5010e315cb41968117d20a4c03f408781120ecc04887591b4e021c4dd883d0472115c5c98305072a0e0a043c03f01125a0cb408293026e2a4c043403f801600fa044c0a52b31020e2478da480f7326461696831c5d0166ade8e28806300c402c8a010062016402b96d1015a00fc35b807b01060e3c3b288db11b20fac71290411c4e02163268674810701ec04180ad010a1adcb40829d052600fc3b48d730c2a236c17683eb114222cc1bf84830b96410418295af0582104a042c6b72d020a4c09b87690c2a236c46c800d114205746ef84130e86028a041ca0100ae249c08c405980b202646e040318062016403d8083011202146178e311a9e363c14d83b3070a243420b94351a0238d482084508113016403d8083010a022406a80568113309c5f4808907d61aa461440898d6e021e6158c0d0c9a18541c7924a810b02144758098810b0a4c0428c2f1a9e363c1c284171e6638d2042c293010e02145f44087810e3ccc68b838505b20bb400a408785260216907883511ca10b43b4408380b201ec6e080ad180235a4690838501060a4c4868417199a36fc00580d905da0e3a041c05913aa3702018c07b00b2020c6e08d2109160ecc0568789089a36944758293079220d430a88e50eea0e3c01840838106026447582931e6610b4a10808701120214a658bde8113532c6584087a99633f2042c8eb05260a9c21694211e660c8418390b1241e42ac4188423103e557466e408380ae532c08c8d01076230bc14d87892ac250d4415845123e21d540418e35017a353a041cae129f6442c217407b814a059463e4077896a013a02cc5ed1b4a17b424740579c4618546f6404b8af6093c46640358bea01ec004402d8f120e4c1d080e10c6e1e0200bc789089e071c070401387c622a2008c0030095001e6428c8916aa326c62e8dbd17a9000e00b800311b6040400b802d000e26e400188db0e8a1d94428808b002211ec22b801313fa1e1c4e48077148255544fb4013802e00b400389b90006236c3a28765011611dc35b86b113ee29044cb80668023022c016801706fe031c4fe83850d6e257413d89f6800f000c46d88390116005c016808900221d14b898fbf0eca0b141bf8007014a031c57089b10d622902003c089002e00b400880872a020a4c87d8843028e000c46d87450eca3efc1bf88392e260b1404584770ec2031c5708933000d004600b8087011202944bf95010526024447589d280070294420802d010e004400180bf1309000e00880031082005ca6a91031371004602b80031082005c0a687430022535400689ea8023022c02c89988007029402b80351082022c01680170106021c044898520da111c4bf83af0eb2000c067865711d6524439e82ab13c1000e0438089108200b4222906d088e1c9c395803512fe005c005808b22122284338800d13320c9447088ab002600440019041053e29043fd8801235a2184a578699099a05942604057806a210440d802d010e021404480a512b62614537906d088a26c402b897e806b210401a408b923e022c00b82d92656545445a408b812a290405b88db11662104052808b0112034c32886d0812b02dc46d88b31082206c0528017005a)))) (q (q (ReplayFast.packedGroup 6 0x1ec6fa80ad00ee02ac08088db114202940188c85192a5a2c63e407b80ee01ec6f886151c4d01ee6318df50086003401880ad00ee02ac08088db11422364326968b1bbe1d0c33a8d30808701dc03d809d008602c46158df5015a02ac08088db11420b64613864d00623db460640b19bea02b4055810111ca215447087a705b203546c696691c45010e04e83c500f601dc6fa80ad0156040446d882d016200c402180b9241e2fa2021c09f1bea02b4055810111b620b490788e10f4e0b640f08713019a15d42be8be9105a206c19a83cf00860eea05cc385017102c64f38df4813b37d4058829311d637d4052809c816301ec6fa80ad00ee02ac08088db103602946328c8517a2241462b407b80f6029464c407b9bea01dc16c83c500f6279c0568df500ee02ac08088db105a031203bc059016202b40528076816337d407580e72d0600c4279809f01c602c422986e504a20034093809105462784af540eb9e66318a073c0e71be9038e6fa80e301cf1af401840e38526038c6fa8f3328425a0467c810111b620b49078d4881c70a4c05680a518ca3ccc64a8df518fa00c409a84bf070a4eec5e88743001a322a062d20f1a9902e60568c65241e345a058d643184902b600b8df4814333e40728cfe813f46f419d409d97a2007c64a408f826e0a4cac196812b01021e1f2844a80e703bc132978c80db01b4a1d807300da02b43c285e9057501ce03689d7057602b4039806d014a58d4acd809d120e0edc043896317962fcc22c808f105e093c6014087814a0274483893900da02b40728405070a3ccc043409d80e601b45ec8c43138632ec0568b5901ca101465683851e66335420b808f852604cc33f407380e624e4047876f00da559c603408f8ee602b43b7943d11ae01b405687732b6e10143718385120e021ea2f88ee80e750ec036c0ad18ea01b408088db105a01cc4759181120d01ce052880c80db01b40208c7480db3ccc056406b87ca05a4085406381ea4a7400a404797da357c1c28d1a805f114c929802f02e9010600b80aa806b023c07a4017806a280400b8443008200d447582a70572011c235950d014a1e844f0867b0b6a0484b4f4047a57201060208035002e23ac206823e80830b6401a8017014a264447581310526063201ad4cb0232005c631402d8202236c416809d241d00a690792111969005e44d8017005a18c401480a529960464591876711b620b402a954116a1005e3c490ad299600b431a801704c22a1c08c80290c6200d416c8b230ec6236c416877d0e6616d4098954100e9005e02090ad299600b431886370c6a125c3b0878900c611b400b8b150be9005e00b8035089a00a44e84017805a18c401a8029014a113402090ad2996046431b80e70c6a125c3c4801700c612842368779150e028441081c10c02075cb8883db05b22c8c3b188db105a59e4098807308ae236441b88b310820a4c44582e705ea0fec07888190a7604346404017889a1e24a3280a5215a00b431b8261002e18c401a80292996046459182d90ec6236c459882d0b464d9409892f500aa182c30a85151c0a380c7908e00808300b43c4803d80da096a01ac44d006a1e240354035805a18d401e844d0c6e18c40148789107e010412f90ad01c236ac3be87330e621dd401a80170da628241be82d507a100d63b080a50c161b7c97a837706321e8c01a82fc80831134031849b13fe36aa01ec02d089a18c40148789014a03140658261074a018c235811916461e843bc86e50ece236c416803d25da18040eb8f530dbe09dc04f8159040d00f60e8820102625504b3b8054805b02947c78119005200b401e8047010e09840648609089a1e247fb88c31b56018c22b8c79295a07043b388db108211fc0204087808e18243c48a870f01011e293933f13d900b623e8087008e00a47c7811905b2548c399873f0eaa1d8c46d9583116621043c4860907461814b88851501d6246c22b8f83005a537497a8062810f3e3c08c802900eb029409d404780521e2401e8dc500523e3c08c94e3118600a47c783a30382029408c82d90f121e0422b876318f2236c420891b008339d4626403d9f1e0464ac1802991d64d943b080fd1e66046c01485f50a42061a014c0fd0b46046c06885e3005200ec2798149089a1e3479996c1085a55fc04390ad0cd2029415394cb1a3e011c1e184a305e20bd41738c050db6047405c84850ef2038c40c9341295a551c01e80b100821edc03a411d8f123e0caf385bf25ea4eb4289411b81fa3ccc052841c81fb17bc3c6808711d60dac1498f3305b210dc07e410daabe483c65740fd8b1602943b490e311b6036c0534047a15a1e2450086690ec211dc07e910d1cbe1624a6588eb23721b8c0c396c1085a24c42fa8d1f09e6128c85590d11e76011c262885f10c220a43dc838b1eb242dc1798eb281fb280405288eb1e6610b4034936505260c843b490ab0262236c4168055079e185c25d8c848173108c47e8a870c6a5a4c21b846f002e11b422b81190ec21e2405281d524d64d042fa8139038214542918527162a0b643b488db11b221044598837017203c6075891b189a362c64740eb9abe356c7908d5c81cb204406740db905a483cac040d98f0e1c6c3be8ad50ef5035e31b81ee80f316dc03c40d381ea392461b84170029033e51b808711e2) (q (ReplayFast.packedGroup 6 0x24001807100a2013c00b807500161ac403e861500ce380203ec003001201c402885ef00ea002c63c80771642340c03e85e31c2901d60018c7922b6318c2d1876911b62384472882d0f4e2154ac4807480ef005c001872c80eb005c052800322660154b348c6880e3013c00b837a80df000c03a404f801201342f7806f0006456c63c8dbb060e01c402885a3002e02ac02782d90c2a1d640688da71aee2c0c2f5804b1c9e093c0708e99207203ec00c40718006456c001801701560404472885511c21e9c16c806f0c2a59a46bb406f802e02ac08088db105a0294043404f80060232004ca37014a005c79980ab020223843d388db105a56ec47582b9054e0a4c2168d250012007409883cf0c2a2a5c6428ca91b7203045e6404d8006318a017c9bb01b100b606d9134803f192406b80e08007000c00f85a300dd00ae39b86e5005601c200fc0910202236c41680a5000616d4098861500a9000e00b802d0d6e000c33480a5011d000e048802d0d6e040446d88a1010a1cec1d783b9005e1d8400f800d125222cc02785f700ee32144c78c7b0c9a3f143a188d1009a166c2ce95eb09e6000c16040778202236c4169174809f00bc04283b9003e003401687030036183c00d810111b256b402780b5013e3782017c085077200b4381802f0036183c02780b507d641046fc402f803e114cb6c808507721ce439d810111b620b4450802d01a202748208793005e0a4ca728076813b149c0b740858202236c416801f08a60214b6c809d00e202943ac873d0cc619942da904302b205240cc409d9a7237ec052860f190a028400d40858202236c450801f08a6003401686b70c9a4fec7e28293009a05ecb6c810111b623843d388b30ec21d6405480852b32013c2d180492bd60274641408591b2236c3f88084815323843d388db11665b442fb85a3009257ac69b809d89e629449648f20810b236c4168d2f1bc244cc307813100ad01264d9873c805b012400f80a5002e31846be8a93005a3452024c049003e34ec00a8a93219101260588049005b00b42254049803e021405883b3015e00340f08a93148a291c6f38dfd01221d0c882917b23ee2364472804905260a5c42a90411c12192c773809d0b36045400d80a9005e1f3c1bf9603027d021605883b308ee02bc00f800d01560404a8c88db11b20a4c09b8a931bce38343a180848163007c05280f5152e185c5498b4a815f002c04840779a6e483c641404f8c1e013a00fc01f00ed02b61c085c4814f193c93f8a6c813f193404ec743120501de03b80910202236c41680a5013a185404f801b179a028644d9132813f183c04ec0910202236c41680a507da0152043c89b00a901de00f96ce80cb01940b9807680f7381c30a8e3e80f3003c12086c7014a01e46408e071bee34d416c890902624d9471540798d8e1c0c0528615016a03dc71f83b305b21d0c20a917a80df184400d406580f2019428084f51e8e420419690c080cb019403784fb1e820cb483e407980f201ec27b90bb20f60cb479f407ba186420c1968f4c80f33d1485f832d20fd01de03b905720be13dc828407780ee415427d904e80ef140427a905a80df41e41968f3c80d702ec0364065a17a13ec85c40618e9a0294ab387dc808f1d2c46f404196ea0052001c2750005004e32691331062207c1d9829b00263a1a01fc03f1e66010201fc091002e1d84052803f198a31a43a283b1008e36142f3917d026251ba023c017007e33146c88087008e2b940a880598c1e015e9b2801a808f16dc3b08cd0807f31dc00b876101561b1c03680870e8a078401f8c7908b2011c3b39155102e54cc46d88d911ca01841068841106e215473a971308f6045c1af8279062203cc4098815135e470c8d981250bea06440b880bd099636b2023c00d0bce203c9d5403f802e021c3b080ab00ae179c01f81572bd500fe3a28017014a1d9c472885511b62104416806d008e1164541803f0c8e2a5a023c06d064a029c02395651abd015e3a280a50ece236c472884110aa015c1259211150602ba02bc745002e1d9c055806d1a260c9409488e10f4e015c6fb8e3d0aea583a02bc8e510aa1854b208e04809755f44964043810e2d8201fc6bd2bfd006e01f801b1ae900fea1d803e8037006c2f8803e80631acc036401b8036015c0188c0d007e1e142f4809e8063006c01f80570f0a027c30a85e91849006e037803f0036010c018805919f202841c290c519f61acc0258cf680b3016402bc03f0036015a02cc06f007e039402c8385218a00c401f85e500ca01ac71282591a9501ae279874d0f0a22fc35984cd00f201aa032cd6d1c261acc025404393ae00fe04f80431a4a318c0188df5007e1ad43a080a50eca236c450917f18fa00fc0188df50e821ad43b288db114245fc04f804315265a0c606403f813e010c6fa8a93014a00c401f86bb02a630a4b418c96807f00fc04f80431bea2a4c69280a5015a32546c68cf9184e38b408089c911b6239422b882d1082215423d90a11a9100fe021809f1bea349405683e5015626ec032803f138238b201fc065013e010c6fa8a93014a00c435d8153007e508464b40659bea0f9401886b50122027c0218df5015a1d145498d25014a078464a8d8d184e35241d9942108b210cc8bd8299239a4ce40c9811100c9010e6fa80431402) (ReplayFast.packedGroup 6 0x1b8cb758f64801f00140988009001e179c06085e3014a1d7c2d0802d0b1602bc05d86150112013402a80150bd620c418390af103e15145374001814a17942f180a928ae05642d08a370002005c76682df136a39aa000c00f0006515c09885e701820004016801f0c2a0134a3580f4805b021403e802d00e201dc1279505070a012e00280ba8003179c06080030ebe003c2d085e3084600042c580af219e012c00f80d120e902d6057858b1e7102ce3aa80b881631d6452d873c80430084013801a8157192c042958700f9028e3c2877c813f0dcc0148244813700142c540998c2a01e2047c7370d41005e05c8017000501b627a806c810713ec036408189f201b203fc4fd00d901ce281806c80cb141c036404f89fe01b2023c50100d900de27b806c80671414036402f8af601b2015c4cd00d900a635c806c8037182c00d40278a52006a012c6370035008e31a801a804316bc00d4001814a000200fc4bf00d90016002956b01561e1c0028759215a007c052877d01b21ba437384250042349c38e4021800a1d64856801f0192393c74c401f8eb2393c6d3801e800f01742da4005800e17940148027000e1d343c380050efa24fc465877a800b001c3a69173000e455c00392a9005217c44c480050e9a17b431c806d004e1e1c01582f707c20bd49b380810046008401289150bfe5af4029808300c900ae0038029131200142f6863901ca020c36e4029a876001a013c0070bda001c3a68e4f004e455ca8680290e3a020c7ab8988805327c49ce4027908a001e003802700121b8406b802900561cc4017402bae1a00acb6480c680571b8436b85272e1a25544dd878705020c640158807020e18dc74c8163009d00aeb86831900661b8436b802b0ef248cc7a9402ba95a25244cd93d08053035c01380090dc21e1c09488490e625c3436b8029005600dc3cf89130a561c7c40380dd273900ae18d91491b66201a014d4a71dc22f943cf4027814a02f406b802701ae033c0018073000a02e4381802b199225ac03686af0162000c0be809f013200a2015c0d7019e000c14d802b000a02e43c380c11d0e0f2473b88311056207c456883701160c1c03f8a33143653443ab853d0d1601e4023808680ff0a6c32d920e80e701cc01f8615010d01ce045804100e6035c3818027000601fc04780998006026400d957b00fe0a6c18383b3103a210c45a94d1065e2ab4b63963f146603a40e4846312a1026614d83b30b46563c42188b5155a25ec519407f92c221ba039c0d7019d013e2fa85b5036a06dc17c402b87660ec40154007814a02f402786e10012001c00182c5000a02e403f807301160ecc183809907e61854b63803f08b2022204cc06f010e01dc008874908b20582039c07f00e6022e07c802c80e711dc003800305361b84004800521f202e405283b3060e02cc357806d1992030400084171cee0f2417782e710623a4c4568073143501fe3748026809f02940038003000a43e424f82e3294a0a2cb86800901521cbc74a837f017a009c14d80d5089203e2020c0a50179009e02686150109001e00286e72b1a211a002c0db0802272404c945b00fe028c2278b150f0e034c3aa94e3014a04f4771808b12e600240fe87730e3a107c01384cf01fe17d41e69483122e40340ee80070ba6030403684570d460b9c2ea80050262026c0208a0b01690016002863b0476013a06dcee901331e1c03f80d301321ba438d40d78f0e3b2c05440d38dce1c6a04cca3700fe2724051871d0132471c58a409980fe1c744e4875529c60264069869f05fa177402540d380fe1c744e488cf0116028c74e408b80fe1c744e480a329c602940c080d3021202649fa830306021f0413f862125ee022a069c71d0a1a2c5204cc8cf099d01fe51b807f0132538c05180d281ab105c016407f8146538c51b807f01a718d474c407f80fe02aa068c07d05360212066c57300d901ee2fb80aa8007000c03d404180060102062c00301a500d60018034800f000c003408b8006022a060c003048d02f600181428177000c37d40998006026205cc00308a102d600187188163000c84240af80060f72055c0031be902a600195848143000c527409f8006255a04ec00314f502460018a80811f000c50a408d80063872044c0031b31021e0018ce8810b000c60c407d8006322203cc0031bd101de0018d7e80eb000c7084071800637fa037c0031491019e0018ba280a3000c5df404f80062d0a026c003186d010e0018e4a807f000c685402d800634f2015c003197100a60018b66802f1abc036400985ae000e0048017000600a40558f33008500a600481370526040446d80a500590076303801a8017168c00d400980163ccc004801d0ec201342d195ea803b002c004803f0eb21684148804d0c621624126400b80520074004803f0016000c63c835100dd00760148a0111d602949b2813105263494004803f020223843d388db105a002c00b801d079e022430a8a971b7243f45e640298036013430788eb0526002401f810111b620b400b80a500390026004845329e6178c0018c6300ee31e402786e500562c8c3b388db11ca20b4420885500de00a4149926118ed013e00494f3002e000c3b080ab1b762a4c03c80508057002402d82a3002e114c2f7802b0dca178c068872306ea05241e0812e8013))) (q (ReplayFast.packedGroup 6 0x4d9c01080270d0e00140058059008e40ac78a903d203e002481b400b80620074003800d23462b841f0803926ce00840138687000a00cc02484db00b2409c818901d20763c44004d1e106ba09d40114007803e000400e803f0026001401880330136003c0269367000e0024064805100a6017400d801100d6417c878802b0059001e00e809b000200fc00780130016001c06580448007000401f809b001e004c01880330ef6000c0058025005e001a001c0310066004c3bd8001001208cc001400d85de003201cc2f5001900d6173800c804f0004006801d037600f4027800d037600e4013804d00ae1b72015c02b00a900562b48034801f003c00a402d805a010401d8242805f032c0214011871a03340178ba08013004400440598022027a001c0a30005015e030800280ab004447a4051812a000a027c0110ed9013600881770005012e0088172808b00442ad8002808700440bc4041802223da01fc639000500f68628002807700444f1403980225a6a01bd157000500d66ec800280671e1400140318e9a000a016c01100bd00a60088474804f1dac0014023808a0cb440291fd0ffa209c15080292375008617b800c803f17c4001401d8bda000a00dc2b51cc600dc7858f60802f000c3a6810322ad004e4eb8002802350ec001400f801e019402380831d6d003e0078ebb00da3afa007c07300fe43b2006d41f000500263bd877d24b25252001c00d0002026400180a902a2003a001c0a9001a030400080030f12022c00280a5089a002403a807d0766003c0989133106220ac41987a7106e454c3d480110026021c3a5816922ba06740cd845708ca118c07682370c82191424e85cd06fe1c4c06187108027532c00140118006532c04580a500fa0304098913310661ea44158837001a001403d83b300061e24043896502d245740cd8457046e1904322849d1fc23f7c1d280230b21003e02c800c801318540064003801a185400680030002185c033807b001657aa001c08b014a01f41d980770142012c006801b0006003c043875901520024a1a80b900f6597c005819f0091002600d8003014a0344149808b001a01f403b800f010e1d6405085ef08a6016c060824f00b204c4a82807b06fe002c0a4800902ea0a440fa80210071002604580a500fa003400080790036005c00185ef018201640989133106222ac452807707664df422d807b105619b43378297053a012c007808700de02840048013002202e2009c6ef0e8e29b405380128037029405080a900f617bc02b80c1026205240de802c802f022c052807d0766000403c807700de012c00680050006003c04385ef0182005c82080b92272289c32594350e8e227c453829d052e466c42688550b361674056916d228e02dc22e869909a202fa00bc00d000601ec054808b0096029403e8077001e021c1d9800100f201bc0508005001239dc14e8297002202e489c8a270dde1d1c44f953507fe2134185859b0027167405b81cc80231d64009400f800201e412c803a801b00340028042801b01c430880a901220034007800929e6000c00880b90eaa004e00585b500920524aab810f235d004637786ab0226231452885410bf1003600780090116029400680f500e20244044804d076600441c28003018a1864149805100f6002cb0480b90dde19449ff88a90cfa4d1c0e081310ee64942006c789001e002404580a501ea01341d9800d0172532c01f80130036115cb6388431076005c060803d0259005e8ae801680371d5495c4013801e0024045804d014a03d4a65803f00f60c1c04e80710f12014404b801b00aa2814418882b08ae118c40f88ad23e2004c1998331265e1b3c14c8295070e146428b81c2803701340388051012e029400280350182002c2f78437086a02d2006c07b001e0024045804d014a03d41d986ef0ca222a49ff81310382002cb69800c802f000404640138dde02cc3be401181ea027402680110025003e045800f0dca005c044807b0152002c2da8001011a002c04880a501ea04c40ac814902a244cc13b80c1105620dc764803f0162009c36b4017a806003e04580a5001e1e2402083b3009a3ccc0018a03053602e490787550cba3fdca65882b0efa00fc41b91f108ae018c18286df24ce243c48b85670ee6023441f8d8b04c60302007c04101160ecc0268089070a003c001829b1406243405c9041007d003e026838529861b8c32b809100e2022c14986d7121a184401f800b004e11e4058400d8036584400e40018bca003c00185e3000200a40254001801a0014052800f0bca000400185e30b42162c05787a30b6a0a141418131002e179400780030156562c05c4001800a00042f285e3015d000600085e30135000684185e70bca003c00185e30002005e00f90ee8003178c00085e521c6053c1de800f00060034068400f8bce003a00ac0151d8643c404090ee802b005401b804f1d71005675e803321d5003e2f285e328de00142f280170bc6003c0348a370266005405c8031017501a62f285e3015e162c87185e50bc602bc2c585a1001e05240ad801700020bd403490ef1d86020451b83c321e204cc2eb873c802f179433b80a8802b00042d0875b063a048489383d30785003e2f280a880031794a65800128ae056405440018b4216d4000814901510006000800f2542) (q (ReplayFast.packedGroup 2 0x504c01a8680800f004c06f80dd005200da002c01f000a007400380930066000400a8056800f001c00980270d0e00740028031006600849b3803907c2003457091a3011e012426d800b0012005c082400b869e00640258f17205e40fc1399020801300c40198007001a2b8400e808f09b60f848d180490072) (ReplayFast.packedGroup 0 0xe80030026000401880a5000e001400e87dd0caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36400 : (runProg 6 (evenMask 217) (s36400,get4 s36400 0) p36400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h98 h102 h106 h108 h112 h116 h119 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7308,(R u1 Z3 1)⟩,⟨(R Z701 u110 110),(R Z4414 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1378,Z5250,Z1378,Z1378⟩,⟨Z2334,(R Z5738 u102 102),Z2334,Z2334⟩⟩,⟨⟨Z189,Z3691,(R Z7550 u116 116),Z189⟩,⟨(R u65 Z843 65),(R Z4668 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1635,(R Z5367 u102 102),Z1635,Z1635⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6764,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3986,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4852 u102 102) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1830,Z5486,Z1830,Z1830⟩,⟨(R Z2851 u63 63),Z6921,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,Z4256,Z531,Z531⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨Z2052,Z5617,Z2052,Z2052⟩,⟨(R u127 (R (R Z3261 u119 119) u125 125) 127),(R Z7131 u28 28),(R u127 (R (R Z3261 u119 119) u125 125) 127),(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7409 u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z733 71),Z4484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1424,Z5280,Z1424,Z1424⟩,⟨Z2406,Z5807,Z2406,Z2406⟩⟩,⟨⟨Z287,Z3776,(R Z7633 u28 28),Z287⟩,⟨(R Z887 u20 20),Z4746,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1658,(R Z5399 u112 112),Z1658,Z1658⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6827 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4026,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1074 u93 93),(R Z4883 u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1897,(R Z5524 u93 93),Z1897,Z1897⟩,⟨(R (R Z2929 u116 116) u119 119),Z6959,(R (R Z2929 u116 116) u119 119),(R (R Z2929 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4286 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1222,(R Z5009 u102 102),Z1222,Z1222⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5643,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7445 u28 28) u98 98),(R u1 Z39 1)⟩,⟨Z769,(R Z4535 u102 102),Z769,Z769⟩,⟨(R (R Z1469 u30 30) u61 61),Z5314,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z5843 u112 112),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3824,(R Z7716 u116 116),(R u7 Z316 7)⟩,⟨Z910,Z4787,Z910,Z910⟩,⟨(R Z1734 u42 42),Z5435,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2689 u20 20),(R Z6872 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z465 u42 42),Z4088,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1112,Z4934,Z1112,Z1112⟩,⟨(R u46 Z1935 46),(R (R Z5552 u93 93) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3020 57),(R (R Z7014 u98 98) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4322,Z599,Z599⟩,⟨(R u121 Z1277 121),Z5042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R Z7482 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,Z4636,Z798,Z798⟩,⟨Z1559,(R Z5341 u102 102),Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6717,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R (R Z7758 u28 28) u119 119),(R u71 Z333 71)⟩,⟨Z961,Z4829,Z961,Z961⟩,⟨Z1799,(R Z5458 u102 102),Z1799,Z1799⟩,⟨(R u126 Z2800 126),Z6896,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,Z4206,Z493,Z493⟩,⟨(R u7 Z1137 7),Z4960,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5575 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7066 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨(R Z1339 u122 122),(R Z5215 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2241,(R (R Z5718 u102 102) u112 112),Z2241,Z2241⟩,⟨Z3430,(R Z7269 u98 98),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7332,(R u1 Z7 1)⟩,⟨Z705,Z4438,Z705,Z705⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5744 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,Z7572,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1642,(R Z5371 u102 102),Z1642,Z1642⟩,⟨Z2619,(R Z6783 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),(R Z3996 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1034,(R Z4856 u102 102),Z1034,Z1034⟩,⟨(R Z1839 u44 44),(R Z5491 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2888,Z6926,Z2888,Z2888⟩⟩,⟨⟨Z541,Z4262,Z541,Z541⟩,⟨Z1202,(R Z4991 u102 102),Z1202,Z1202⟩,⟨Z2075,Z5621,Z2075,Z2075⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7156 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,Z7416,(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z4491,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1428 84),Z5287,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2425 u63 63),(R Z5820 u112 112),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3784,(R Z7642 u119 119),(R Z296 u102 102)⟩,⟨Z895,Z4768,Z895,Z895⟩,⟨(R u1 Z1668 1),Z5409,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2665 u119 119),(R (R Z6840 u28 28) u98 98),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z428 65),Z4038,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1079,(R Z4887 u112 112),Z1079,Z1079⟩,⟨Z1914,(R Z5528 u93 93),Z1914,Z1914⟩,⟨(R u57 Z2945 57),Z6973,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z578,Z4292,Z578,Z578⟩,⟨(R u84 Z1227 84),Z5025,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2121 121),(R Z5657 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,(R Z7450 u28 28),(R u1 Z43 1)⟩,⟨Z774,(R Z4545 u102 102),Z774,Z774⟩,⟨(R u126 Z1539 126),Z5319,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,(R Z5848 u112 112),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R (R Z7740 u28 28) u119 119),(R u71 Z320 71)⟩,⟨Z935,Z4800,Z935,Z935⟩,⟨Z1765,(R Z5443 u102 102),Z1765,Z1765⟩,⟨Z2735,Z6884,Z2735,Z2735⟩⟩,⟨⟨(R u106 Z473 106),Z4098,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1118,Z4939,Z1118,Z1118⟩,⟨Z1977,(R Z5560 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7025 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4340,Z615,Z615⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5195,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z5690 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,Z7503,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z807 u112 112),(R Z4651 u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1579 u63 63),Z5346,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2560,Z6732,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R (R (R Z7768 u28 28) u116 116) u119 119),(R u7 Z337 7)⟩,⟨(R u84 Z999 84),Z4834,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1813,(R Z5462 u102 102),Z1813,Z1813⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z503,(R Z4211 u102 102),Z503,Z503⟩,⟨(R u7 Z1145 7),(R (R Z4968 u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5590,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7072 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4379 u93 93) u102 102),Z657,Z657⟩,⟨Z1358,(R Z5227 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2276 108),(R Z5723 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z7336,(R u1 Z13 1)⟩,⟨(R u7 Z714 7),Z4456,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1389,(R Z5262 u102 102),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3749,(R (R Z7589 u28 28) u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z859,Z4735,Z859,Z859⟩,⟨Z1650,Z5385,Z1650,Z1650⟩,⟨Z2629,(R Z6791 u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z389 1),(R Z4005 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,Z4871,Z1046,Z1046⟩,⟨(R u108 Z1862 108),Z5503,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6938 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4270 u102 102),Z546,Z546⟩,⟨(R u84 Z1209 84),Z4997,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5632 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3317,(R Z7178 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R Z7426 u98 98),(R u65 Z30 65)⟩,⟨(R u71 Z749 71),(R Z4518 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1433,(R Z5292 u112 112),Z1433,Z1433⟩,⟨(R u127 Z2439 127),Z5826,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3801,(R (R Z7665 u98 98) u116 116),(R u7 Z305 7)⟩,⟨(R u84 Z902 84),Z4776,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),(R Z5423 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z6845 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z440,Z4062,Z440,Z440⟩,⟨(R (R Z1100 u30 30) u54 54),Z4899,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),(R (R Z5534 u93 93) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2955 121),Z6983,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z583,Z4303,Z583,Z583⟩,⟨(R u57 Z1239 57),Z5032,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5661 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7463 u98 98),(R u65 Z63 65)⟩,⟨Z778,(R Z4594 u112 112),Z778,Z778⟩,⟨(R u126 Z1545 126),(R Z5328 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z5857,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u71 Z325 71)⟩,⟨(R Z942 u20 20),Z4807,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,Z5448,Z1782,Z1782⟩,⟨(R (R Z2744 u54 54) u61 61),Z6888,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z479 106),Z4108,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1124,Z4946,Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R (R Z5566 u93 93) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),(R Z7043 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R Z4344 u112 112),Z625,Z625⟩,⟨Z1317,Z5200,Z1317,Z1317⟩,⟨(R u108 Z2219 108),Z5695,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3413,(R (R Z7249 u28 28) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3661,Z7513,(R Z162 u20 20)⟩,⟨Z811,(R Z4659 u112 112),Z811,Z811⟩,⟨(R u127 Z1597 127),(R Z5356 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6746 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3915,(R Z7825 u116 116),(R u7 Z341 7)⟩,⟨(R u84 Z1007 84),Z4841,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,Z5476,Z1817,Z1817⟩,⟨Z2828,Z6906,Z2828,Z2828⟩⟩,⟨⟨Z515,(R Z4227 u112 112),Z515,Z515⟩,⟨(R u71 Z1158 71),(R Z4975 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R Z5599 u102 102),Z2038,Z2038⟩,⟨(R u126 Z3203 126),(R Z7080 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z679,(R (R Z4394 u93 93) u112 112),Z679,Z679⟩,⟨(R Z1365 u28 28),(R Z5231 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5728 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3465,(R (R Z7292 u116 116) u119 119),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R Z7342 u119 119),(R u1 Z17 1)⟩,⟨(R u7 Z722 7),(R Z4470 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1393,(R Z5266 u102 102),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5798 u112 112),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z268,Z3760,(R Z7594 u28 28),Z268⟩,⟨Z881,(R Z4740 u102 102),Z881,Z881⟩,⟨Z1654,Z5394,Z1654,Z1654⟩,⟨Z2637,Z6811,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z402 1),Z4020,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1062,(R Z4876 u112 112),Z1062,Z1062⟩,⟨Z1877,(R (R Z5514 u93 93) u112 112),Z1877,Z1877⟩,⟨(R (R Z2925 u116 116) u119 119),(R Z6945 u119 119),(R (R Z2925 u116 116) u119 119),(R (R Z2925 u116 116) u119 119)⟩⟩,⟨⟨Z557,Z4279,Z557,Z557⟩,⟨Z1217,(R (R Z5005 u102 102) u112 112),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R Z5636 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7191,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7432 u116 116),(R u65 Z34 65)⟩,⟨Z759,(R Z4529 u102 102),Z759,Z759⟩,⟨(R u84 Z1438 84),Z5299,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2444 127),(R Z5838 u112 112),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3818,(R Z7705 u98 98),(R u7 Z310 7)⟩,⟨(R u84 Z906 84),Z4782,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1706 u98 98),(R Z5429 u93 93),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2678,(R Z6858 u98 98),Z2678,Z2678⟩⟩,⟨⟨Z452,Z4074,Z452,Z452⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z1928,(R (R Z5538 u93 93) u102 102),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z6996 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4315 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1265 121),(R Z5037 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,(R Z5680 u112 112),Z2200,Z2200⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7471,(R u65 Z69 65)⟩,⟨Z785,(R Z4623 u112 112),Z785,Z785⟩,⟨Z1554,(R (R Z5333 u93 93) u112 112),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z5869,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R (R Z7752 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z947 84),(R (R Z4819 u93 93) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,Z5452,Z1791,Z1791⟩,⟨(R (R Z2767 u119 119) u125 125),Z6892,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u106 Z484 106),Z4114,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1128,Z4954,Z1128,Z1128⟩,⟨(R u7 Z1995 7),(R (R Z5570 u93 93) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7056,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z646 u93 93),Z4356,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1331,Z5210,Z1331,Z1331⟩,⟨(R u108 Z2224 108),Z5702,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3670,(R Z7539 u98 98),(R Z166 u20 20)⟩,⟨(R u1 Z823 1),(R Z4664 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5361,Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1017 84),Z4845,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1822,Z5482,Z1822,Z1822⟩,⟨Z2838,(R Z6916 u119 119),Z2838,Z2838⟩⟩,⟨⟨Z522,Z4244,Z522,Z522⟩,⟨(R u71 Z1169 71),Z4982,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2046,(R Z5603 u102 102),Z2046,Z2046⟩,⟨(R u127 Z3256 127),Z7107,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R Z4400 u93 93),Z690,Z690⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R u46 Z2302 46),(R (R Z5733 u102 102) u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3472,(R Z7299 u98 98),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7309,(R u1 Z4 1)⟩,⟨(R Z702 u110 110),Z4422,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1379,(R Z5251 u112 112),Z1379,Z1379⟩,⟨Z2336,(R Z5739 u102 102),Z2336,Z2336⟩⟩,⟨⟨Z194,Z3692,(R Z7559 u116 116),Z194⟩,⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R Z5368 u102 102),Z1637,Z1637⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6769 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3988,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4853 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1831,(R Z5488 u112 112),Z1831,Z1831⟩,⟨Z2878,(R Z6922 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4258 u93 93),Z535,Z535⟩,⟨Z1196,Z4987,Z1196,Z1196⟩,⟨Z2053,(R Z5618 u112 112),Z2053,Z2053⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7132 u28 28),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3545,Z7412,(R u65 Z22 65)⟩,⟨(R u71 Z736 71),(R Z4486 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1425 84),Z5281,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2408,(R Z5817 u112 112),Z2408,Z2408⟩⟩,⟨⟨Z290,Z3778,Z7634,Z290⟩,⟨(R u84 Z891 84),Z4747,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,(R Z5400 u112 112),Z1659,Z1659⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z6829 u28 28),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4028,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1075 u93 93),(R Z4884 u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1908,(R (R Z5525 u93 93) u112 112),Z1908,Z1908⟩,⟨(R Z2930 u116 116),(R Z6961 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z575,(R Z4287 u112 112),Z575,Z575⟩,⟨Z1223,(R Z5010 u102 102),Z1223,Z1223⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5654 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3328,(R Z7200 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨Z770,(R Z4539 u102 102),Z770,Z770⟩,⟨(R (R Z1470 u30 30) u61 61),Z5315,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z5844 u112 112),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z317 7),Z3825,(R Z7725 u116 116),(R u7 Z317 7)⟩,⟨Z915,(R Z4788 u102 102),Z915,Z915⟩,⟨Z1735,(R Z5436 u112 112),Z1735,Z1735⟩,⟨(R Z2690 u20 20),(R Z6876 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z469,Z4092,Z469,Z469⟩,⟨Z1113,Z4935,Z1113,Z1113⟩,⟨Z1937,(R Z5553 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z7016,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,Z4324,Z602,Z602⟩,⟨(R Z1282 u93 93),Z5044,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2208,(R Z5687 u112 112),Z2208,Z2208⟩,⟨Z3382,(R Z7228 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z801,Z4644,Z801,Z801⟩,⟨Z1564,Z5343,Z1564,Z1564⟩,⟨(R u121 Z2550 121),Z6719,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,Z3863,(R (R Z7761 u28 28) u116 116),Z334⟩,⟨Z969,(R Z4831 u112 112),Z969,Z969⟩,⟨Z1802,(R Z5459 u102 102),Z1802,Z1802⟩,⟨(R u126 Z2803 126),Z6898,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z497,Z4208,Z497,Z497⟩,⟨(R u7 Z1139 7),Z4962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5577 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7068,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4370 u93 93),Z653,Z653⟩,⟨(R Z1340 u122 122),Z5218,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5719 u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3433,(R (R Z7270 u98 98) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R Z7333 u28 28),(R u1 Z10 1)⟩,⟨(R u7 Z707 7),(R Z4442 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1386,(R Z5259 u102 102),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5745 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3718,(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),Z4712,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1643,Z5382,Z1643,Z1643⟩,⟨Z2620,(R Z6785 u98 98),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z3998,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1038,(R Z4857 u102 102),Z1038,Z1038⟩,⟨(R u108 Z1849 108),(R Z5492 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2897,(R Z6930 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z543,Z4263,Z543,Z543⟩,⟨(R Z1203 u20 20),Z4994,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5625 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u126 Z3301 126),Z7158,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7418,(R u65 Z27 65)⟩,⟨(R u71 Z745 71),Z4494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1429 84),Z5288,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2426 u63 63),(R Z5821 u112 112),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3789,(R (R Z7650 u28 28) u116 116),(R Z298 u102 102)⟩,⟨Z897,Z4771,Z897,Z897⟩,⟨(R u1 Z1672 1),Z5415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,(R Z6841 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z4040,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R Z1919 u102 102),(R Z5529 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),Z6976,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 Z579 108),Z4294,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1228,(R Z5029 u112 112),Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R Z5658 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,(R Z7205 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,(R (R Z7451 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z775,(R Z4546 u102 102),Z775,Z775⟩,⟨(R u126 Z1541 126),(R Z5320 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z5850 u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R (R Z7741 u28 28) u98 98),(R u71 Z321 71)⟩,⟨(R Z938 u20 20),Z4801,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5445,Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),Z6885,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z476 106),Z4100,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1119,(R Z4941 u102 102),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R Z5561 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7026 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z4341 u112 112),Z620,Z620⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z5691 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,Z7243,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z808 u112 112),(R Z4652 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u127 Z1586 127),(R Z5352 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2564,Z6733,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R Z7798 u98 98),(R u7 Z338 7)⟩,⟨(R u84 Z1001 84),Z4835,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,Z5473,Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z6902,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z509,(R Z4212 u102 102),Z509,Z509⟩,⟨(R u7 Z1146 7),(R Z4971 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5591 u112 112),Z2030,Z2030⟩,⟨(R u108 Z3116 108),(R Z7074 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z663,(R Z4387 u93 93),Z663,Z663⟩,⟨(R Z1362 u28 28),(R (R Z5228 u93 93) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2277 108),(R (R Z5725 u102 102) u112 112),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7337,(R u1 Z14 1)⟩,⟨(R u7 Z716 7),Z4460,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1390,(R Z5263 u102 102),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5789 u112 112),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,Z4736,Z864,Z864⟩,⟨Z1651,(R Z5390 u112 112),Z1651,Z1651⟩,⟨Z2632,Z6794,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),(R Z4006 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1049,Z4872,Z1049,Z1049⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5509 u93 93),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6939,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4271 u102 102),Z547,Z547⟩,⟨Z1210,Z5000,Z1210,Z1210⟩,⟨(R Z2081 u112 112),(R Z5633 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3318,Z7188,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z7427,(R u65 Z31 65)⟩,⟨(R u71 Z751 71),(R Z4524 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1434 84),(R Z5293 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2440,Z5828,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z306 7),Z3803,Z7673,(R u7 Z306 7)⟩,⟨(R u84 Z903 84),(R Z4777 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),(R (R Z5424 u93 93) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,(R (R Z6846 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,⟨(R (R Z1101 u30 30) u54 54),Z4921,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z6990 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4304,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u57 Z1242 57),Z5033,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5672,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R Z7465 u98 98),(R u65 Z64 65)⟩,⟨Z779,(R Z4595 u112 112),Z779,Z779⟩,⟨(R u126 Z1546 126),(R (R Z5329 u93 93) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z5858,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R (R (R Z7747 u28 28) u98 98) u119 119),(R u71 Z326 71)⟩,⟨Z943,Z4809,Z943,Z943⟩,⟨Z1787,Z5449,Z1787,Z1787⟩,⟨Z2755,Z6889,Z2755,Z2755⟩⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,⟨Z1125,Z4947,Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R (R Z5567 u93 93) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7050,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z626,Z4347,Z626,Z626⟩,⟨Z1322,(R Z5201 u112 112),Z1322,Z1322⟩,⟨(R u108 Z2220 108),Z5696,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3415,(R Z7250 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z163,Z3663,(R Z7520 u116 116),Z163⟩,⟨(R u1 Z814 1),(R Z4660 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1598 127),Z5357,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6749,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3919 u93 93),(R (R Z7848 u116 116) u119 119),(R u7 Z342 7)⟩,⟨(R u84 Z1008 84),(R Z4842 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨Z2831,(R Z6907 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z517,(R Z4228 u112 112),Z517,Z517⟩,⟨(R u71 Z1161 71),(R Z4976 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5600 u102 102),Z2041,Z2041⟩,⟨(R u126 Z3208 126),Z7083,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z680,(R (R Z4395 u93 93) u112 112),Z680,Z680⟩,⟨(R Z1366 u28 28),Z5235,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2288 108),(R Z5729 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3469,Z7293,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7360 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z723 7),(R Z4472 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1421,Z5277,Z1421,Z1421⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5799 u112 112),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩⟩,⟨⟨Z269,Z3762,(R (R Z7595 u28 28) u116 116),Z269⟩,⟨Z882,Z4742,Z882,Z882⟩,⟨Z1655,Z5395,Z1655,Z1655⟩,⟨Z2655,(R Z6816 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z405 1),(R Z4022 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1070 u93 93),Z4878,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1879,(R Z5515 u93 93),Z1879,Z1879⟩,⟨(R (R Z2926 u116 116) u119 119),Z6947,(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4282,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1219 84),(R Z5006 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),Z5638,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,(R Z7192 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7436 u98 98),(R u1 Z36 1)⟩,⟨Z764,(R Z4531 u102 102),Z764,Z764⟩,⟨(R u84 Z1440 84),Z5300,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2446 127),(R Z5839 u112 112),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3821,(R Z7707 u98 98),(R u7 Z312 7)⟩,⟨Z907,Z4784,Z907,Z907⟩,⟨Z1715,Z5431,Z1715,Z1715⟩,⟨Z2680,(R (R Z6861 u98 98) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z454,(R Z4079 u102 102),Z454,Z454⟩,⟨Z1107,Z4929,Z1107,Z1107⟩,⟨(R u46 Z1929 46),(R (R Z5539 u93 93) u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2963 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4316 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u121 Z1270 121),(R Z5038 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z5681,Z2202,Z2202⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3633,(R Z7472 u116 116),(R Z87 u98 98)⟩,⟨Z787,(R Z4624 u112 112),Z787,Z787⟩,⟨Z1555,(R Z5335 u93 93),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R (R Z7753 u28 28) u119 119),(R u71 Z330 71)⟩,⟨(R u84 Z948 84),(R Z4820 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1792,(R Z5455 u102 102),Z1792,Z1792⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z6893 u98 98),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u106 Z485 106),Z4191,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1129,(R Z4955 u102 102),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5572 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z7057,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z647,Z4358,Z647,Z647⟩,⟨(R Z1336 u122 122),(R Z5211 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2225 108),Z5703,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3672,(R Z7541 u98 98),(R u84 Z183 84)⟩,⟨(R u1 Z825 1),(R Z4665 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5364 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2593,Z6757,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4846,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1824,Z5483,Z1824,Z1824⟩,⟨(R Z2847 u63 63),Z6917,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z523,Z4246,Z523,Z523⟩,⟨(R u71 Z1172 71),Z4983,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z5604 u102 102),Z2047,Z2047⟩,⟨(R u127 (R (R Z3258 u119 119) u125 125) 127),(R Z7108 u28 28),(R u127 (R (R Z3258 u119 119) u125 125) 127),(R u127 (R (R Z3258 u119 119) u125 125) 127)⟩⟩,⟨⟨Z692,(R Z4407 u93 93),Z692,Z692⟩,⟨Z1372,Z5243,Z1372,Z1372⟩,⟨(R u46 Z2304 46),(R (R Z5734 u102 102) u112 112),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3488,Z7300,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7320,(R u1 Z5 1)⟩,⟨(R Z703 u110 110),(R Z4426 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5740 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,Z7567,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z4682,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,(R Z5369 u102 102),Z1638,Z1638⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),Z6780,(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3990,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1023,(R Z4854 u102 102),Z1023,Z1023⟩,⟨Z1834,(R Z5489 u112 112),Z1834,Z1834⟩,⟨Z2884,(R Z6924 u98 98),Z2884,Z2884⟩⟩,⟨⟨Z538,(R Z4259 u93 93),Z538,Z538⟩,⟨Z1197,Z4988,Z1197,Z1197⟩,⟨Z2055,Z5619,Z2055,Z2055⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7135 u28 28) u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),(R Z4487 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1426,(R Z5285 u112 112),Z1426,Z1426⟩,⟨Z2412,(R Z5818 u112 112),Z2412,Z2412⟩⟩,⟨⟨Z294,Z3780,Z7637,Z294⟩,⟨(R u84 Z892 84),Z4748,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),(R Z5401 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R Z6837 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1076,(R Z4885 u112 112),Z1076,Z1076⟩,⟨Z1909,(R Z5526 u93 93),Z1909,Z1909⟩,⟨(R u57 Z2939 57),Z6971,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4288 u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1225 84),(R Z5022 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5655 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3333,(R Z7201 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R Z7447 u28 28),(R u1 Z41 1)⟩,⟨Z771,(R Z4541 u102 102),Z771,Z771⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5316 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z5845 u112 112),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3827,(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨Z917,(R Z4792 u112 112),Z917,Z917⟩,⟨(R Z1736 u42 42),Z5437,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2691 u20 20),(R Z6881 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4094 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨(R u46 Z1942 46),(R Z5555 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3022 57),Z7017,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z605,(R Z4326 u102 102),Z605,Z605⟩,⟨Z1288,Z5048,Z1288,Z1288⟩,⟨Z2209,(R Z5688 u112 112),Z2209,Z2209⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,Z7501,(R u7 (R u1 Z101 1) 7)⟩,⟨Z805,(R Z4649 u112 112),Z805,Z805⟩,⟨Z1565,Z5344,Z1565,Z1565⟩,⟨(R u121 Z2551 121),Z6720,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R (R Z7762 u28 28) u119 119),(R u7 Z335 7)⟩,⟨(R u84 Z997 84),Z4832,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1805,(R Z5460 u102 102),Z1805,Z1805⟩,⟨(R u126 Z2807 126),(R Z6899 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z499,(R Z4209 u102 102),Z499,Z499⟩,⟨(R u7 Z1141 7),Z4963,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5587 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7069,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R Z4371 u93 93),Z654,Z654⟩,⟨Z1341,(R Z5223 u93 93),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5720 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3434,Z7272,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z7334,(R u1 Z11 1)⟩,⟨(R u7 Z710 7),Z4449,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1387,(R Z5260 u102 102),Z1387,Z1387⟩,⟨(R Z2347 u125 125),(R Z5747 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3719,Z7581,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z854 65),Z4722,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,(R Z5383 u112 112),Z1646,Z1646⟩,⟨Z2623,Z6786,Z2623,Z2623⟩⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,⟨Z1041,(R Z4869 u112 112),Z1041,Z1041⟩,⟨Z1851,Z5494,Z1851,Z1851⟩,⟨(R (R Z2899 u54 54) u64 64),Z6933,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z544,Z4266,Z544,Z544⟩,⟨(R Z1205 u20 20),(R Z4995 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5626,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 Z3303 126),Z7174,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7420,(R u65 Z28 65)⟩,⟨(R u71 Z746 71),Z4502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1431 84),Z5289,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2427 u63 63),Z5823,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z302 7),Z3799,Z7654,(R u7 Z302 7)⟩,⟨Z899,Z4772,Z899,Z899⟩,⟨(R u1 Z1675 1),(R Z5419 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2668,(R Z6842 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z4042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,Z4890,Z1088,Z1088⟩,⟨(R Z1920 u102 102),(R Z5530 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2947 57),(R Z6980 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4300,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1232,Z5030,Z1232,Z1232⟩,⟨(R u121 Z2125 121),(R Z5659 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z7210,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7452 u28 28) u119 119),(R u1 Z45 1)⟩,⟨Z776,(R Z4547 u102 102),Z776,Z776⟩,⟨(R u126 Z1542 126),Z5321,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z5854,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3832,(R (R Z7742 u28 28) u98 98),(R u71 Z322 71)⟩,⟨(R Z940 u20 20),(R Z4802 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5446,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z6886,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z477,Z4102,Z477,Z477⟩,⟨Z1121,Z4944,Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5563 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7029 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z621,(R Z4342 u112 112),Z621,Z621⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5197 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2214 u44 44),Z5693,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,(R Z7246 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R Z7510 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z809 u112 112),(R Z4654 u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u127 Z1588 127),Z5354,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2570,(R Z6738 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R (R Z7801 u98 98) u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1002 84),Z4836,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1815,(R Z5474 u112 112),Z1815,Z1815⟩,⟨(R Z2821 u102 102),Z6903,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨(R u7 Z1148 7),(R (R Z4972 u93 93) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z5592,Z2033,Z2033⟩,⟨(R (R Z3119 u116 116) u122 122),Z7075,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4392 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1363 u28 28),(R Z5229 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5726 u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3445,(R Z7277 u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,Z7338,(R u1 Z15 1)⟩,⟨(R u7 Z719 7),Z4461,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1391,(R Z5264 u102 102),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5796 u112 112),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z247,Z3754,(R Z7591 u28 28),Z247⟩,⟨Z869,Z4738,Z869,Z869⟩,⟨Z1652,Z5391,Z1652,Z1652⟩,⟨Z2634,Z6795,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z4014,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1053,Z4873,Z1053,Z1053⟩,⟨Z1871,(R (R Z5510 u93 93) u102 102),Z1871,Z1871⟩,⟨Z2920,Z6941,Z2920,Z2920⟩⟩,⟨⟨Z548,(R Z4272 u102 102),Z548,Z548⟩,⟨(R u84 Z1213 84),(R Z5003 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5634 u112 112),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3319,Z7189,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7428,(R u65 Z32 65)⟩,⟨Z754,(R (R Z4527 u102 102) u112 112),Z754,Z754⟩,⟨(R u84 Z1435 84),(R Z5295 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2441 127),Z5833,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3805,(R Z7676 u116 116),(R u7 Z308 7)⟩,⟨(R u84 Z904 84),Z4778,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R (R Z6847 u28 28) u119 119),Z2674,Z2674⟩⟩,⟨⟨Z443,(R Z4066 u93 93),Z443,Z443⟩,⟨(R (R Z1102 u30 30) u54 54),Z4924,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,(R (R Z5536 u93 93) u102 102),Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4306,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u57 Z1245 57),Z5034,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5673 u112 112),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3355,Z7218,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R (R Z7466 u98 98) u116 116),(R u65 Z66 65)⟩,⟨Z780,Z4602,Z780,Z780⟩,⟨(R Z1547 u93 93),(R Z5331 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2535 121),Z5860,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3841,(R Z7749 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z944 84),(R Z4814 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1788,Z5450,Z1788,Z1788⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨(R u106 Z481 106),Z4112,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1126,Z4950,Z1126,Z1126⟩,⟨(R u7 Z1992 7),(R (R Z5568 u93 93) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7051 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z629,Z4348,Z629,Z629⟩,⟨Z1325,Z5206,Z1325,Z1325⟩,⟨(R u108 Z2222 108),Z5699,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3417,(R Z7251 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R Z7526 u28 28),(R Z164 u20 20)⟩,⟨(R u1 Z817 1),(R Z4662 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u93 93),Z5358,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2584 u58 58),Z6751,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1010 84),Z4843,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5478,Z1819,Z1819⟩,⟨Z2832,Z6910,Z2832,Z2832⟩⟩,⟨⟨Z518,Z4239,Z518,Z518⟩,⟨(R u71 Z1163 71),(R Z4977 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R (R Z5601 u102 102) u112 112),Z2042,Z2042⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7084,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z683,(R (R Z4396 u93 93) u112 112),Z683,Z683⟩,⟨Z1368,(R Z5236 u102 102),Z1368,Z1368⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5730 u102 102),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R Z7403 u98 98),(R u65 Z19 65)⟩,⟨(R u7 Z725 7),Z4477,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1422 84),(R Z5278 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R Z5800 u112 112),Z2401,Z2401⟩⟩,⟨⟨Z270,Z3763,(R (R Z7596 u28 28) u119 119),Z270⟩,⟨Z884,(R Z4744 u112 112),Z884,Z884⟩,⟨Z1656,(R Z5397 u112 112),Z1656,Z1656⟩,⟨Z2659,Z6818,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z415 65),(R Z4023 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1072,Z4880,Z1072,Z1072⟩,⟨Z1893,(R (R Z5521 u93 93) u102 102),Z1893,Z1893⟩,⟨(R (R Z2927 u116 116) u119 119),Z6950,(R (R Z2927 u116 116) u119 119),(R (R Z2927 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4284,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1220 84),(R Z5007 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),Z5639,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,Z7439,(R u1 Z37 1)⟩,⟨Z765,(R Z4532 u102 102),Z765,Z765⟩,⟨Z1443,Z5301,Z1443,Z1443⟩,⟨(R Z2449 u112 112),(R Z5840 u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3822,(R (R Z7710 u98 98) u116 116),(R u7 Z314 7)⟩,⟨Z908,(R Z4785 u93 93),Z908,Z908⟩,⟨Z1718,(R Z5432 u102 102),Z1718,Z1718⟩,⟨Z2683,Z6864,Z2683,Z2683⟩⟩,⟨⟨Z457,(R Z4080 u102 102),Z457,Z457⟩,⟨Z1108,(R Z4930 u112 112),Z1108,Z1108⟩,⟨Z1931,(R (R Z5540 u93 93) u102 102),Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7009 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 Z592 108),Z4318,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u121 Z1271 121),(R Z5039 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z5682,Z2204,Z2204⟩,⟨Z3373,(R Z7225 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7478 u119 119),Z88⟩,⟨Z795,Z4628,Z795,Z795⟩,⟨Z1556,(R Z5338 u93 93),Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R Z7754 u28 28),(R u71 Z331 71)⟩,⟨(R u84 Z950 84),(R Z4823 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R Z5456 u102 102),Z1794,Z1794⟩,⟨(R Z2770 u125 125),Z6894,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4199 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u7 Z1132 7),Z4958,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5573 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7060 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4359,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1337 u122 122),Z5213,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2226,Z5705,Z2226,Z2226⟩,⟨Z3427,(R (R Z7256 u28 28) u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3689,(R (R Z7544 u98 98) u116 116),(R u84 Z186 84)⟩,⟨(R u1 Z827 1),(R Z4666 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5365 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),Z6761,(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3976,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4850 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1825,Z5484,Z1825,Z1825⟩,⟨Z2848,Z6918,Z2848,Z2848⟩⟩,⟨⟨Z526,Z4254,Z526,Z526⟩,⟨(R Z1177 u119 119),(R Z4984 u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2049,(R Z5605 u102 102),Z2049,Z2049⟩,⟨(R u127 (R (R Z3259 u119 119) u125 125) 127),(R Z7118 u28 28),(R u127 (R (R Z3259 u119 119) u125 125) 127),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩,⟨⟨Z695,(R Z4411 u93 93),Z695,Z695⟩,⟨Z1373,(R Z5247 u102 102),Z1373,Z1373⟩,⟨Z2310,(R (R Z5735 u102 102) u112 112),Z2310,Z2310⟩,⟨Z3489,Z7302,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R Z704 u110 110),Z4434,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5741 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3706,(R Z7568 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5370 u102 102),Z1640,Z1640⟩,⟨Z2613,Z6781,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z368 71),(R Z3994 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1032,(R Z4855 u102 102),Z1032,Z1032⟩,⟨Z1837,(R Z5490 u112 112),Z1837,Z1837⟩,⟨Z2885,Z6925,Z2885,Z2885⟩⟩,⟨⟨Z540,(R Z4260 u93 93),Z540,Z540⟩,⟨Z1198,Z4989,Z1198,Z1198⟩,⟨Z2062,Z5620,Z2062,Z2062⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7136 u28 28) u119 119),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7415 u98 98),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),Z4490,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1427,Z5286,Z1427,Z1427⟩,⟨Z2423,(R Z5819 u112 112),Z2423,Z2423⟩⟩,⟨⟨(R Z295 u102 102),Z3783,(R Z7641 u116 116),(R Z295 u102 102)⟩,⟨(R u84 Z894 84),Z4749,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),Z5403,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6839 u28 28),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z427 65),Z4036,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1077,(R Z4886 u112 112),Z1077,Z1077⟩,⟨Z1911,(R Z5527 u93 93),Z1911,Z1911⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,Z4291,Z577,Z577⟩,⟨(R u84 Z1226 84),Z5024,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5656 u102 102) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3335,Z7203,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,(R Z7448 u28 28),(R u1 Z42 1)⟩,⟨Z773,(R Z4544 u102 102),Z773,Z773⟩,⟨(R (R Z1472 u30 30) u61 61),Z5318,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5847 u112 112),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R (R Z7739 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z932,Z4793,Z932,Z932⟩,⟨(R Z1738 u42 42),Z5439,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2719,(R (R Z6883 u116 116) u119 119),Z2719,Z2719⟩⟩,⟨⟨Z472,(R Z4095 u112 112),Z472,Z472⟩,⟨Z1115,(R Z4938 u93 93),Z1115,Z1115⟩,⟨(R Z1947 u54 54),(R (R Z5559 u93 93) u112 112),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3032 57),(R Z7020 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,Z4334,Z609,Z609⟩,⟨Z1296,Z5051,Z1296,Z1296⟩,⟨(R Z2210 u44 44),(R Z5689 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,Z7235,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R Z7502 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z806 u112 112),(R Z4650 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1577 u63 63),(R Z5345 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2556,(R Z6729 u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R (R Z7766 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u84 Z998 84),Z4833,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1808,(R Z5461 u102 102),Z1808,Z1808⟩,⟨(R u126 Z2809 126),(R Z6900 u119 119),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z500,(R Z4210 u102 102),Z500,Z500⟩,⟨(R u7 Z1143 7),Z4964,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5589,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7070,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4378 u93 93) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1355,(R (R Z5224 u93 93) u102 102),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5722 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3437,Z7273,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7335 u98 98),(R u1 Z12 1)⟩,⟨(R u7 Z713 7),Z4450,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1388,(R (R Z5261 u102 102) u112 112),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5748 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3742,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z856 65),Z4734,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,Z5384,Z1649,Z1649⟩,⟨Z2626,Z6790,Z2626,Z2626⟩⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,⟨Z1044,Z4870,Z1044,Z1044⟩,⟨(R u108 Z1853 108),Z5496,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6934,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4269 u102 102),Z545,Z545⟩,⟨(R Z1207 u20 20),Z4996,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2079 u102 102),Z5630,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3305 126),Z7176,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7421 u116 116),(R u65 Z29 65)⟩,⟨(R u71 Z748 71),Z4506,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1432,Z5290,Z1432,Z1432⟩,⟨Z2438,Z5825,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z304 7),Z3800,(R Z7662 u98 98),(R u7 Z304 7)⟩,⟨(R u84 Z901 84),(R Z4773 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),(R (R Z5420 u93 93) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z6843 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z436,Z4060,Z436,Z436⟩,⟨(R (R Z1098 u30 30) u54 54),Z4894,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1921 u102 102),(R (R Z5533 u93 93) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6981 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 Z582 108),Z4302,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1235,Z5031,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5660 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7213 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7461 u98 98),(R u65 Z62 65)⟩,⟨Z777,(R Z4548 u102 102),Z777,Z777⟩,⟨(R u126 Z1544 126),(R Z5327 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2515 57),Z5855,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R (R Z7743 u28 28) u98 98),(R u71 Z324 71)⟩,⟨(R Z941 u20 20),(R Z4806 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,(R Z5447 u112 112),Z1779,Z1779⟩,⟨(R (R Z2743 u54 54) u61 61),Z6887,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,⟨Z1123,(R Z4945 u112 112),Z1123,Z1123⟩,⟨(R u7 Z1986 7),(R Z5564 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7040,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z623,(R Z4343 u112 112),Z623,Z623⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5199,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),Z5694,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7511 u119 119),Z141⟩,⟨(R Z810 u112 112),(R Z4655 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u127 Z1589 127),Z5355,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2576,Z6745,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z340 7),Z3911,(R (R Z7810 u98 98) u116 116),(R u7 Z340 7)⟩,⟨(R u84 Z1004 84),(R Z4838 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1816,Z5475,Z1816,Z1816⟩,⟨Z2826,Z6905,Z2826,Z2826⟩⟩,⟨⟨Z514,(R Z4226 u112 112),Z514,Z514⟩,⟨(R u7 Z1149 7),(R Z4973 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,Z5593,Z2036,Z2036⟩,⟨(R u126 Z3201 126),Z7079,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4393 u93 93) u112 112),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1364 u28 28),(R Z5230 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5727 u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3446,(R Z7285 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7341 u116 116),(R u1 Z16 1)⟩,⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1392,(R Z5265 u102 102),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5797 u112 112),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z267,Z3756,(R Z7592 u28 28),Z267⟩,⟨Z873,Z4739,Z873,Z873⟩,⟨Z1653,Z5392,Z1653,Z1653⟩,⟨Z2635,(R Z6808 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z4018,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1056,Z4874,Z1056,Z1056⟩,⟨Z1874,(R Z5513 u93 93),Z1874,Z1874⟩,⟨Z2924,(R Z6944 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z551,Z4278,Z551,Z551⟩,⟨(R u84 Z1215 84),(R Z5004 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,(R Z5635 u112 112),Z2083,Z2083⟩,⟨Z3321,Z7190,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7429,(R u65 Z33 65)⟩,⟨Z758,(R (R Z4528 u102 102) u112 112),Z758,Z758⟩,⟨(R u84 Z1437 84),(R Z5296 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u127 Z2443 127),Z5835,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R (R Z7695 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u84 Z905 84),Z4780,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),(R Z5427 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R Z6856 u98 98),Z2677,Z2677⟩⟩,⟨⟨Z446,(R Z4068 u93 93),Z446,Z446⟩,⟨Z1103,(R Z4926 u102 102),Z1103,Z1103⟩,⟨(R u46 Z1926 46),(R (R Z5537 u93 93) u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),(R Z6995 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4314 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u57 Z1248 57),(R Z5036 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨Z3357,(R Z7219 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7469,(R u65 Z67 65)⟩,⟨Z783,Z4614,Z783,Z783⟩,⟨Z1553,(R Z5332 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z5866,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R Z7751 u28 28),(R u71 Z328 71)⟩,⟨(R u84 Z945 84),(R (R Z4815 u93 93) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5451,Z1790,Z1790⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6891 u28 28),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u106 Z482 106),Z4113,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1127,Z4953,Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R (R Z5569 u93 93) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7054,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z632,Z4350,Z632,Z632⟩,⟨Z1328,(R Z5208 u93 93),Z1328,Z1328⟩,⟨(R u108 Z2223 108),Z5700,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3666,(R (R Z7529 u28 28) u116 116),(R Z165 u20 20)⟩,⟨(R u1 Z819 1),(R Z4663 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1606,Z5360,Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z6752,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3947 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1013 84),Z4844,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,(R Z5481 u112 112),Z1821,Z1821⟩,⟨Z2837,(R Z6915 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z519,Z4243,Z519,Z519⟩,⟨(R u71 Z1167 71),(R Z4980 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z5602 u102 102),Z2044,Z2044⟩,⟨(R u127 Z3247 127),(R Z7097 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z689,(R Z4399 u93 93),Z689,Z689⟩,⟨Z1369,(R Z5240 u112 112),Z1369,Z1369⟩,⟨Z2295,(R (R Z5732 u102 102) u112 112),Z2295,Z2295⟩,⟨Z3471,Z7296,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7406,(R u65 Z20 65)⟩,⟨Z728,Z4478,Z728,Z728⟩,⟨Z1423,Z5279,Z1423,Z1423⟩,⟨Z2402,Z5802,Z2402,Z2402⟩⟩,⟨⟨Z284,Z3775,(R Z7625 u116 116),Z284⟩,⟨(R Z885 u20 20),Z4745,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1657,(R Z5398 u112 112),Z1657,Z1657⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6819 u28 28),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4024 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1073 u93 93),Z4881,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1894,(R Z5523 u93 93),Z1894,Z1894⟩,⟨(R Z2928 u119 119),(R Z6957 u116 116),(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4285 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1221 84),(R Z5008 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2105 u42 42),Z5640,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7442 u116 116),(R u1 Z38 1)⟩,⟨Z768,(R Z4534 u102 102),Z768,Z768⟩,⟨Z1461,Z5303,Z1461,Z1461⟩,⟨(R u46 Z2456 46),(R Z5841 u112 112),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u7 Z315 7),Z3823,Z7713,(R u7 Z315 7)⟩,⟨Z909,Z4786,Z909,Z909⟩,⟨Z1724,Z5434,Z1724,Z1724⟩,⟨(R Z2688 u20 20),(R Z6867 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R Z462 u42 42),Z4086,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1109,Z4931,Z1109,Z1109⟩,⟨(R u46 Z1933 46),(R Z5551 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3018,(R Z7011 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z593,Z4319,Z593,Z593⟩,⟨(R u121 Z1276 121),(R Z5040 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,Z5683,Z2206,Z2206⟩,⟨Z3375,(R Z7226 u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3639,(R Z7481 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z796,Z4632,Z796,Z796⟩,⟨Z1558,Z5340,Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6716,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R (R Z7757 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u84 Z952 84),(R Z4827 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,(R (R Z5457 u102 102) u112 112),Z1797,Z1797⟩,⟨(R (R Z2771 u119 119) u125 125),Z6895,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z487,(R Z4200 u93 93),Z487,Z487⟩,⟨(R u7 Z1135 7),(R Z4959 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5574 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),Z7061,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4360,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1338 u122 122),Z5214,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2233,(R Z5717 u102 102),Z2233,Z2233⟩,⟨Z3428,(R Z7267 u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3690,Z7547,(R u84 Z187 84)⟩,⟨(R u65 Z840 65),(R Z4667 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5366 u102 102) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6762 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3984,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4851 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1828,Z5485,Z1828,Z1828⟩,⟨(R Z2850 u63 63),Z6920,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z529,Z4255,Z529,Z529⟩,⟨Z1182,Z4985,Z1182,Z1182⟩,⟨Z2050,(R Z5606 u102 102),Z2050,Z2050⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7128 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4412 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1375,Z5249,Z1375,Z1375⟩,⟨Z2332,(R (R Z5736 u102 102) u112 112),Z2332,Z2332⟩,⟨Z3493,(R Z7305 u116 116),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36400 ok36400)
