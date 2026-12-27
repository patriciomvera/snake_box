import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (node (lf 12013887643) (lf 5534653800828964536328) (lf 12013887643) (lf 12013887643)) (node (lf 9076843046387410583718) (lf 999900282413105174) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 85770967253020) (lf 253963) (lf 253963)) (node (lf 10847144912192639614982) (lf 9150566939844758159404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 7453232278088559411208) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192074449) (lf 7305766425083811184672) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004497941) (lf 14630469639) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915460010125) (lf 1008906378532159542) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 6493929530858903093260) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 792726998811541546) (lf 3187075) (lf 3187075))) (node (node (lf 10671595675) (lf 105563317338136) (lf 10671595675) (lf 10671595675)) (node (lf 1466515) (lf 14630469704) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 8781370836397368541204) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 8781560015069509140550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 6493920521460625080328) (lf 1564735) (lf 1564735)) (node (lf 131407546245291) (lf 1071939182068957206) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 1116987274648551468) (lf 1433735) (lf 1433735)) (node (lf 12416508041) (lf 131952938975276) (lf 12416508041) (lf 12416508041)) (node (lf 1477229061188665352) (lf 855785093397463048) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 974947) (lf 765702102512386084) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 136348502524004) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 8634085132875273601078) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 738667310608580620) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 7305766433879904206896) (lf 3260681) (lf 3260681))) (node (node (lf 2214830093) (lf 8486511163792654336024) (lf 2214830093) (lf 2214830093)) (node (lf 1499191) (lf 1117015860944044118) (lf 1499191) (lf 1499191)) (node (lf 141302345490641) (lf 936849887495585812) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 1071984268622544976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 3422871587) (lf 136349911810076) (lf 3422871587) (lf 3422871587)) (node (lf 1441187619047604256) (lf 7453160220494521352200) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941677) (lf 936849887898239002) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 1044936279761125512) (lf 1008905279020531764) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663117) (lf 891787498916200456) (lf 1663117) (lf 1663117)) (node (lf 7986798647) (lf 1044943976207532068) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 702645110525100056) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 12885491776) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 101164465717260) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 909835988728627270) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 6715389547731715719196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651925142) (lf 14630551642) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 828747003898052630) (lf 15504007331) (lf 15504007331)) (lf 3457347))) (node (node (node (lf 1269899) (lf 136348502523915) (lf 1269899) (lf 1269899)) (node (lf 55528357404677) (lf 94563771940908) (lf 55528357404677) (lf 55528357404677)) (node (lf 141300197695649) (lf 7305631303900850290696) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192058031) (lf 7305658338692754096160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422740499) (lf 123151745351691) (lf 3422740499) (lf 3422740499)) (node (lf 8633859947400709554314) (lf 1035926877187637300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315186360) (lf 127555698212902) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349911) (lf 810731501582188568) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460881) (lf 1053947873035321408) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 6272568606372032331796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 127558248497246) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 9150395794262824747036) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 1053968763756265572) (lf 136902151184565) (lf 136902151184565)) (node (lf 128108608643271) (lf 7305649325995941199894) (lf 128108608643271) (lf 128108608643271)) (lf 3342667)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820304) (lf 1053928081825792028) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103366039781530) (lf 6272523563778688778248) (lf 103366039781530) (lf 103366039781530)) (node (lf 16175145191) (lf 8191210135125922136086) (lf 16175145191) (lf 16175145191))) (node (node (lf 647199) (lf 85768618082315) (lf 647199) (lf 647199)) (node (lf 12282290339) (lf 8634085127377715462188) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 6494019600652427411464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507057856721) (lf 936836689329520672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86321931657363) (lf 123154631262304) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486540) (lf 981884780365398070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206735) (lf 6272586616372495335436) (lf 15101206735) (lf 15101206735)) (node (lf 3252619) (lf 936849888971980842) (lf 3252619) (lf 3252619))) (node (node (lf 14698127515) (lf 1053925882802536472) (lf 14698127515) (lf 14698127515)) (node (lf 169328347856916) (lf 15033172040) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926708908190) (lf 828753600833699860) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 999907975236354118) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 123155772080156) (lf 123708011454617) (lf 123708011454617)) (node (lf 1432179870104141854) (lf 7674512142180183867400) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 131407411765419) (lf 7453205266386399789082) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 1008905281637974068) (lf 1695919) (lf 1695919)) (node (lf 11879620745) (lf 8264961099116549947444) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 101164197281800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 1044931881579446308) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 1117019160485757030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243183) (lf 1053942375477182518) (lf 12819243183) (lf 12819243183)) (node (lf 1720468) (lf 7453232280287582666764) (lf 1720468) (lf 1720468)) (node (lf 3195149) (lf 1044943977012838448) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512784544503578662) (lf 131948912345174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668560) (lf 855765298966937620) (lf 140752589668560) (lf 140752589668560)) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 98967589650476) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 1044917586049024008) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856929839) (lf 7453376403172240179226) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940557) (lf 105562176782400) (lf 14026940557) (lf 14026940557)) (node (lf 10994466657705893576714) (lf 12080185396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906513037) (lf 1044946173351772168) (lf 15906513037) (lf 15906513037)) (node (lf 16577781943) (lf 1044957170347261988) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 8855139800492854706200) (lf 48929945346057) (lf 48929945346057)) (node (lf 11216124835161333678096) (lf 1053947873035206720) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769417) (lf 7674737324360576057356) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 127556637884486) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 8043555121041219354652) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 136354072559706) (lf 106115288719541) (lf 106115288719541)) (node (lf 195719848542244) (lf 693636811892932630) (lf 195719848542244) (lf 195719848542244)) (lf 3260743))) (node (node (node (lf 80999653353768227677749252) (lf 819738704125280280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773348927598900822020) (lf 1053936877918814252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545760) (lf 8191075019440519381000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080995317913796782) (lf 765699903489130528) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 119855827861590) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 126455917625396) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 7453376409769309945894) (lf 2105581) (lf 2105581))) (node (node (lf 101715094446217) (lf 819738699897421848) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120410617757850) (lf 7453160227091591118868) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 8264961085922410414108) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 15704342628) (lf 12953526425) (lf 12953526425)) (node (lf 135805324288199) (lf 747680007421476886) (lf 135805324288199) (lf 135805324288199)) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 1035913683047989276) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548461) (lf 7453115184498247565320) (lf 1548461) (lf 1548461)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 10469212171) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 1053936877919043628) (lf 127005875298467) (lf 127005875298467)) (node (lf 15436669062) (lf 828759097586614280) (lf 15436669062) (lf 15436669062)) (node (lf 132506789224625) (lf 127554086961184) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339658901) (lf 15033491552) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 1080963973643943990) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 693631314334793740) (lf 15101206673) (lf 15101206673)) (node (lf 3416479) (lf 7674737340853250474026) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 83569595301912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99517816152213) (lf 1117021358502264904) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338137) (lf 6494019607249497178132) (lf 6510338137) (lf 6510338137)) (node (lf 3522861) (lf 8781650087062056714310) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773784) (lf 1116978477548732444) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 8781316786604770230280) (lf 12953575583) (lf 12953575583)) (node (lf 1071986469458493610) (lf 828753601236353050) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 12080734260) (lf 2214731789) (lf 2214731789)) (node (lf 15637717129) (lf 100067638165556) (lf 15637717129) (lf 15637717129)) (node (lf 14698537163) (lf 7305766411889671651336) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 101166076330020) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 1117024658043895920) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 765688908372852748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 127555160703024) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 10201366552) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015777091735) (lf 15704342614) (lf 105015777091735) (lf 105015777091735)) (node (lf 140752589553824) (lf 8191246162823429537812) (lf 140752589553824) (lf 140752589553824)) (lf 3277119))) (node (node (node (lf 10268844169) (lf 83571943604235) (lf 10268844169) (lf 10268844169)) (node (lf 12013887651) (lf 8486322023603420708908) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 6493947543058389352456) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076833839) (lf 127553684307994) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879587985) (lf 1053947873035026439) (lf 11879587985) (lf 11879587985)) (node (lf 129204361732267) (lf 12080300084) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 999873890375893000) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 7305703377987562766374) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233353) (lf 7084324427007554584600) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686383) (lf 8855419045659984740416) (lf 16174686383) (lf 16174686383)) (node (lf 12691792317210438467608) (lf 909804096448970764) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3408153) (lf 127556906319946) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 8855211860285916020764) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 1117015860944076896) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 828750302432985110) (lf 1892455) (lf 1892455)) (lf 3424585))) (node (node (node (lf 9887652997285959254020) (lf 1008889888475185176) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148121765) (lf 94564711579692) (lf 12148121765) (lf 12148121765)) (node (lf 5570617411) (lf 828752500516749320) (lf 5570617411) (lf 5570617411)) (node (lf 1076488969238724782) (lf 8191147090228696973344) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161207443) (lf 131950455947350) (lf 14161207443) (lf 14161207443)) (node (lf 1351104630041640972) (lf 136351522422836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 7674512144379207122956) (lf 16040714443) (lf 16040714443)) (node (lf 17249018097) (lf 1044943976341749798) (lf 17249018097) (lf 17249018097))) (node (node (lf 828746454143238280) (lf 8855256894083166552088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 136352327729216) (lf 12282405043) (lf 12282405043)) (node (lf 794653) (lf 7305604288900155785236) (lf 794653) (lf 794653)) (node (lf 3195173) (lf 909831584239665214) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 8855256896282189807644) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594008) (lf 128658296356966) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 127008828350631) (lf 7305703369191469744150) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 981870487385358364) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953559197) (lf 5682263782215928414216) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545429098538) (lf 936831191771381782) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 94567060389932) (lf 1302667) (lf 1302667)) (node (lf 15637733541) (lf 126455380754476) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964745) (lf 7674638242969750470664) (lf 48933166964745) (lf 48933166964745)) (node (lf 8892402629997261095088) (lf 7305658340891777351716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 810733705035423890) (lf 128652189450340) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3154468903) (lf 8634058111277509328950) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 720652912099065868) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 10201251864) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 1035947767908483158) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510288977) (lf 7453277320681902964756) (lf 6510288977) (lf 6510288977)) (node (lf 3260721) (lf 127556905533514) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 8855491083462813499420) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 6493929528659879837704) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 7305703371390492999706) (lf 1941739) (lf 1941739))) (node (node (lf 3288473609) (lf 100062269456395) (lf 3288473609) (lf 3288473609)) (node (lf 15637880969) (lf 8855301945472603127860) (lf 15637880969) (lf 15637880969)) (node (lf 1053962173398212746) (lf 8191210127429340741640) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147495) (lf 7453376408669798318116) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003801809030) (lf 16644137080) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 792710506137124876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 936853188446388286) (lf 3260687) (lf 3260687))) (node (node (lf 103914386137229) (lf 9150638986443679940632) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642841239) (lf 8634085152666482901082) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778806339) (lf 936830092259754004) (lf 6778806339) (lf 6778806339)) (lf 3440961))) (node (node (node (lf 221195) (lf 9060286475) (lf 221195) (lf 221195)) (node (lf 29140078338083) (lf 100067101294636) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557171361) (lf 693629115311538184) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192090855) (lf 738678305724858400) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1204243) (lf 12886007872) (lf 1204243) (lf 1204243)) (node (lf 11745452195) (lf 8634085131775761973300) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 1071984263790706696) (lf 5302214727) (lf 5302214727)) (node (lf 141303956299961) (lf 909828290939273254) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88520954929301) (lf 8633850929201975492632) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686381) (lf 8634085138372831739968) (lf 16174686381) (lf 16174686381)) (node (lf 6107521051) (lf 1071933684510818316) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 1071971072872398928) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 7084360458003596869660) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 9150639026026098540640) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219142) (lf 1044923084546768918) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3195211))) (node (node (node (lf 11611119757) (lf 10200743947) (lf 11611119757) (lf 11611119757)) (node (lf 56628540137507) (lf 11543429164) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 738665111585325064) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317723713584) (lf 101165807894560) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 1138774) (lf 1220629) (lf 1220629)) (node (lf 103915460059301) (lf 8633941017687197483062) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 8781316788803793485836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952513) (lf 127554489614374) (lf 17248952513) (lf 17248952513))) (node (node (lf 10404098780955983101962) (lf 8486367048604578218008) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1499315) (lf 136347495612488) (lf 1499315) (lf 1499315)) (node (lf 105784551419033653416149022) (lf 828750302298767380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 1071984267414585406) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732825) (lf 8486367050803601473564) (lf 35736342732825) (lf 35736342732825)) (node (lf 12684976283) (lf 131957099724906) (lf 12684976283) (lf 12684976283)) (node (lf 135805189808295) (lf 855785094336987158) (lf 135805189808295) (lf 135805189808295)) (lf 3277149))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 53330676293649) (lf 1008892084880998428) (lf 53330676293649) (lf 53330676293649)) (node (lf 104466222563498) (lf 5682227753418909384712) (lf 104466222563498) (lf 104466222563498)) (node (lf 9076870068535266164902) (lf 127555698081814) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385035) (lf 85770967367708) (lf 385035) (lf 385035)) (node (lf 10847144912193109417990) (lf 119858310889516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 7674593206973476683784) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192074417) (lf 7674737335355692335136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29138736029701) (lf 14630469643) (lf 29138736029701) (lf 29138736029701)) (node (lf 6936768500368374268044) (lf 1053942375476953142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 7305586270103599759372) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195139) (lf 1044931881982099498) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 83568655663128) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 123152013983816) (lf 1482805) (lf 1482805)) (node (lf 123160269373646) (lf 7305649324896429572116) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162411) (lf 936857580050448454) (lf 3162411) (lf 3162411)))) (node (node (node (lf 89070240874630) (lf 3309935) (lf 89070240874630) (lf 89070240874630)) (node (lf 123708011454621) (lf 8634085118581622439964) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356211759) (lf 828743704423596040) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307900137643) (lf 1071984264730230806) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695879) (lf 11543085067) (lf 1695879) (lf 1695879)) (node (lf 15637880999) (lf 136350985551916) (lf 15637880999) (lf 15637880999)) (node (lf 1477229061658451976) (lf 891813890416492552) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 974899) (lf 1044928583044513828) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 819207) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 8855446061760190873654) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 1044925282898968588) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 7674737344151785357360) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 8634085116382599184408) (lf 1946329101) (lf 1946329101)) (node (lf 30239992635415) (lf 15033172054) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025113761) (lf 101165002588180) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 127558247759960) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 810742495758942252) (lf 11208532131) (lf 11208532131)) (node (lf 175926222913568) (lf 7674521149379438624776) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 101165405241370) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 105562176553024) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432230536) (lf 98962757976116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15906463885) (lf 8191246156226359771144) (lf 15906463885) (lf 15906463885)) (node (lf 7986667575) (lf 936838888352776228) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 702645111464624152) (lf 48929945346069) (lf 48929945346069)) (node (lf 62126769446929) (lf 1008911876090413120) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882121) (lf 127555697999884) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 936857586492899398) (lf 3227925) (lf 3227925))) (node (node (lf 846764701413179532) (lf 7084324429206577840156) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9076626847213796245654) (lf 126458467762266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 7010456384819777716246) (lf 15772442787) (lf 15772442787)) (lf 3162439))) (node (node (node (lf 1400971) (lf 1105931) (lf 1400971) (lf 1400971)) (node (lf 55528894275589) (lf 981879282807144492) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197630113) (lf 7453205256490795139080) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411994831) (lf 747685504979615776) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 136348502523976) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 1080962874132430900) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (node (lf 140754200477880) (lf 1071957877524906022) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715094462601) (lf 810731502521712664) (lf 101715094462601) (lf 101715094462601)) (node (lf 16174817457) (lf 1080969471202197568) (lf 16174817457) (lf 16174817457)) (node (lf 122060489244874) (lf 828744804740546580) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440925) (lf 1071978769453793374) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 98966515908636) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 1080990361923141732) (lf 12416622745) (lf 12416622745)) (node (lf 135805726957799) (lf 738672808166719510) (lf 135805726957799) (lf 135805726957799)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 10469572636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 104465551409306) (lf 6493884492663606050824) (lf 104465551409306) (lf 104465551409306)) (node (lf 16712016103) (lf 7453376400973216923670) (lf 16712016103) (lf 16712016103))) (node (node (lf 647215) (lf 1053928081825431559) (lf 647215) (lf 647215)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 828755799051681800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057856689) (lf 8191291205416773091360) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 1035951068658057312) (lf 10268876947) (lf 10268876947)) (node (lf 8707709974640019669132) (lf 1008906378532274230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948559) (lf 828747003226963980) (lf 16174948559) (lf 16174948559)) (node (lf 3293443) (lf 101166478983210) (lf 3293443) (lf 3293443))) (node (node (lf 10671579283) (lf 1116976278525247512) (lf 10671579283) (lf 10671579283)) (node (lf 1387137825643986964) (lf 136347495727176) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123160269275294) (lf 7305658332095684329492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 127556637098054) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 1035913683048103964) (lf 123708011454609) (lf 123708011454609)) (node (lf 1432179319744348190) (lf 666607517547266056) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 129207851638955) (lf 720660608680460314) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 1080962875676033076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15637815461) (lf 819754094939258932) (lf 15637815461) (lf 15637815461)) (node (lf 12175328513094792527882) (lf 999900281473581064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 15435874315) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040468655) (lf 1080963973644058678) (lf 16040468655) (lf 16040468655)) (node (lf 48934106587159) (lf 747674509863337996) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244301) (lf 909823887658270768) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 1035911484024848408) (lf 103914654638235) (lf 103914654638235)) (node (lf 11437512784544503578646) (lf 819286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709957996704) (lf 7453376399873705295892) (lf 123709957996704) (lf 123709957996704)) (lf 3522871))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 8781325793804024987656) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856897103) (lf 7674737332057157451802) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715081) (lf 105559827677195) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 98962758090804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941645) (lf 936823495189987336) (lf 1941645) (lf 1941645)) (node (lf 136356019617974) (lf 1071984265669754916) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 18143619751945) (lf 9150287705672744402968) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702701) (lf 1080969471202082880) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 891789697939456012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 8264916049926136627228) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 1035951066443448416) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542244) (lf 8191048005539336503318) (lf 195719848542244) (lf 195719848542244)) (lf 3293511))) (node (node (node (lf 9887580933094851559428) (lf 864774700399067160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611185315) (lf 1116987273641525292) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933327044768) (lf 1044923083607244808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8855513644349823500462) (lf 8191120068630932701216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 123154362794070) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 9150639001836842729524) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 7674737338654227218470) (lf 2105533) (lf 2105533))) (node (node (lf 6789122479188201341064) (lf 819738700836945944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 9150639008433912496192) (lf 1466419) (lf 1466419)) (node (lf 999919527894007962) (lf 675621313871790100) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 891817185730150462) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 819740900799725596) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 16107044964) (lf 16711688377) (lf 16711688377)) (node (lf 128108608413863) (lf 6494019608349008805910) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 1053928081825906716) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548445) (lf 7674476113383164837896) (lf 1548445) (lf 1548445)) (node (lf 61030076801067) (lf 1044943975268007958) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302673) (lf 810742499986800684) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 11543543852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457663250566) (lf 7010555456314998652936) (lf 126457663250566) (lf 126457663250566)) (node (lf 141303419117745) (lf 1071944679627096096) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537345173) (lf 15033171979) (lf 10537345173) (lf 10537345173)) (node (lf 3288719399) (lf 12214517814) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 8781343810401557757964) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 891806190613872682) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1053925882802651160) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 15704342600) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690018385) (lf 828755799856988180) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 1071984267951456326) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 8265006124671624773776) (lf 10469802012) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819292335) (lf 5682272789415183171592) (lf 12819292335) (lf 12819292335)) (node (lf 1062978719843958954) (lf 7305658335394219212826) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 100064618528822) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 864790090273521716) (lf 12416589961) (lf 12416589961)) (node (lf 15772278987) (lf 7453340364479616499720) (lf 15772278987) (lf 15772278987)) (node (lf 1728691) (lf 999900283352629284) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 16107233392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 8855491097756464660534) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1044928581433901068) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 1071953475720118320) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 8634112137980363456536) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802505339063) (lf 16107044950) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 1044943975133790228) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 83572548509830) (lf 94567060045835) (lf 83572548509830) (lf 83572548509830)) (node (lf 15235113123) (lf 8633895976193365557292) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 828747002958528520) (lf 141300197744817) (lf 141300197744817)) (node (lf 110620845065368920025317422) (lf 1071941381092212762) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 1053947873035026443) (lf 14027071633) (lf 14027071633)) (node (lf 11611234467) (lf 981883681524891700) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 127552476348424) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 792724799788285990) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454868) (lf 774702703623634968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 936825694213242892) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 114361558040656) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 15033204832) (lf 106115288719513) (lf 106115288719513)) (node (lf 56631493189671) (lf 7305631311597431685142) (lf 56631493189671) (lf 56631493189671)) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 1080947482513244184) (lf 95118293082253) (lf 95118293082253)) (node (lf 98967590576290) (lf 1035922479141011500) (lf 98967590576290) (lf 98967590576290)) (node (lf 6644359235) (lf 7305649318299359805448) (lf 6644359235) (lf 6644359235)) (node (lf 1974385) (lf 1044931881311010848) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510409228) (lf 864791189785149494) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 666609716570521612) (lf 14966972615) (lf 14966972615)) (node (lf 17249018081) (lf 909818390100131878) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302635278472) (lf 100065759117336) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482931) (lf 123151745466440) (lf 1482931) (lf 1482931)) (node (lf 191321466421276) (lf 693635712381304852) (lf 191321466421276) (lf 191321466421276)) (node (lf 3227941) (lf 936853182003937342) (lf 3227941) (lf 3227941))) (node (node (lf 35736342749213) (lf 100066027552796) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819341483) (lf 131956831289446) (lf 12819341483) (lf 12819341483)) (node (lf 135805726941383) (lf 792716003695263766) (lf 135805726941383) (lf 135805726941383)) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 9150566931048665137180) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685058221) (lf 5903624711100845686792) (lf 12685058221) (lf 12685058221)) (node (lf 1630363545428901930) (lf 8191291199919214952470) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 1008900883859898412) (lf 1433739) (lf 1433739)) (node (lf 12416589991) (lf 9150638997438796218412) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 792708307113869320) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445818464107209818288) (lf 747687704002871332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238247673875) (lf 131950455947364) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8191075021639542636556) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 101166881636400) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 8634058094784834912280) (lf 15944730714125) (lf 15944730714125)) (node (lf 846777897163571348) (lf 1053962166686400598) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510288929) (lf 8781442893991406600212) (lf 6510288929) (lf 6510288929)) (node (lf 3309873) (lf 999913472794493008) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 128653330300956) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 828744803935240200) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726061) (lf 7453277323980437848090) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 1080963975187660854) (lf 5435957257) (lf 5435957257)) (node (lf 828759099600830600) (lf 105565196386356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712331) (lf 8781505937789120135176) (lf 1712331) (lf 1712331)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 6346382606463792283672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 1044931879968833548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 104465953390654) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 128653061865496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 135802505322647) (lf 9150593986731289870426) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 1044949472692011028) (lf 7181492323) (lf 7181492323)) (lf 3473729))) (node (node (node (lf 352267) (lf 9060401163) (lf 352267) (lf 352267)) (node (lf 55528357404707) (lf 864785691287486508) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557105825) (lf 1044919785072312328) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192090831) (lf 8191093047033168429088) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 12885426187) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 8855446060660679245876) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 5534689831825006821388) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 936849888703545382) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766673) (lf 8855446067257749012544) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 1071984264059142156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 122058139484248) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 810733699665920028) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 128657893703776) (lf 136901614297241) (lf 136901614297241)) (node (lf 13208400242012121219110) (lf 6272631657866327261206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363))) (node (node (node (lf 774704907479523466) (lf 774704900767711243) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 56628540203047) (lf 8265123224305089069100) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 6494001586253917896712) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723467824) (lf 999900283084193824) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 15944596496403) (lf 1035947770123173978) (lf 15944596496403) (lf 15944596496403)) (node (lf 95119232770189) (lf 8855301946572114755638) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 5903633720499123699724) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 1071947978161979430) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 8633941001194523066392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388643) (lf 704584) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393488019486) (lf 7305631310497920057364) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227943) (lf 909835982286176326) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 8633941003393546321948) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819259563) (lf 136355146301546) (lf 12819259563) (lf 12819259563)) (node (lf 9076870068535266394310) (lf 891813891356016662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 85768618442780) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466222563482) (lf 5903588682303826657288) (lf 104466222563482) (lf 104466222563482)) (node (lf 9076870067985174806694) (lf 7305766419586253045782) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385031) (lf 1008892087498440732) (lf 385031) (lf 385031)) (node (lf 88859811120685952352403462) (lf 1008900881242652716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 747672310840082440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419363537) (lf 891800693055733792) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83417800140907063963435012) (lf 14630871130) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 1080963973643829302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716473473078771728) (lf 675616915825278988) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3219847) (lf 891813892698193962) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 1008889885857742872) (lf 10537361555) (lf 10537361555)) (node (lf 29140480991253) (lf 1035951066443415624) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 6272640663966070390804) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8191291226307494019142) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 8855446047466539712540) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356211743) (lf 7010429355525432049672) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407411962059) (lf 6051252716781923729434) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 864790093561856052) (lf 1433759) (lf 1433759)) (node (lf 15637733513) (lf 7084369478396991160372) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 909828288926007304) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7305703376888051138596) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 819211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 891809489148756016) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 8855446045267516456984) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638307581975) (lf 126450683117654) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345490593) (lf 127555698065428) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506485) (lf 1071978764487606360) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 11476967587) (lf 810742497637990444) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421881) (lf 675614716802023432) (lf 106115691421881) (lf 106115691421881)) (node (lf 62129856929895) (lf 999900282681540634) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 105562176667712) (lf 10805715085) (lf 10805715085)) (node (lf 1044936280432214152) (lf 1035926877187407924) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1941713) (lf 1044943974328483848) (lf 1941713) (lf 1941713)) (node (lf 16712130791) (lf 999889283538681892) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 8486204919017992585240) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681342992) (lf 105559827857472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 7305766414088694906892) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 108863999901766) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 774704902646890524) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 128657491050586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128658297348258) (lf 7305604289999667413014) (lf 128658297348258) (lf 128658297348258)) (lf 3211591))) (node (node (node (lf 1663115) (lf 702645113813434392) (lf 1663115) (lf 1663115)) (node (lf 10773132750418740527108) (lf 1008900880974020652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7121298999747529801888) (lf 7674566185375712411656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411994799) (lf 1044926383752790048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 1105992) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 12080414772) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (node (lf 136905708339384) (lf 7305766428382346068006) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88520954912905) (lf 8486313005409049673752) (lf 88520954912905) (lf 88520954912905)) (node (lf 16174686353) (lf 12885721152) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 7010438369321756573716) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 130857454469230) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 819740898920677404) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 15435874404) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777095) (lf 828753600967917590) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 1008892084881113116) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581245) (lf 828739306377019400) (lf 1581245) (lf 1581245)) (node (lf 16712081641) (lf 7674737329858134196246) (lf 16712081641) (lf 16712081641))) (node (node (lf 81605370723245044590002182) (lf 1053928081825431563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 13826056326) (lf 7305676339897124077576) (lf 13826056326) (lf 13826056326)) (node (lf 132507057660081) (lf 1044949473497317408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537312403) (lf 1080987063388209159) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488437388) (lf 100062269718582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 7305604284502109274124) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 127555698245674) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 10201137176) (lf 14698143899) (lf 14698143899)) (node (lf 169328347742228) (lf 819272) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610177917086) (lf 7453232284685629177876) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440941) (lf 1071965570348023878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1053928081826021404) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575607) (lf 8191020976244990836744) (lf 12953575607) (lf 12953575607)) (node (lf 1071986469458690250) (lf 7305649328194964455450) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 1187857) (lf 1187857)) (node (lf 12416491657) (lf 8486322028001467220020) (lf 12416491657) (lf 12416491657)) (node (lf 12175328519692063694858) (lf 127555697967112) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1117021359509012586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 12214632502) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 828755799320117260) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 936845485422542896) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 1053925882802765848) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512780695877238806) (lf 15435874390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668512) (lf 7674737328758622568468) (lf 140752589668512) (lf 140752589668512)) (lf 3211583))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013854883) (lf 819749695013699628) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 5903651732698609958920) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856897071) (lf 891797394520850458) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456905) (lf 105562445217856) (lf 11879456905) (lf 11879456905)) (node (lf 10994736874783047434250) (lf 1035926877187522612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129756332376204) (lf 8191291192222633558024) (lf 129756332376204) (lf 129756332376204)) (node (lf 2039929) (lf 828755801064947750) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 85772107743256) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 12885606464) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 8191246158425383026700) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 936859785516154954) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974297) (lf 1053965465221365856) (lf 101717107974297) (lf 101717107974297)) (node (lf 195719848542244) (lf 6272613643467817746454) (lf 195719848542244) (lf 195719848542244)) (lf 3342663))) (node (node (node (lf 9887652990688889487364) (lf 83571943997464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148056227) (lf 11543314476) (lf 12148056227) (lf 12148056227)) (node (lf 9445602263833815416992) (lf 6272631650169745866760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1080995317913600174) (lf 7305703374689027883040) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10403111059) (lf 6711590923) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510458404) (lf 128654940913716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 891803991590617126) (lf 1941693) (lf 1941693))) (node (node (lf 720660063086346376) (lf 819738701776470040) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 128655746220096) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 8781325800401094754324) (lf 794715) (lf 794715)) (node (lf 3326241) (lf 8191246185913173721150) (lf 3326241) (lf 3326241))) (node (node (lf 14966841503) (lf 8486322014807327686684) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 16643981412) (lf 136902151184537) (lf 136902151184537)) (node (lf 131407143526599) (lf 7453250300183650320406) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 1116978477548617756) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559221) (lf 630578720528236552) (lf 12953559221) (lf 12953559221)) (node (lf 61030076604459) (lf 8781541974282720559126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 819749699241558060) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 8634112148975479734316) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 7305703361494888349704) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445818464107210014928) (lf 1071984265401319456) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147957909) (lf 15033524320) (lf 12147957909) (lf 12147957909)) (node (lf 4228259887) (lf 8265123229802647207990) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 7305631306099873546252) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 1044943976610185258) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1080947480969527320) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 16107044936) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690018337) (lf 7453250299084138692628) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 936859779073704010) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 8265006124671624741008) (lf 8634112140179386712092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819292319) (lf 5903633718300100444168) (lf 12819292319) (lf 12819292319)) (node (lf 1071985919098699946) (lf 747682206444732442) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 100061329932299) (lf 5435957261) (lf 5435957261)) (node (lf 15637881009) (lf 864790091213045812) (lf 15637881009) (lf 15637881009)) (node (lf 15772377291) (lf 7674701293364533772296) (lf 15772377291) (lf 15772377291)) (node (lf 135255098540210) (lf 127555698196516) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 711652314142883974) (lf 16644104312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 828759097855049740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 1071984266475061296) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638229) (lf 8855473066865280729112) (lf 103914654638229) (lf 103914654638229)) (node (lf 101717107859607) (lf 16643981398) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 8781541973183208931348) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 1138699) (lf 100064618266635) (lf 1138699) (lf 1138699)) (node (lf 8338730055520019054755) (lf 8855256905078282829868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 7305604282303086018568) (lf 141300197744801) (lf 141300197744801)) (node (lf 13503521126143398363182) (lf 7305649331493499338784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 1080969472745799744) (lf 14027202705) (lf 14027202705)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 1071931485487562760) (lf 6376005711) (lf 6376005711)) (node (lf 25233924184) (lf 855785095410728998) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573015638421454856) (lf 8264916047727113371672) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953460909) (lf 1008911876358930496) (lf 12953460909) (lf 12953460909)) (node (lf 6376087627) (lf 999876089399148556) (lf 6376087627) (lf 6376087627)) (node (lf 3162395) (lf 999913478834339920) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 8634112177562782056544) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 720658409657204758) (lf 61029808136231) (lf 61029808136231)) (lf 3490121))) (node (node (node (lf 10537279629) (lf 1116976279532273688) (lf 10537279629) (lf 10537279629)) (node (lf 1368103) (lf 1080958476085805100) (lf 1368103) (lf 1368103)) (node (lf 11880144581317376917571) (lf 7453223270889304653832) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 62129856716849) (lf 891813892027105312) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 8265006136212335362102) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 936839987864404006) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302635262088) (lf 864774697110732824) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 6711590984) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 6125039689778361270292) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 999903577189843006) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749209) (lf 864776896133988380) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819341467) (lf 136354877866086) (lf 12819341467) (lf 12819341467)) (node (lf 135805726941351) (lf 8191147084731138834454) (lf 135805726941351) (lf 135805726941351)) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 123705863938201) (lf 119857237147676) (lf 123705863938201) (lf 123705863938201)) (node (lf 12685058205) (lf 6051198663690790535176) (lf 12685058205) (lf 12685058205)) (node (lf 1630361895557480490) (lf 999881586957287446) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 94567328940076) (lf 1695883) (lf 1695883)) (node (lf 11879637129) (lf 128654404042796) (lf 11879637129) (lf 11879637129)) (node (lf 1477229061658452038) (lf 8191147077034557440008) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 9445818464106941382832) (lf 7305676355290286866468) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 30238650343447) (lf 131948912345099) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 1008906378800791606) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 1044923083875680268) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 999900284157935664) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 119856968712216) (lf 18143888187405) (lf 18143888187405)) (node (lf 828761849185206420) (lf 14630469718) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287299617) (lf 891813891221798932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 127557308186704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 9150666010240467468316) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 7010438362724686807048) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974509) (lf 792718202718519322) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 12214255623) (lf 3288604689) (lf 3288604689)) (node (lf 1044936280432230564) (lf 98961818452020) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027415693) (lf 7453376393276635529224) (lf 14027415693) (lf 14027415693)) (node (lf 8121147447) (lf 891802892078989348) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 105558888218688) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348809) (lf 891813890684928012) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 999903583229689918) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413228692) (lf 131951596797976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7010591510958326464662) (lf 123159932829786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 999880487445659668) (lf 7181459523) (lf 7181459523)) (lf 3522881))) (node (node (node (lf 614411) (lf 123154362793995) (lf 614411) (lf 614411)) (node (lf 55528894275619) (lf 864785692227010604) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 6493974564656153624584) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192090799) (lf 1044925284241145888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 9060401224) (lf 1812111379) (lf 1812111379)) (node (lf 15772016811) (lf 9150593965840568942644) (lf 15772016811) (lf 15772016811)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 101166210547750) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 6715425574329711493144) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 9150593972437638709312) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066955) (lf 5903633724897170210836) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 15570763864) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 810733701544968220) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 131956428636256) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238163494748198) (lf 6493992586751244533782) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260747))) (node (node (node (lf 253969) (lf 810733703893778460) (lf 253969) (lf 253969)) (node (lf 10846928735012479320070) (lf 8486484153190006341676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 828753600028393480) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192107241) (lf 127555698163744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29138736029715) (lf 1117012563415990362) (lf 29138736029715) (lf 29138736029715)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 6051207673089068548108) (lf 62127843434569) (lf 62127843434569)) (node (lf 1157561459784024256) (lf 1071984265803972646) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10404368998033136959498) (lf 8855301930079440338968) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12282388627) (lf 1035947767908483144) (lf 12282388627) (lf 12282388627)) (node (lf 12913148743045081579550) (lf 7453205263087864905748) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260711) (lf 8191264204709729747014) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819259547) (lf 136355548954736) (lf 12819259547) (lf 12819259547)) (node (lf 9076870068535266394278) (lf 936849887629803542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 1035913683047874588) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466222497946) (lf 6051162634893771505672) (lf 104466222497946) (lf 104466222497946)) (node (lf 136905372803303) (lf 855766398478565398) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 385055) (lf 85770967482396) (lf 385055) (lf 385055)) (node (lf 11745419427) (lf 8486511174787770613804) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 8191102041038283653128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507191877809) (lf 1044943975939096608) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182728842672787832836) (lf 123154362826848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8707655931444491223180) (lf 12214403126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 6125012663782550487052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227907) (lf 909828291207708714) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 83569595187224) (lf 120407060603027) (lf 120407060603027)) (node (lf 169328347856932) (lf 1117015860944044104) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269373598) (lf 6494001592850987663380) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244331) (lf 1044949476047454278) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 9150593952646429409308) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732417495893667069982) (lf 7305577260705321746440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 98965106901044) (lf 1695903) (lf 1695903)) (node (lf 12416589989) (lf 819754093999734836) (lf 12416589989) (lf 12416589989)) (node (lf 58829174300739) (lf 936849886690279432) (lf 58829174300739) (lf 58829174300739)) (node (lf 1666396739890462770) (lf 792723700276658212) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 1138788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 1035927976699265078) (lf 11879702695) (lf 11879702695)) (node (lf 1728661) (lf 7305658327697637818380) (lf 1728661) (lf 1728661)) (node (lf 3178765) (lf 8191246178216592326704) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 9150593950447406153752) (lf 88521223397525) (lf 88521223397525)) (node (lf 65424633159703) (lf 128649974808662) (lf 65424633159703) (lf 65424633159703)) (node (lf 141302345375905) (lf 1071957876316946452) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 130857453863000) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 8486313016404165951532) (lf 12013838499) (lf 12013838499)) (node (lf 106115691421873) (lf 8191029983444245594120) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856929871) (lf 8191210137324945391642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 1116991671688036404) (lf 1400875) (lf 1400875)) (node (lf 1712269) (lf 909801897425715208) (lf 1712269) (lf 1712269)) (node (lf 16712130743) (lf 127554355396644) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233367) (lf 8633778871607937433624) (lf 48930482233367) (lf 48930482233367)) (node (lf 11216124826914795126800) (lf 1035933474257289280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 7453376395475658784780) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 774704903586414620) (lf 2214846491) (lf 2214846491)) (node (lf 9076653868811560468630) (lf 131956025983066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23891583074) (lf 7453178242589612261398) (lf 23891583074) (lf 23891583074)) (lf 3227975))) (node (node (node (lf 1155085) (lf 774702707851493400) (lf 1155085) (lf 1155085)) (node (lf 10773348923200854310916) (lf 1035922479140896812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 720650713075810312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080995317913796814) (lf 7305676353091263610912) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094675) (lf 1138760) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131661) (lf 8855473082258443518004) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (node (lf 140754200363192) (lf 855775194571587622) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 101715631349909) (lf 98966247473176) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607889) (lf 8634112159970596012096) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489179290) (lf 7305586274501646270484) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 7453376422963449479230) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 1080992560946430052) (lf 136901614280857) (lf 136901614280857)) (node (lf 131407277777063) (lf 7305658333195195957270) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 85768618557468) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548469) (lf 7305541231908302716936) (lf 1548469) (lf 1548469)) (node (lf 136355549880550) (lf 891795195497594902) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 15503646887) (lf 1035922479141126188) (lf 15503646887) (lf 15503646887)) (node (lf 126457663250566) (lf 7674611221371986198536) (lf 126457663250566) (lf 126457663250566)) (node (lf 141303419314385) (lf 999887084515426336) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 1117015861950873696) (lf 12147925139) (lf 12147925139)) (node (lf 1433647) (lf 1053942375477067830) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 7453178237092054122508) (lf 16175079633) (lf 16175079633)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1008889885857857560) (lf 14698111123) (lf 14698111123)) (node (lf 101716973740181) (lf 15435874376) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 8781397857995132813332) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 1044957172628963398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 1080949679992897564) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575599) (lf 1044916486537379848) (lf 12953575599) (lf 12953575599)) (node (lf 1071986469458690218) (lf 738675007189975066) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 12080021515) (lf 1140957193) (lf 1140957193)) (node (lf 15637880997) (lf 8855256909476329340980) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385788735498) (lf 1071957875511640072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 936849888569327652) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 15704342539) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 8634112154473037873206) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 7305676342096147333132) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 999895880608448560) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 1080947480969642008) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015777091751) (lf 1117021358502264918) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564843680) (lf 891794095985967124) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244351))) (node (node (node (lf 9740205143287027277830) (lf 3383707) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15235080355) (lf 819749696892747820) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744825) (lf 6051225685288554807304) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076833871) (lf 1044943975536443418) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940553) (lf 1035933476472012864) (lf 14026940553) (lf 14026940553)) (node (lf 11745468587) (lf 1080962874132316212) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1044949471886704648) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 6715389545532692463640) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460911) (lf 981890278594658368) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 1044943974596919308) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 111063023157322) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 1080987063388242016) (lf 136901614297269) (lf 136901614297269)) (node (lf 23891583012) (lf 6493974572352735019030) (lf 23891583012) (lf 23891583012)) (lf 3408201))) (node (node (node (lf 9887652997286160605194) (lf 83571944112152) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 99517413499043) (lf 1008900880974135340) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 6493992579054663139336) (lf 5033746499) (lf 5033746499)) (node (lf 1080995317645164718) (lf 792721501253402656) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 126452897726550) (lf 12013723795) (lf 12013723795)) (node (lf 1351106279510458380) (lf 131953475846196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (node (lf 17181802684) (lf 8191246172719034187814) (lf 17181802684) (lf 17181802684))) (node (node (lf 828750302635278484) (lf 8633895965198249279512) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187603) (lf 131954281152576) (lf 3557187603) (lf 3557187603)) (node (lf 745501) (lf 6125012668180596998164) (lf 745501) (lf 745501)) (node (lf 3178789) (lf 1044943977952362558) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104918) (lf 8633895967397272535068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 8855491124144743727206) (lf 16711622809) (lf 16711622809)) (node (lf 131407143526567) (lf 828759098526138390) (lf 131407143526567) (lf 131407143526567)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 10469687324) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559213) (lf 5534689829625983565832) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545429098570) (lf 909809594007109654) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 94567328710700) (lf 1695889) (lf 1695889)) (node (lf 12416508069) (lf 9150620983040286703660) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 7453277314084833198088) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107210014896) (lf 828753601907441700) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147990677) (lf 128649974808587) (lf 12147990677) (lf 12147990677)) (node (lf 7449485359) (lf 981884781036519478) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 7453205258689818394636) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3514795) (lf 891813893100847152) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1116976278525362200) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996881045) (lf 16643981384) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332689952801) (lf 7305703368091958116372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 999910174259609674) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 8265006124671490523280) (lf 126454307012636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 864796144030826654) (lf 6051207670890045292552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175177963) (lf 7453250302382673575962) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731785) (lf 1008906381149601846) (lf 2214731785) (lf 2214731785)) (node (lf 15637815433) (lf 8486367063997741006900) (lf 15637815433) (lf 15637815433)) (node (lf 129207314800843) (lf 855758701897170952) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 7305766427282834440228) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 16643981323) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040583343) (lf 9150666024534118629430) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 7305703363693911605260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638221) (lf 126454038577176) (lf 103914654638221) (lf 103914654638221)) (node (lf 135802102669479) (lf 1008926170010091610) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 8781559987581718446100) (lf 7181475939) (lf 7181475939)) (lf 3408193))) (node (node (node (lf 106507) (lf 105562176487435) (lf 106507) (lf 106507)) (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 7453178234893030866952) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503516619794991923246) (lf 7453223284083444187168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7674638256168252833928) (lf 1116998269764829248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15772000427) (lf 1008905279289163828) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 1044957168468213768) (lf 7449747535) (lf 7449747535)) (node (lf 141303956300009) (lf 891813892429758502) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10330573015638421438472) (lf 774702705502683160) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11879686289) (lf 8486511185782886891584) (lf 11879686289) (lf 11879686289)) (node (lf 6376087579) (lf 127552744783884) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 127557308973136) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 6715425576528734748700) (lf 6375596055) (lf 6375596055)) (node (lf 12416639129) (lf 126458870415456) (lf 12416639129) (lf 12416639129)) (node (lf 65427854647335) (lf 8191075027137100775446) (lf 65427854647335) (lf 65427854647335)) (lf 3162443))) (node (node (node (lf 11611021453) (lf 10201653272) (lf 11611021453) (lf 11611021453)) (node (lf 30239724199971) (lf 1116987273641639980) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 7674584199774221926408) (lf 1630279) (lf 1630279)) (node (lf 202317723713616) (lf 936849888300892192) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 864791190724673590) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1044916486805815308) (lf 16040845519) (lf 16040845519)) (node (lf 17248952545) (lf 999890383050309670) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 864774698050256920) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 128649974693960) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 6272613642368306118676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 127556100227134) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293663) (lf 864776897073512476) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685041819) (lf 9150666053121420951658) (lf 12685041819) (lf 12685041819)) (node (lf 131407143297191) (lf 1044931880639922198) (lf 131407143297191) (lf 131407143297191)) (lf 3342681)))) (node (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 106113677893777) (lf 1008892085149630492) (lf 106113677893777) (lf 106113677893777)) (node (lf 12684992669) (lf 6124985639985762959368) (lf 12684992669) (lf 12684992669)) (node (lf 131407546245347) (lf 127553415872534) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1302663) (lf 1053936877918584843) (lf 1302663) (lf 1302663)) (node (lf 15637815463) (lf 9150666019036560490540) (lf 15637815463) (lf 15637815463)) (node (lf 1477224663142154248) (lf 8781442887394336833544) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9445818463007429755056) (lf 7453250307880231714852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47830836387863) (lf 131950724382820) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 8486511180285328752694) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 6272631652368769122316) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 127555698294832) (lf 3227913) (lf 3227913))) (node (node (lf 2214830101) (lf 1008889886126374936) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 123152013983830) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12986944728738332016672) (lf 909828289731313684) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391797) (lf 1071971067906162768) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 131951865233436) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 7305586267904576503816) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175177901) (lf 891813891624452122) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 1044931881714614408) (lf 981883680853655604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1941707) (lf 7674737322161552801800) (lf 1941707) (lf 1941707)) (node (lf 7986798679) (lf 8191246171619522560036) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 702645109585575960) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605713) (lf 1008911876090298432) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769431) (lf 936849886958714892) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 127556101013566) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413228684) (lf 136349643374616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653869361651925158) (lf 1053962166686482522) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 127553281654804) (lf 15772475619) (lf 15772475619)) (lf 3547567))) (node (node (node (lf 1155211) (lf 126452897726475) (lf 1155211) (lf 1155211)) (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 828750301493461000) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192058063) (lf 828753601639006240) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812127763) (lf 123154362794056) (lf 1812127763) (lf 1812127763)) (node (lf 15771984035) (lf 123157382692916) (lf 15771984035) (lf 15771984035)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477928) (lf 999900283486847014) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88520954929289) (lf 810731500642664472) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 123158187999296) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066907) (lf 6124994653782087483412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 130854232637528) (lf 3326235) (lf 3326235))) (node (node (lf 12819112095) (lf 8855247889082935050268) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 136354475212896) (lf 106115288703129) (lf 106115288703129)) (node (lf 131407277777123) (lf 828752501456273430) (lf 131407277777123) (lf 131407277777123)) (lf 3293515))) (node (node (node (lf 647185) (lf 810733704162213916) (lf 647185) (lf 647185)) (node (lf 10847144907794593103878) (lf 8634058105779951190060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 7305658325498614562824) (lf 56630151028807) (lf 56630151028807)) (node (lf 141303419363561) (lf 1071957877122252832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 1117012563684425818) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390243469) (lf 100061330079798) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 6272568601973985820684) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162371) (lf 7305703380186586021930) (lf 3162371) (lf 3162371))) (node (node (lf 87421711769747) (lf 9150449835259330035736) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466531) (lf 1053962166686400584) (lf 1466531) (lf 1466531)) (node (lf 123710025195727) (lf 720657310145576980) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 1044946177512521798) (lf 3309863) (lf 3309863))) (node (node (lf 35736342700049) (lf 9150449837458353291292) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819194011) (lf 5460866824533992112136) (lf 12819194011) (lf 12819194011)) (node (lf 8781695141208057757862) (lf 101165136805910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p34158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423a889c037074a41ba888c0d509ce02aa887c0d5221b13a4055506ba0d601b21a7c34f0155442e1a880aaa21310ec10247458e8a212439f8106a1bb016c84e4733811a437439951078f861c6a387c03300ba1c3c872482f905e1efc3de8442a20b1d5c3e2510387ae0efa249c03f0bd6124a419c5d91066205a880c05f00ca133285ed0bd041541be837808ca08f0c6482350ff8f8a1f6642587d8a1fb018c19280aaa1f700cc046873310921c6c025800721ad0d7e1af80aaa1e7163c2805071811a41c409347c780be133239bc08d0e661cdc42488390e361f1c87984848973019425c50f98fc6140287bc03f064e02aa876c1d100b243b287ac6750a0543ce004804aa1e313a42c650ef874a415a876c0df074a4272875c02500d943a638f8786a1cb1344019846f21c9439e01990e5892e121a871d06b00d14136826808c8e7b1cf404650e1811a1ccc424871b0095437e0198145024d3f462cb8fd0a1bb21243f18502a1b71c7c3f350d98e660232820d0410691435e824827e8f631ec40464833909a20cc35350b7a16e1dfa868c03321a1435638f8796a1a702dc027c033009d43460148046a19f051405b831320ad433621d8348a197165c2835057806641fc3fe877f04fa00440039056a0ff00cc391874d20fd41be83782828f631ce441087b08e130234384820aa1931d243ac505b802e023482d87028f131ff43c450c7865619c23aec1d100b21d72862c24506111f363da87cc8ebb109c0bc87b30ffa1d72835d06b01191cd639a808ca0bb023482e81789fa302342838fd10e65430e8598442a183428410250bf8e3e1caa164c05b059142f63a48768a1771fac3da8730a1731e2485bc7fd0e5d01ee02f80c705fe01ea85ac2290b6142ce41f87b88e1b1c343f54ffd8ffa1c2a41fc841107d1cee39d808c8f071e0c7fe8344a16340d41c350af8ada2f6a834c0c520d142b627580aaa157030c3bb50a98126026403d50a785964296046905b0f09428e42487828ef720e43bd50a18ed21c7e41c871ea12b00dc84a509f828a081284ec035011a41c4096509b80ae0bac0365099a06a1b4284bc78520f20d1a84ac027008d40de81b86d08e53212c3945043a0860d1a827c6a7209e2022841c05b006e08fc84182cb0ef2424e4258784a0df41bc3bd5091806e420a847c1c7032e4236046806b20d71ccc42487268eef017c03d470f8f9a1c36046870f0e791c063bb877f0e021c3438d87cb20d5422e39b808ca0d741ac0255089811a121c39b908790721f1a842c77f0ffa1f2a841c23f04fd42062378533091541fe0238005024941f6034834520f71ca483cc84b0f2941de032907589ca02aa839d071011941b6836808c8e9320e43a450718e9241be41c8736a0db1ce47f881248f371c343cd506b8012121a834c05f036601ea833c8490e891c1601a8704a0cb00d401480b7028a418e023903f811a40fc38d475b90421d6a829d0530eed41860e78124a0bf21243bb475790961d5a3e1c8490f8541763ab905b90961cd282cc765040d4136826873a8e1340fc3b2470581be023439987350e6e1c0438287090eca1d5c3a4820702f615dc093474b8e9620843be5057824a011c82ac74520a7212438d505190961d02827c84f10613f9e0328fe6a09b09f4825c70d0efd206e426881aa0931dfc046870d0e75411e11f827ca08b0d14821c08d20831e4c81fc8490e6520ae1ec86e08e2b1c54415503d89e616323d5c4f30b511c6638c87aa849b093412786b4a0771ae436750398da640de1c49035907a1e7e426879e8e2720fc38987b9087940ce19d843c8a6b1afc2408534a0630dc41cd502f8a4214a2388c7110f3e0e24816c0f90a5140ae36386f507aa1b8a80dc6f1203540a67f5802287cf104c08883e6a04f080421f47a9909e1ea2812c0a90b150f9e1b983e70735408e0fe843ea043044c294501d881e0f8c80e501f86da0e2280ec373022a0e6a3a9c12107551c5e38b8752a037181c36f47ed909e1fb280cc405080e0dfc1705017a0261ad23d0c76306cf21043d0435386ce0d4c05550158cfa1bba809c0210b89404603a8221037d403e129833105c140361a181ff0885402e19682e0a0131bcc36f5007848e09142045005880a10240318245065e0b821c8c39101d20462801c3dd082a0e62800c6f30dcd3ffe3bb8ffd90921e4a7fdc41108113fe620b86ee9fef1254662448d808212327fac03b019605940294ff38f923fc6410874a891f123c2f0c5e10bd21ad27f7c40f06e60e627f6c09d0146008a7f5c24704921ad27f4c04109da12327f3c4ef09713f9627b80aa9fc707842c24fe18dea1b9a7efc6c50dc93f762688504846f032c0ee815f045d08c611b809304613f6e2d18fd989d2145a7ebc0a504653f5622d8fd381a20da27e8c8490fc53f3e195866e9f9b169c3774fcb8b421bba7e4c4e70b0f010424745838b0e029c2c14fc783c2168c27485889f8b00ec06780529f87139c2464fc18c823efe20f86ee9f7b10643774fbb8da217247dcc83d101721344054fb78c821bba7dac6b30d56078c0f283c09f671bcc7d8c3db0dc53ebe07a81909f5b1af43694b438a46008a59fc3410cf52cf6125832d05252c2e585853f0a862cfa585cb3d0a922d0a580cb0115fe15245854b018a7e150c5804fab86820bb27d4c4810939) (ReplayFast.packedGroup 6 0x475e12282e0a3ab017402d861c907f20fc40e51d386aa119a8e8c4e90a2a02aa30ec5b70c39391e01b87cb210e412c845800d04fd382602e84dd0fad372e02f80c50155370e6e181cf1c11370e6e58dc303ae391a6e5c1d503a207646e5518981a64622704c1d303a2382265dc487220e012a64fccbb19260c8c64f51cf83c2034c8864ff3806a14cc41b8ff3025947360ce8068a39716fc3164cbb862e0c5465d4d17a20e0122631d1cb18c602bc68b51cb816e02c4608513181da44c28e4c55f1f5d471e04b8095228a16fc336516780d2459c10351c58876072c86051c387ae04ea8e0c1d5074a049284bc2e5047a425a826c059006e0c7c0e8904ca37f077c11a51bd83da162a8ddc079037d17ce2e180228bdb17b42f986b4a373154c2c651b78a4215a28dac5c50d6941f683e9090a3670ca41b451b183be08b282ec05b06364172852c05b063642928d7d05304fd46b61d280db208e1d2c092445b9f9a08c2229c46308b61bba223c44708a61bba8d5c577040d46a611d90d120a609f28d3c371073146962798586a34713543eb51a1807a07a4055519f8b4608d28cec319228d43368668048a337057408c519982c208b28cbc6390c6546560cd806aa2ff10dc209917ea3270c6411f805b006e42928c8c72700d5446601e91188d1b1a4c34686eea31f16d42e6518d815e0094023518b8aa605f28c4c5a30465461e06f8178a30b07440bc5183874210da8c0c43722ff0de4204517d886202aa8bdc32903da443a8bcc63d0ddd45de0f68fe4a2eb19bc33691738b7e18ca8b8c59d0a0145be32d80aaa2db039409d516b8ba2161a8b4c06b22cf1ca43b347c189ee451223ac4750f813f9619b8fe4a2cb18dc3195163a1b61402850d0a1040d4586279848ca1d702f40ce802b21d5457e8668046a1d70b9c875515d8b3a081a842c689018a4212344c68f0d121bba8adc5690b19456638d9136a2af0c4489b91470e354556299812ca0b31f5c82c50cb85c6432a8a9c1ed21b1454631985c304e5451e11f9146a29f10e421b514d9fd609ca8a5c71f0095452627a8586a28f428c166479d8e161e728a2c3370cdd44d60f4830781ca04ca181c3070dda0c0a84bc311212e0b2a180c0c50602447e0db8776a0df18e437747f1a0de1f92353c7f10d4d445638f804ea2231c7c0234741804e1d0402350ed8c760c22875c06921720b2a873c743020d1e0e02d82e5047a1e0a86fc1d30fad436619b8436a1af1bc437350cf862641ae059802d05d641aa866c71d0e5201aa865c1930eed421689a8516878b1dec13e43bd877a1ab41e25083a10a121a840c3a1047e411c83ec77920df424c166470583a61c123c1c3110f0541ae02b907ca0cb015c88a4ff780ae41aa427c03721ad213601b906e891f0104247470f89b21c3a380c0390e01212e0e49064909313548654841862a43322bec4e30af920e618f90ec906f136c84048358392447a418c041222120b60e490de90470724867482189a6439a40cc05721d5205618c9082901b126c7fb404b8066012a023c033008d0136019804c809300cc024417980b205e213ec03704f901b602b806c80e3015c03842cb80b60b2a0bdc05902f505f602c817c890f00e4243406980ae01a2255c05d0955121601c8484891700e4245448980721222140c03705010a1601b8284850700dc141412d806a04b2093c035024d04a601a8128825700d40954125806a0492254c05d095112b602e84ac80d7015c035406f80ae01ba166c05b059912be02e84ae8fa321043e84805908220323c5c84d0f151d8642687608e0f20e4383477390721dca3a1c8390e851f5e42490d88dff212437f47bf90921f5a3dec7bf0f791e9e3df87a68f231efc3c84803900a200a3f8c8050fe11f5640287d488eb20b423a480f905a20623e9c82d0fa51ffe416880e8e17213c38547fd909e20523dac7b50ffd1fde3da87f68fd71ed43f547fb8ffa208a3bac7fd0ee915ce41085728ff320843fd47f590421fd23b5c8210ed51c0e42587028ee3212c3b846a7906e1a9a3e0c8350d4d1c2e41886a68ae71fe42b944758f8211d200bc70b002d1c1e38380168e071c0c00b46ff8dfe005a860c0b700664302823c037208d418606f803520c144fe0e3913e8927139c249500f80c6403a805c06320153f0e0208fc29fb7034c7ed4293807e0a4a170c06305c104ce01e8132827300f409c413b807a04ea029c03b00a504de01e8136826b00f409a4faf80c23eba0c8c061032112460208490a0371b1480d4b3d807e2cf28a1c151040d450601e81dd02c204ca860d0c1008d44fe02c80dd032a05e289ec027212b02e484a87418e3a212c3a08106a2770bc489cc7a30f1f20b43c751378172425289ac4c91f9944ce1ee82729ff31bec7fc5131807a07740af8132a25f106c896c641060944ae0788528a2530c5405e843b068941e6077840a8f071e0c1664785a0f21e12893c6fb224b105c7db47b18f6210aa891c2eb04c91ece3a487ae88d71ff43d9446588d61bac232512183aa415a3f0c7b50fc11d5642487549ffb015c05982eb005a01a23bfc0171ffa1dfa88fc0db027e049288ec06103ce443a88dc0e7004544660ee80aaa22f04bc07b50a5a14a0b32820c3310ce1023604686752081445617580b3208909fe01b827e8e731ce4046508f8162)) (q (ReplayFast.packedGroup 6 0x24861c9841902260fc2456c8a1115a097c4904c4d8f3e0e1a60cc5b50b8d30166028c1b17fe065c60c4c05a63630140cd8c4ca63706740ca8c02a1cf097c2e748bba1ce01aa45bc8bb116d1a9e2da86a6997700540038cbaa633183447848bb89fe22ea08dc11d0236416a98bc0410076334424b8f88a62b010401e84971c1e05147425313808200fc01d8495093631fa988d2a30b8d4c3e905918ea61b010401d8cd50baa33027cfd0d5068d375e04f8041007a38647c183a50baa3dcc86c8f9e90d34c344344cb99bc631e40a28e5898d330e40a18c2091bb00fc01e803b190a37a40a28e6290db21b463488eb0a962372634c5410a8a237a436c87110da14f443748c38146024480d851690d34c3c1f5803f11863bdc01e8e1d11ea22cc98780a1013e024463482351d1e05141ec8869074a10dc7ba48c391ea4c3c65c931107de22cc01e80411c22126404f8091046a230c6eb531187d64c3a65cd30f07d623d429888b302924c3c63483d90082027c01f8eef014221a41d284371ed931a61f7930e9167010401e803b19a2311c2988cc287db00f401d8c4707da0f5443788b3028e32e42268c68a61f00ec9868cab261a4c4270dc03d0082028c04885171f36386c9878f84a62300f40208f5b1e8e3804987c4990a622372986c0a32617027c2c54d799952051c61d4d639af205140a58d629af335e40a08dd0a6130a143a5812ca60f4bfc3775305828a39ea981c09f01224c0611a8419045d4bfe05180910c7a145a97ec09f012208d4117841901461a2428b4cb9807a00ec62383a519714bee7a385d51ec548ae20f922aa5f30cec15f48c391be21b410088c2a5ef103c37752f5808200f401d8dfb1946051473a46a78d7e1a9c29a52ad8146024495652f38e421f2424b848500120122978c313109d1c06380827ea5df1abc3598254a5db104420252eb84764ba6190827ea29714048a587e6a5cf030c02952e59fda161a971c097012a19c2970c3170166422a3efc4ab0ca61fec3ef4c8f85c60b9c1708c8ea5bf478c3bb52dd8ab605f296dc1d9064610aa85cc31121714b660e780df02594b5e01a81d70e754b560ac81348d3b0c6414246998d321ba434e52d3a1661b52968c3d108d14b3e09a83c6a45b103491652cd894a185a965c6f70a1e16c2964c03d007608a40b652c7807a04d400e80aaa58b20f440585c6a587103437752c18d8e0f6437152338b6e171a1e6c3cd246540d696087ff0b921a8435286d1206a0e2a960c7a310860e2c35186d0a57f077c92752bd8dd212cc26652bb86ee043c1cf52b9883e190403c8308a2e701940319172a56f3b3476c86151dc520a640288288dc31b1437a86e0a56b16dc959c5c92417482c40951afa35e012a958c06500c2159a957c46f20b54ab63408516a55708a40b752a9845211b2953c6330c6a18dc337529d8c7a4a72952c5c925471ffc3d15297882e017c031835d252d4a861b6810107114a7e02f806103814a6e20c805f00c24a6a32ac4dd0caa1fec39d529d80ca017c28784cca537088c0df47538d861d4a94cc06500c246da2efc5df0d694a5620d9294a52f18fc184529584e20c2a38cc6bd07561b4c38c8846a527145c2665245804a4914024529180be018410e81bea51f017c03081bea51b066c68c528b9b46390c0cd8d40a5134154092528784a2094c35a528580b60c4439d5283806e08ec37f528189ba11bc2ea848aa4ff037c838527d80ba136c3eb527b863e076484542658476099293cc1df015549de25f86eea4eb03440f080aaa4e73e9c77c85d51f1549c62db8fbaa4df173c936cfb90da149ae2db85cca4d3493c05580610811499e41f8618a4cb1c544214d179a2e1212931ccf30292336a930c141029e37ca92fc0d3018a33c26c7c313062e363a92ec615212d496622681df24b1496e2ad84a8a1730b9c85c5259812a10da85cc06921720b2292bc1df24ab0ca421b5187839e461a83dc02d20f5439e873872aa4a742fc0345251815e00948c4819300d5493e031832f0155493631c862ea497036c06f8cdca4931acc2945247808e491638e8729103141c601a9070a487066c864c1cf02f2432409350e9a1d20b22920c2e7247f08fc164523d847a0ba4164523b812e0254336435b86b6105c320807706111e1618883450f0a0b22165c311047a0b94165507b85d601b483d8346a47319d41a4523783c603b409d523589da161a839c1c920e604aa919c371083a0e6a918c421058e100a917c3fd22fd48b62168379080548ae03c81c2a45348a4236521584524852914d17b0b61489e1f2839aa44b09c41cc43df822a0f7c1cd52238dea1bba910c6f323c5487e1978436a43b1bc48bc521b8c6e1bba90cc4f70cdd485e37a83ed0dc548562d885ad08da45ec23452138de64782908c8051039483e37886eea41b1a942e6520b8f4e0e1a904c3730811481e02b805b23cd481603c81890381480e37b86eea403105437751ff882a0e6a8fec18923f712d42b451f985ae3fea8fbc22308d147d625a8562a3e706242b251f18dda1bac34a51ef8df20d8c23651ed8df21bba30dc5210ac50d7e02e805b0c350d361a6835ea16742cc21f51eb8442084405551e9822e0e7a8f3c34105dd479631c91e388261bba8f0c4110ddd477e3c882f0a3bb0fd437751db85ae18ba8ecc2d70805) (ReplayFast.packedGroup 6 0x126424b8db88237046c24c8dbd115b028c04f887da05e1632430c09f0032064442fc4130baf131c0e14473832e219208dc03b185a046c239886d185511ce01d803d182e175c60d864f185511c62ea83212116421c245801308e611c484e83a707461f4636786938e1620ea327c1470a6221ba2ebc5a3095330ac24a8c28823700ec616803d182e038c08d8c1b185612542988c290b4623aa08dc03b007a07c40b640e38076163c254811b01c630aa2e9c7c9210e3fc4845800b024d038e08d858f0952010401d80e31981046e2c788692661038e43488610236038c254803b18f20abc669411b807612a465440e3895221a44309329095221a499380e310c2028c048803b199632a4633851725fe1a3c08d93030ddd046e0b38c6681c7095c25480a3012200fc01d80e30a2e046c2e98687057d174e07192ff0146024428b8257007e00ec2e98693058221a4377803f008217fc01e803b08ae24a42a4927319aa3114642885f119e138419081c90476080c42745d3807e095c01d82be8237028c04884a901c6145c9938869007600642eb86890ba604641c984151952152408d45d3822e107c2e988ac8baf12a401e803b03e205cc993886902260fa408d85d38a921b5425187d51089046e44781fd11ad038e993886900764cc466540e1862600c439a873b25e21c0c82585d70ba60384071827d0e16046c41d86cf10e912a66b487d11b264c9c3278499125a1b5441e8845108e202c3cf88030f7a167c2b68571055e21a401f803d1b0235dc95686911b0e12a474d8de3071a1a2441183930742248443e44a9816e07c401f803d006200a42548efb1bd2237425d83170392011c7798e090e3512a66c58e21097613842ea8e1725d611bc25487d90ef1362e11d8313005202dc0a28823008e0e8c38d871d0712417c3b88269183209fa6c3c03f007a3b4c7998df31d4e12ec27083211e56361602e884a9aef02dc01f803d1c323bd47618145039200a411d804721821c6c21c905f1aee10f46c1c31f21dd360605b80a3012200fc01e85171c323bd47618145039200a411d804721821c6c21c905f1aee35f615a8f2c9aef00fc77a803d1c320c4c4118d7584fe0e846eb492d8c9e12646b487d11b264c9c43480a3012200fc49685171dea0abc761802904760ad479680b9062635bc43a804723520fa41eb871b1bae417c13f4d6f807e3bd4189803d1c32027c048813d028a3a241178235032606cc21c906b1aa524b63278d6910d21824494c929090223ca327c7d110d2193c430c5490a9621d40898571111d193e6c987d11ad235bc9938869014602440208f830a2e4ab43488f8d1e4a35d449482af1d7a193c742816726061a22327c029008200fc776886101720c8401e8e0f028a212c43a80470c9e0f8c38d892d228e22b416b8f129aeb010401f8eed1f061a44792803d1c1e1b5441e88450f3e200c2cf88230ae20e8c34483890726104c43e4d6fa64e21a4051809100824cc47c186090a2d35a63e88d93264e200443480a3012201047c3851725fe35a42a4854b10ea044c0b3888f1d0e07f446b8d6d8df24b0a6b4c0411f15358698191ed0469200624c80a326163e8a3e8c7d11002357e24c8dbe98c71e7c1c648018fa2180e0208db28bff180c35485fe8fa3364c9938869014602440208c631b5a145c9568db52662357c0208dad0d22365c05c8d610c1224a46b488010fa212726b4c861007e01046c58321007a359c2cf884b0ada137432788fd1b5612d44964d61805200fc0208d8b064200f46b38dad00621b5442288030b3e05140e4857121a21c6c38e8e090e5236ac03584bd19d9357e0208d8298c74c9c24c8db90fbf028c0488517255a1a4433984bb098e1a2404f8091007e00f401884130822103411987df1aea361c6af8d8d19c602dc0e48d8f00ba13640128ff7211e0b9c6b783f91b091f7e01e80310fbe35b46cd8d811b6e33e405c8313028a072402e84d9004a418a3efc03d007600c427087df18c635f46b48d9919de05140e48057004a367a3efc5d506421384050803d0062006c02e846f0fbe184430a82e11ac233946c88d77004a02bc0a281c91b3f011c38f92e09b274c9c05180a10122010401f801b267a36846ce8d890a2e19cc6d284bb255a367c3448da709b211bc19085d50fbe184430a8d9308220b8299ed33d264e028c04f809100824d1c9a08f5b1ea6145c97f868f0dde06d42069188a68301049a3934326824c9c051809f012212647a18f470a2e4bfc089868f258646229a3cf5d268b12647a45341a64e21a443a854926814d0e993813d0a964d067a992fd1eb94cf601e933d0a964cfe6ff81451cf14cf6993886901460244020803f007a00ec018817310ea21442a48f451bfe3b747a98e790392145c05b8f5d0ce61a0425d8f5f1e9e0c842ea8654837306e43bb533b8d121a341614d83855e360a713d33b1c4e066c68a533b833a06546865339a05e1612993d3270936028c04f858b262d4cde0a28d6aa66b010401e8dd3028235ea999c4b50c5941ce1d2831f20e54c9e43493272663152429e88f2a64f4c9c01d804119814cbe2b08588a65b113411a532b84764bc2994c03b19a54c9e24b84950146027c01d93258b163342991c437196d4c8623784a8a63f073c93f531b8142027c98d531d856a1a6a98dc445086d))) (q (q (ReplayFast.packedGroup 6 0x383c7c180bb055e16c475e81671b2600a437782b51e4a49dc32084cb06263dec6a584d1191d1f3e02088630f9e3e2a42bc31921211f3e01e804110c6383c454811b07da215c2d18e85007e3bb47a284fb055e127475e87cf10161e7c15a8d8b1e49218e454811b07da215c2d1803d0076218c0b992f510ed218e1f688a90236215c2d185a1008200f44318e871c2602dc0e4886b098a1bbc64c8f6f10e612ec7bf4c99807a010470981c9028a02dc01f8d831de121ce01f80411de2027c22290d907e63e4c78a84dd0c2a464a435c03d0082384c0e48145016e00fc77880a1012200641d088231e520f5c43584c50dde0e4c22b8119083e0da2435c041007a384c01f8ef10d0e3e4c190905690c70fb4454811b10ae168c96588a902360fb442b85a30b420abc26284c70dde218c4508c99083e044c496854510e621ac1a088669933046c4508393003204641f78411112624b42a1893192620d0446b4c5d8172010401f8e991a4e00a4175924691430e4c00c88a090c71bbc020803d056a37c47368d371d4a052405b802521a21c74394881900d60ba40cb8eff07f238e242bc5a100823e247a3849b1f0a16b46c9890a8b43010442b88d910c624cc2d08f27056a3e3a499c04108e60ad4791849b1e49236624b8499112a16847ce8d7d1ea522567ad8fa3056a3cba42bc03f007a00c405c8857092e126444a88d51eb63e6c70e8fa3055e169c7628e8f098e00a40e48c9d1aa9235637d80a1013e00f42d285a11d12386441183a1074a10dc7b948959dee168477a4857808200fc43188571dde168449448639e8a3d1c24d85a11e85215e42b831311aa02e402088631f123af42d082af08e5218e0a4849b10c6075487748638df6028404f8041112a10dc1eb887690af0c4c46a80b90df6028404f804110ae218c62e8149093646a41d083a5086e2252431c31310c6212a46ac041007a383c708849b0b42383242bc31301721bec04488571266235446c49338df6028404f8041126631740a490ef2352460c44a4c5d9f1216947424933808200f46e985a51c21235618980b90df6028404f8041007a10ec44a84370742208c8d481511c1d22567b485a11ed9215e37b84fd12650fb6454811b008200f401d83ed112a364462e8cc1125232fc61f8cc5055e31cc11d8c990df61bdc2d282b518c232540a380bf10ee366421d885709fa23526ccc03b0082028404f8d9799620f5c21b4c99807601041578c73007a30fc65f80310b62059c6c986ef056a325493b84cb0c8203041898cbd181e13440168c8f85d632d47fb4c5d9b2200ec1f6803f007a00c46478c45190a332c66984d3055e31e411d8c990b62059c6c986ef056a326c265864101820c4c60a802d05d6317465ac867023e226264cc03f0076321411d8cd3007a3114050809f00621bec2d282b518ce326c0e480bf0626215c65b8437074209f43bd88632115215e18981c900620e9421d827d10ae4122647cd9100760fb401e84951886333c2988c8f0df6169415a8c651932051c43b80a1013e00ec46c843b07ae10dc65a4c8f8076028400d85b11b261bbc15a8c990996190431c8899191e304a6c9c16700320e4c0da81189b23010401d8ca3195212546534895823622a41f68041007a00ec2d18895194630ec6548d8f98be05cc3274d8d868e1dc43ca4d8185d6410a6bbc63f0ddd3276189823b05d631720dcc091037131767fb806d08fe1cac3bd827e912b22a408d83ed003613147e58393112a10441394895823622a41f684bb098e131464e8fcb0726143c2d188950142024400c8413082204641b4813d18b9225644a803f00764be264ec5a12585228620c83e90231225626288a902360fb42d092c302360abc26284c7097622a428783ed0b46010401e803b00320ad47e583930826104408c813d18ba224c4968c9d05d631cc61b853118f1224e44983ef07ae228444a8c938d7a31ee84c901e98bb010401f803d007600c464a8c7b1936317461c8c9718160724298805d09b202c48398c9307ea0fcc6288c89063249fa64ec041007a00ec60a8c0f0a623002643c2e705d631b2496c8f1118a0d0444c43ed808200ec6688cab198622cc24a8ccd19ae0abc1f686e90dd61bec37b82b5118a23c464e84c706820c3444c43ed807601046618cd1092a3334459803f190e027c04885ad02ce21bc2a788f307da08b40da890b898a1bba454c8a901c6028c04f892d092e35dc48588010b16182470d4d77890223aa496c0a3013e00ec49693249153038c42e811b013e010401e803b115213ec494892d1f1633047a28e0f055e02ec43082b51e4a0c4c6168e85262a0724411884b10e243bc1d084d707d23dac86c8f8c985b027c048804102ce08bc11a8193036610e48678d4a9153038c08d8869121e30b405180910a2e01044968f45093a3e2c3e787d30d121e7c42183930d9e22a43518388925b038c434892d121d35a641e879f203d30b64878041125a3e0a494c041007e3bb49898eea90c33af424d8eba88e73e1c24d8f8a8237046c020803b184e11cc301cdad093636ba239c03b0082046c6138db1007a359c30185a31b5e05b40a4902f10c2131c0208d711af606ec2398cec8c07038c08d860309f6028c0488869121e145c304890b125224b62a188ea925321a448786b90d9e210c3e9849c9243) (ReplayFast.packedGroup 6 0x230e26f803103ae14cc42d85a6912739bc1578d868b4f02e418987d720e21c6c002804688e30e5c01f803d007600c400c8dbf1e623be470f84bb098e02e418981d71f32355c93e8025057e1c9c38d806b072a011c0c9813d02310e5e020849910da0e5c47588dd0b2a36cc0b38e86872f14f42a183ef121d0c061a180e301460244020803d268e0c0428b92ad072e12646fd852f11b90e5e020803f007a3d146ff8edd1ebe14cc2ea860911dd0c061a1804107da038c2ba803f007a00ec01884711b463d146ff8edd1e36137c46481d70a660c4c05c86eb10b616b43eb82bb0e4e0c041cb8d4105c62062238c04101c600fc01e803b093236746fd84c5029214bc43782bb02e63f34208839686870fb40718041007e00f401d892108e232446518c7d187632a426f852d0626075c65684c511ba143c47884c7181a363c04f80910032169c7e681b5068608b490081188687216c018813d045223141a083431fee0014838447192420fb4071889308e221b40b388c30a5a237449848c3808200f401d8c8e88e3010401e803b1936330462284df03ae14cc669885b007600fc642803d188a010466080a30122145c0188689255a364c66a930d18ce23bc05e88c308e223ca449c0e3008200f401d889319823114450c53311e9224e071892107da224c450804100763312449c57512661a242ba89330142010401e803b0036224c64a8c3f0a5e307c37786410c72132444c892d05c230746074c1f8142027c020803b0dba1bec2d388f3118a31842a7843b1b2e21ba60ed133190d24ce3758d930b5924861f680e30aea010401f803d007600c46108c271846305c60f8c2b09be075c2998313185e131430188c511ba143c47884c706860d045ff8ff7055e00b460e48dd8146024428b88eb0ce6152498c88f28c07028c048803d0076168428b886d0d1211640b645a18df61bbc22c85ac87db00ec1f685a118460ad461745a187da168424c8dbf056a368a2d0c0411b3a0ad46d944a9808212a449086028953010401d84a9184d0fb607183ed11ba1684455491b8b2a319246ec6eb0aea028c05080910082246c49988dd268d24ce375857501460244020803f007a0a9c6c985ad056a145c34385ff1266126477c8e1f1f4e14cc2ea88ee926712ec020803f007a3e4c7608ef11c263a1c7bf84e30642361248dc6eb0aea028c0488041007a00ec48d8d930b5a0ad428b868712663304647cc3f18c214bc2ca88ea926700fc02085ff007a00ec4988c45190a4c3429988ee926300ec29688eb0b2a31aa48dc6eb0aea028c0508091007632b446ec6910a2e16b4467c4111fa90fb607180a30122010401e803b07da22ac4678ca3187632a43468517098a3f346c748cf9156028c0488041007a00ec9a386910a2e23247a28dfb0a5e052443784c51f9a05ca464c8ab007a00ec24c8dff0a6613147e68173267e21ba455c0411b22229645284991153125c7a948a59e8a21ce24d8f4287db0fb42d0486b8076115c9948495199d0fb607183ed08be028c0508091007a1a3415a8517054e0da42d382e310e6229424c84c71d22387c763886b1aad229601d8cd31143038c449c52d11e921ce020803b198a131c020803d1d0e3b047098d4f10d702dc0a2802921a242fc03643ed8aea1bbc1f685ad25fe168222bc49908ad218e01e803b18ce332c62285970f9f14cc47545a18676010401d82b50b4220343e78933197d1f3e24c8cce8b434ca44998457892e3e721f6c6ef0142027c048816708ba08d42d4868d023719041b440e3823622a41f687cf092e126407184571f3a0ad47a94457893216840508091008200f401d8019098a1bbc4358457268e05cc348886306d2106420a811890c7006420d841f0231115e0508091007e00f422b82a7056a3b1c7488ef91c3e00a405b8145008e1c6c82f841106d21a1c7d385d525d5038e1f687cf0932125c08d88a90b42218c0718f531b2616c2429c23f109d038e08d88a907da1f3c24c886310d6010401f803d01c64d1c7488ef91c3e3cc405b81450392208c18990ef07424c6c7bb40e3823622a41f687cf0932218c01e801901c637fc6f98393055e378c20881b91a0a0bac20988930231038e08d88a907da1f3c24c886b01c6214c78d8e6f055e02dc0a281c91d4e434438d872121461dac1038411007e3b4c0dc8d39032e38f41fc8f01063248f2429c11b11520fb43e7849910d6038c01f80b910a63b7473188dd055e072474d8029008e1c843b58207041610ec773841107ea06e471a81971a5521ae2d18d931eb5214e1f687cf093212ec42984c705c621cc435805d1aa1214e1f687cf1152143c24c811b0372214c1cb88a11a820bac758439780360e5c13948a18f9e046c1c988a1125a12044558341114a233c464860b04be40d449848ab9156246c43bc25f071a4a8c2e7485390a621ce1898499097621ac6a08d191aa20abc26c884b1a4121ae18980b9093200f4018802500da1cac38f877b008e4cfc0a282af1cb208ec64e811d04f9218e2d0890b0932125c01f803d00623e7477a8f531c323cb42d886ef055e02e40b38ec3005219042658d5305d632d464e47cf823622a41f685a1008200f43e7847310c6126c7a18e0d055e05242d88ebb02ce364c37782b51e461904265886705d63522431c929008211cc01e80311e8a)) (q (ReplayFast.packedGroup 6 0x16c8ab88a70fae147425385bd08e92216348873f01c202443bb88c900f60bdc45580411236130415a890b1d823c5402e888492371344260890b80820ad47bf48c9898223d40e4849b029602dc020890b119213447bd490b80b6017478783ff21de3d9a47ac04106260c7c18c8f2107fe3bfa464c1c9029602dc013803120c5224e0ca814b016e010401f803d0062389c7198e3f1b8a393c0e484c11c920ad402e84d11c7244dc189903e910b0c6442547df83921f7a0d8c6910dd616c4348873f01c2052c05b8027008223d40d8889300ce067444288c91186392c023871b11df1d548c348938d2223d40d8873f01c2052c05b8027008200f4023871b0e421d543b588ef112638347258195230d224e39f80e1029602dc01380470e361d54020803d1186224c89f8dc4912702dc013809103921f7c0c9889291df1a4447a81b10e7e03840a580b7008222147138d490392230c10341b18e7e03840a580b7008200fc0d88885039223bc6938d4f056a34dc1fa831321de351247ac6910e7e03840a580f9008200f401d8f4302d6230c43848ef81c206740d8888503921cfc0a580b7004e010401f88c911863bac1fc83f51e223da418c90ee9193072405b87de910b0384020803d1c1a340c4618884836302440d88892910b067420988848d23010401e86910392071c0e58dc51c0a0fd434881c9007a01040e68e110e7e03840a5803b01f223bc7e588c902da1324478c1c310c923be01e80410146024428b86891c251a4639f80e10146024447785170d2223c447a80410d121a340a580271a9e3ca43a190bf226d23d605180910a2e4bfc25e80410dde1a2434686851f260c840a580b7008200c47bf8f291c124562478c0a30122145c020803f0d123bc2348c0a3012223bc28b873f01c2131c47886910ce6052c05b80270082011c38d871d0e461d54394879b0e8634dc4208d4507ea23d2478c4c70e7e23c407048f5a27e3432478c14b016e009c02080470e3a1ca43a18d4e91df1cfc070814b016e009c47791110ed123be2c7873f01c2052c05b8041007e00f4103819d098e349c7138d0311920fd41fc8d45235a34ba464c0e10e7e131c0ce814b01f2131401e80411a0600ec7e58d4d02da352c462c52f10dd224e20887768e7f010401d80e11946224c39f8cc09187165c9934743833a1d0a456c09105f61dda453c05b047e1c0a3a1c0b100d51cfe01d8041007a30fc0a180f9013e0064817873f181e1d0c62a8191035221723a1c03b008200f461f814301f240bc39f8c0f01b6028c04881cf024e1d1c3ab87430eee190445384c1197a104496e86ef198616947f148a78076010401e8c3f028603e4630816d032a21923a1c03b008200f461f814301b6073c09387470eae1cfc60780f9032605ec2608cbd0ab6330c3a1885d82da21ba3a1c4cb0146027c0db86ef0b4a161239fc03b008200f461f80db0e7e490c62a473f805600ec020803d187e036c01f8c7f013e00640c88193020e1cfc3a190670e5647040938cb100fa0ffc034885d1919224e070803b008200f461f8cc10a5e330c07c88ac90db1aac29448638a7a150c434890e90bb0b9c1748c95054e31ca42dc3a510451f7e0a28705a142011a254c71b008d11ee42186d488e30e8442643ed883e08b21cbc70d0a090d0e11d827c8603027c00c8413032106e62b3855b11d1038e35d86d281c3038c2ba803f007a00ec1f681b9115612a4070834309be21ac1808c9b1996311464280c1062614cc42d82af25ae31e4825823b04fa0e841d28cb708e20e5c2d44471813e0244431816726590c061a1886b0aea00ec24a852d060221b4475816712350d0e020803b0aea00f465f8cc1187e33142c9852f11d60c062d485ab0dba059c479854f10dd03864558575008200f40708301093638340a4852f10de0fbc0b388f30b5615244754301808211cc4948575007a3e0c7928e0f0176135418981d7055e21840148301185a3a142cb885d10950c0604f8091008200c42d485ab0df6059c11681930366352c02b82eb21c503864558575007e00f426f84570932125c77a8e191e5a0abc0eb85330172230c761885b027a011411d8d6f25e216a423d86dd01c106e61f680e30aea00f40188343060206e423884990e0a1f7c6b58df31c3e24cc05c84c5055e3f346f18dd50052131c0e68c9d1a091f7e07188a108e11c1601f803d114237a2238c0e3008200fc01e84711dda1c146f3447181c60fb41a18301037215d4020803d006211c47078d671be224cc05c83131c2613141578fcd1bc2374c25d802902a20734705804724fa1c6a238c0e307da01042388f250e0b14bc47a447181c60fb41a18301037215d40208471029205146d78e85126613147e6447186260d0c05c80e303ae0fb418081b90aea415c87783a1074e0e8c238852f10de0fbc1f188f3206e229a238c0411b5e3dac499890b072f028404f86fb086d06e60518091008200fc01e8517072e11c495687df1b5e3c947078eed1f1a02e4189868903ae138c6c98e85028a43bc7b5841107e60fd40dc8f131c9a352c02d81970e091f7e23892ad072e028c048851700321a243ef8d930726224c46488c5027a104c08c48c989be00fc01e8de91df6398c29982af062e216c4258e9a918b02e401e8031118637540e682af098e378c68280291939) (q (ReplayFast.packedGroup 6 0x6e608f811b020e038405180910372145c25e86f908b24c1a25ec03b020e027c04880e1023e06e411980a3097a30540c9932501c200ac06d81070e8a0e9a25ec03b014606dc8428cd28373036c04f803b0032163c2d18cd103ae137c29983a710de1d3c10e87b5110615e42a9819118b2066c2ad8c15097a331a08fc03b01c204fc633813d007e321408d810701f2027c04881b91996047c11a930308c2113465b83a50dde00fc01e863d0a5222dc2d2c6ab0d660f1a08fc10701c203e408d813d007604fc63381b90146027c08f846110fa16a208fc1070076038408d813d027e319c0dc8ccb09a621ac01f8c85013e0244018822d0326104c2d286e9056a18f464d831301823f04265892d182a047c02b802b21191696083803b0dde16944508cd0837300ec04f809109761314663864f0b463f3466885a10a6608b40d581b918b1193e26280a3013e0244327411b81c200ec08d873f0282050c654473f820e00f401d8c3b093237fa327cd610a2d046e08d88aa82d7453c105411b81c200ec01e811b1876036c01f8c7d020e028c04884c7181a00ac25d8ca509b211bc0b585170e7e1d1c8e0864f1942073c62983f526751cfe02b803f007631f4050803100361f643948703114e12ac11d8c8b0c2231c417082e305ea01b40598c908c9f046c01d80e1007a30ec08380db024e14c465442778056015c06d81c90e8602c439587270e921c1c3eb8277024905ae0b5811b020e038407c803d0076168c6548171195614b4437416b807600f408d8c3b020e038407c816b18be193c654411b823602bc08384991156131c6a0411b81c2009c0238107092e038401380a1007e00f4018801b0e361c743df872902363b847018f5701b612ec2638f511a86136423784ab00da229c30882e305c23c3208dc8ab0236041c24c803d1bfe041c24c803b020e038407c803d02e24bf42d18f5b0d2314cc437411b8e36419c38e80e1004e041c24c80f9007e00f401d803102d621443488e791bfe3b7425d88350392036c7a784d908de046a348c03b01c203e401e816b10a21c6c833871d020e125c013803f006239dc6fe8edb106a072406d812708f211f408dc11b0e050e9e0eb81b18a66049a08dc2770fad041e39f80e1007a01040838dfb028206c401d80f9114a4d1c7a2817125fa168c4628f46820f06c439f80e1008200f408d810724c23c9424d8f231e5201042638d37015e009c1d3871d008d0e9e0578041007a37c401f8ed1004e1ca4035806d055e066c7528e3905d223d477f91a907fe0e9479041078362038439f8027008202e43a0814101b61a441d384c712520c4c89b871b0e3a1c8c82f90510f360abc430823b04fe174404f8091020e064c3bb82e3068a0d1c21c8673045a0fbc30743a780820e9a348c74101b6050405c809f008200fc018869108e6353c25d8ef11efe0c4c89b871b0e3a419c39491c11ede113492887df1f1d1a463a081410172009c0208885125244dc38d871d20ce1ca415786911a92126c6a548858976036c0a080b9004e010404f80470e361c748338729055e317418991c10d223514442844d1fb6462420986888d230104035806d0336426c17386911c5a0ffc74e4885808200c46a68d470fbf075c93e47418172009c020803d1c1e126c0a78e0d008e384c38e8729098e340c03682eb055e3782382c2eb04760c4c835870508721cac3b9877b04ca09f41c183a107e11c1617580688d23010401e8de11d6e036c8e044758682110a08dc47508ba0284048863d023511d615a845d0082028404f809108e61a4423a82330a1e233a23ac41f08e91a4605180911f9a1a3428b4475808211cc22e80a101220da4209868c874f131c23941b1808206c473a83a71cda010415a8e86874f0384020803d0362374c06d803f1cc203e439f9335226e0c4c38d90a320ce470474083a708ea345471383ff2482399a23ac0e10e7e06c40208e75074e064c01e8dd301b603e499a803f1cc244dc38d906723823a04391879b062602e4048877705c60d1421c8e87007e0104730933508ea0abc72a44758142027c8c191a8874f010401e8dd301b603e499a803f227a39820d8c73f008200f434881b1074e11d40e48e0d094f126c70744758e7e03840a58027008200fc01e84751dd6383479180db212911d639f80e1029602dc01384a70e090e9e0d8873f016e03840138041007a0e9c25384750fbe37ea23ac3a7094e1cfc0d880e1016e009c3ef8474894f163c4614475808200f415a8e12874f06c4348873f01c200f40208e0d01b6052c05b874083631a4439f80e1029602dc0488041007e00f40c9819d032a06c47758e0d1a92392c0e4877705c60e9c03d82f71d763c44868823b063243a21d3c03d0082383401f8eeb1e4623d489b90ef0e363da485183ff247e3c420d8c0e1033a064c39f814b016e0104048803f007a00c444981b11bf6379c6818e130eee130417182b51c1637c447a805d09a244dc38d87230fae1e6c1d1c1f3068906c60c980e10e7e224c0ce81b10082024401f83a31dae349c7788777056a13042658ed11dd2017426883a7115a0ffc74c8ee5062a212a1d3c2b5055e0c121d1c1c901c2036c0c9873f112606740a580b7004e010401888851a7a353c15a8d3711ea44dc41190ef0e361c741d383a31a8a419c1ff882d1a5e) (ReplayFast.packedGroup 6 0x17c3b9411f8c76047a467c02d213523260e992dc84cb00a413248c581be4322461c02b239922de209920491670c6c1644849817e2122420c0bd108115f60ec857c906f00e441b447983ce11e2456c1e70979041e06381068e8700ac3a148ab83ba4b521efc41507bd21be0f09188903302bc40c43cd86e621ba088c1110799229e0f391c890f7189c807481f80ae016c446887b103e2222452c2b305721a62450c4971133175438048958312159a449c4f7066202aa442c1890e09207e8ea825f23be207a441c379077d21f61f786e690eb1aac37148718d561b7a437c40f080521ae062911e90d305146c148678cf6499436a486581721c02431c6b30785218682a804890bb052c01391c490ab0dcc207840490a304e48b68174906b0b94894480d89e20cc4314866a8e0332ec380480789ee07b42c4469d847e1a7222ec45d251a38aa401cd631951200636484908fbf2e3c3228b928f9f102417a900488e7115c667880d19a5115e22b84728b4300942d047898b9e20a433c47738076030c7f247458936167428347418e9604aa39fc23b063e09f2382c5210ac91a4e35a86698b82008a333c437081a1022301c5e52291092e125900a8b4302bc929804688f313bc99743ed8dee35da180c1e9086d090e12182928357199c0548668823f0b5c182411b8ee21de2083c2f70eed038635c85b5258a1b4204fc6930da102462ea92e8806300fc01e80e1020e046c08f83ed0932009c24b8de91c32387c26382b51a0a37cc0578031255a38842ea82af1bc6426c85b92ea806300f408f810701c2046c1f68499092e386470f82b51be6131c68284c5004e00c470e85a31f9637540ce814b238a11e41fa8e06806300f41f684990076125c70c84c71a0a03e42ba803102da37542d6819d02961bac478403187da126401e84971c3213142ba85a1007e37a470f82b51be6131c68280af0976385c013809f01223f341578de305d600c41168193083e06ac38288991b92159c30584810ab623ea018c03d007e0fb424c8de91c3e125c70c82b51be60c4c2638d05015e03e425d8e1709b20174018813d226e1c6c3eb81d3205e0c046e443ed807a00ec07c809f0122311424a8c43189212ec26284c7056a31046008c390e7e1d043018c470a5a1d1447986f30b5a1bbc1578c3705d622641f783ec8e8b00f401d8c45013e00642a7902f10de23a40b6855b043a06446194741807a00ec62280f90b463f2c0b68c35055e05340ce8c3710ca0bac20f88668e7f237429688628d231cac3b982668c9f159425c459f833e081a2c2c7130da915ee825827e897b15840c84277839202f483841b985921e24942416b80ae0174694411f81c2046c08380f9007e047c24c8497028205ac0dc886b1dea09dc96482b51e5a02e489b83130e36417c1578ec3235208ec6ba427782d6041c08f8497093206e401f8ef510d603840a0811b0d223e6c13b85b11afa00fc77a814101b602e489b83130e36419c82f82af23823b0c7b991a9047611346ba4277820e125c24c88d511b106e6070811f028203e401e803b04ee05b4437810708fa12040b580e101b6047c0a0803b01f200f413b816d0d2206e44288499023600fc01884c7098a3f2c25e8d191d22398c05782b51cde44dc189871b20be1f5c0918282897b03e40a08479205e0c0223cc03b01f200f40b681bb10ca11760ce81951a2106e625d84c7037109de070816b0b46163c083811f0282036c25d84c70372075c26f8533074e1d3c3da857a8373041c07080270932046c01f8fa31dee35547cb889500ae11bc89b871b25060abc762416b81c2047c0a08107023605ac13b8533037221ba13bc10702d609dc08f849901c2050424b80db023603e401f803d007621a443a816d03e2167c40387bd08ba11e44358ef507d2235c15a8f2d226e1c6c83391c1087d11e605180910a2e1a24400445d813e024423c4277921e1f3c434416b823e03840a0811b01f2028c04f8091007a00ec22e851702d621c40b682770d1211e622c8413046509de083816b0f9e200408f416b820e047c24c86d5108a200c051845d01c2050424b80f9013e00fc01884c7205e16140b584790a6611f477b8d5504ee167a22ec107023e125c24c80e101f2028c04f816b0a664ce47cd416b81c2047c0a08107092e009c24c80db01f200f401d88eb10de1b540b6884503e2200c2cf83a70ae21d1208fc0e1023e050c0838531023603e40b5886f08ba0874441902f0ade23a222ec8eb0a9206e61f788f282d7050c29880f9007a00ec42e411f820e00ec08f84d309b2332c25d8cc6823f047c01d80e101f200f40dc816d10a2319c01f8c850236041c22e83a1074a32dc66981c9007e00ec64280db0146027c01882b519360c4c05e873920e21dac29988b30b16028404f858f02d5117642881c90076036c01884bd20da02f422e44bd807e00ec642831308bb326c15a8cd28373047c08d810701c200ec0dc886b1996134c25e845d0c9e1cfc06d803b006241b402b805d182a1304663473f807606e466580e101f2028c04f81d710fa4c5a22ec03b020e06e4665811b01c2036c08f84d308ba00fc64280a1013e0e841d29322897b00fc01d8c85062612f2327c03b018212f615a8c9a88bb00fc01d8c85006211742268c9b196e0c4c06083a503aa41b442883d310a9))))) (q (q (q (ReplayFast.packedGroup 6 0x186284ac6010bf60a34336509195aa15dc568508f81420b82846c3bd0d9542162098fe3080a41ce0ef81bca0bb101420380631fc941260308063080d260e2a6853f0a92260a81ac08f013208d4947503388263f94011900f830a28c27f9cff32017151c2a78b729fe726142a1898e9fcb0dfc1c0802295e71af435d8af29fc706f40e080c504693f5606485169f3b0d0421e4f87864a0b8275bc1131d6d220e2168379078e220c1e981349ed718042fe8f6989ea12327a8c0a503da406262cc56d1505129636383790826100c202824b0302061425247b998b21e32220c34108261e343dc8fab05e60b1c0338403038610840f884408dc3182c3704f238c163f7a790d0e710522cfa78ac02306fe1a4a3f7c79f0fdd3c4e7dd883d0d4a3132788ca89179a294e12f926f21ce223e351920a9103220444780a3110242bc5e248819c3622024acca5325422562745cb29254226b272ac63f23c1362e2b889ee9103028c4428bdb0ae228ea1fbc57117b5028e05186f107ee12ec2d443f787ee028c31e8d8b09710fde1fb88850c0f2b7c2b889e2894b0f1c44183db02690fde05188850a421594378863d0dde0fdc8f08d7500ca129425d8d291d16181c36291f10d26190c4408e55006229962b88a649d17028c25d86f10c7a1bbc258860d1bce47c2694cbd30b2315c451940a38b22223c2c880a3179215b45ef4cb18d92170435a4bbb818e1dda50dca1b177615bc5134a1b8ada15c450d40a38b22028c4478c8c94df1abc3558a6e991b2b542b68ade94631024202832f05c1028e65885911462323474580a31a520b4c74e4e8b911e16dc745856d1506097c7dd8f0f8d762e72745c5b7151a35b612f8fbb0d762e8a646c88f191932c62c8888f0b222f42646ca290ada28725e8cbd3151715b45e04a6f85221812518c591111e16442b7893f8ae22ef246fc6b10805223e44784b8910f18f46b645999f721b3a2c8c885110e16442cc88df146224fc4e94a31910e1644442859911be15c470d8a8b127f097c81780f91ac1237e4428a310ae2386c5e845999c36237a2c8c885191a32c477f883d14de1b542cc859b0b2215242a684bb205e3a2c7aa8167127d3bfe40592329aef16ec7244cb1910a28ca646c5711aee29be25d8c8d110e32c481780f91ac2097c6c28a650a8629ba6c2c5b7258a1b526bbc4bb191a15c45e94d619bd249aa658c88513c615c425d8c8d15bd2b7614585c104a9243e1478de2911f1bdc6c248878a4215940c68d75110a019431f84110962221c4878571111e3582487c4b10c7e35dc208818d00ca243c6b04907a54a0e3246fcadd0ae22782443c5210aca35d444284b10c7e10440c6852100ca237c2b8888119620d340118887060a16dc77f48df896218fc6bb8411031a148403289070b6e237c658834d00460c1477fc2571fd61adc7dd4907896218fc6bb818d00ca241c6588efe9ac332c46b04f0d86f210cc20148878c7e104403288871ac13bfe31f841100ca241c6b04efb817a4caa773c0f9205d3b961bc86c70d691c4e38986d09da710dc2014ed186f2102a763d26d246536de19d8db69d6f086c0e14ea5900a1ee23e8c36d0fa1363e1478d8e9d3b0d6495c4e9994b229e4090895a9d030b842014e61818a1dda6b7c1911ade101a1eac379245a10b436383d504960efa724c4810a86392272ac5b704be185c908926a9c9339243694e4b8ffa20ea724c843101e1762719c5b50d723eea710c36d0d821c2a70dc50f1919383621090329c0b0d8c2334de9a5460e326f3d0c70d3d378e1bc8de18d920f0a6ebc0a50459374e12f8d639ac63eb26dec25f06da42c43694dab8de236aa6dbc1f1088536d6359840a9b67143c34a4db186ca442a6d5c6c70c1a20aa6d3c6b90da13696321869a9b3f08a42d64d9b84be36661b683869b2f10349114d9384be0e326c8c40d06f210b42024d8f8d92220a6c5c6f109ca13c430686949b0f4a8c1c54d8589ca16a26bec257061535de37b91e09aeb14940c785649adf06448c04d6b8ada2d4a6b4c379086a100a6b3c40303ca064246fc03111bd358e1b690b09ac30d341828d4584d6008a69bc9b90a8a2e42697c6c50c09307e0fe81f9133d2ee620b8c1e97372ee429f8b9a986f30dc3694d2980ca349e5a18529021a008a681c60b0dc9333e0859116926724cc4fb4b83999e2e0c2a7899e999f15242a68986998f029c21b4cc183fa251a65fc065223614a265dc4172445207640e8805246532d6073811891cb00c447248e38062238a658c18f193b0b4c01143a988420ea264cc6f30ddd324619d8442991f430c3694c8d8dee16a2645c20d0155028e05184b8988f143c37b8c46813f16ec35c809e87830f04643c1e301da0642638c0d30a2d317685886d485eb20f436842c185860bd41604c5986ce0e32623c3590d3530de631883c8e6703043994c2f90a205ca616c0a50469309e24085d898471b3c610c6bb15a1307e1aa830c983b1e9c1c44c0d9ad23eb2600c1db015524ce0fd89768f431e841c6488180622202498c3310d2d24b61ab830c92530cc433649218d7a2ac248dc0bb2295242e058916691f7074482e48f583a242923a2c0bb0e8923ce05d92f291e302cc85c48eb818248e2474c03724f5237605b914291b3075c7f948d783aa46b246ac31121d51c3e05d870e8ee7) (ReplayFast.packedGroup 6 0x69c0d485291b463504355802b238a24d421983ff20660da4785823911e23c6a1e2c3790742104c0c984051462102472184330472092c8c383691dba1d6478d8313078942c61c5822106f22bc420990af216214a435586af238a431c49a8053086640cc1b490c903820ffc8abc255055e47c2864c41300ce06a420482c722ae2a8a858c3790826069c2028a3108120ecc29392869d370e2c2098189110a1014518840920222f642bf801b249d238e874853511c534be2098211034e442a471c38b1d3642c4807858f1a5e238c8648bd90b1a04ec0548097099e142427b84ef086e0da479d8f1b1bfe39e47a78f531ebe0c8c0ea80bd006a01748acc675072d43261c58e9b21622f244718d2f0b5612ec7ad85551e9d42c62098189110a2f6488548e39a5e104c1c58e9b215e0fc40898529037a070c4718af1246e019c5a1816d239a0a8497782c721922a8a697c38b1d3608741f88d2e9d37104c47190b11fc934be209838b043a45646ff82110442442c0d38da300a632a40a089be8a6b0e2c2098c990de614d4359837f070214a493b84c51fda16a42d88bd9034e456a29ac38b0de64b0429a4bf18716228637992c08d4f13142d8453587161bcc2098c990b5e459c2ba8189030243a42c680a9012e133c28484f709e610dc2d8840303e208740d382c704960b84294824504a614640298d2f0a6a2bb459a8bf117262ec41b686a68a6b48cc3e8880910261fb43de92050a6a10fc22183231142097c5508645153122867618ebd1d3631e406088a0a40b2aec524844306822bba864d0c906da2cea900c095012610da7a8d2991fc936f620990af1b7916be1c5841322163d4410885aea3e32fec1d782bf2393095c8e451ef843a16c2286c50d0a2a49a28f6c413253e3f928efc053058543a6209837321d1473610e82ad02d947265518bfd16122dc2050c3730141459e26285a8a29f1bec1118413085a4b428a3c3dd23dd44ee0908dfea26f35b41c5447b98ba1a9423d508f9f720e622d7c5af037d3c465fc834116d935b637b83e68b5f1bbc26485ae984f19146134bd9882606047a84b19a29e0bca584d13724d52b662c689118a1216c247fc0970b191736288850901550e2e1c585cd17a523f608b908e8b9b0e2c2e643d5a46210f21c5c3d512220dac1b9837911fa0e2c56c8bd915122c8412f83870f4e211c35e86d0871723f4488837906e6459c47f88fd12220dac3598413031215a46b68a8d01f20e2a47ec8fd12220de478888ff0ada2c2458c8a8291ff3c44488837319190e2e12f838b0f461ffc93548fd87aa2444359914707020dfc2b688ff11fa008a788c9110d66451a6b6c4c103812446488913b1ada0f547888bd8911f223c2e451938d5e3daa6b6d13b151a464c2db8911227635b28e2d00f0826100c202824b03024b3a871c5c121c546b66588022922344ec56f913b201e104c8578117073e24447dc5193a2760f545ef513b8ada44ea8c0c7eb0ed911ee23d85c8a2970f44702c6f91c0944ee8a58a83229644ec8c0825f178a2e742db86bb1f7536f665890329633097c9388b189737097c1b692b296332c2458c8b9b1b7944ee89d914b15a946264028367241a0e1a8c0c56d2301460e1b690c8a3030f548a58bc8a277104c874c11707360f74050c413022e0e7c80281810736403c13683cb01412c2635d86bd16113ee613680229d4b40140d3839a9a07095c8014bdb87d247ba545c78b0f6d243e37c83e68fdf03043c2447b8ffe11ea3e8c81d0f7106e618881b88f3b030433a8317208514de35e87d0894b1b3c7dc926a87cf18f48f143cf879e2a2a1eac3d507ce2f4a1f0c3890fde14da1eac3e717b6452c25283d50b6e0f9c1f08bbd0f3a2a321f0c41307c212923c4cea5087912961f3913b2296459c1bc84a5086a10845af900f0d8e104c90e8a8d15be2f7412f83410f1243a448783db1a05403e2098021201d243e09a843d0f6e202c8c78bd707b2243a8b3ca8d177a16dc3cecb2517462b7c12f836d0a361b0c3ce8d98a1d343a45ee43e787ce173253aca751b362c421f3d16707ce0f548a5856d15062c6c12f836d261e35ac5e1512184be44828b3d167229632328b3c3e708260f861b983e11515456691b813700420e045184d6b87d61b8262cd2170d564082545c11707350f9e1f385cda2962a2a1f3d159082648748a58d6b18b2459c1f3856d191a2f1412f8113204216dc35991370b9945668a58c59082648746b5856d133a2f1c100834122b22e028b3c56d178d456627f882ea193097c86447b98b6e1862178c25f0f720bc28abc25f05e249ac8a7c7911025452e29091478312104c2b491f309623d442c551438ada2d3a89fc36d227b097c95a482f905e19ea89dc41306e6045c91347518f3e1d4289bc805088144ce0c491b6a2430db4987511f812e162a88dc4811f15445e0788136a11f0f2c1cd40a188260dcc8578023211e028421b83cca2230f64372510b8812487c20250eb868219e2412c7fd104943a63228bd6a1c70a2c30050cfa4ce1b42864d13b070d431e1d790b88a6b2d345a0853516d13d4604c8f50a18713bc2c550c180be0194047809d252542e601f824b216f3f94201508fa11e40ca858c0610132026c21b905ca15f018400f8a30a14b0c7c1d2814101724482850c6bd0d722cc284dc5bb0c8a)) (q (ReplayFast.packedGroup 6 0x7ec500526da4da28a40fc89a8a4db08040fe894ca2e312548b8526789c6195a932c035006e0eb20aec15d1e27039409b488f83d204e21e6c40d08820f3487e84668d433c4c350888e9e273c4c3684f9f81723e7c0254bdb843610645ed5261881e0e7a414c6771052171a2fec5bf0bf9469e20a91a6a4a70d5408f4fe18c1a3f821e9c3d3043611921e4c3c92061469e1e491a6a4a317547a44865862621928c2c2dd059e0e2a83ac1db00c2034c83a50cb88a608b2459d185219622ca87ac0c121e9491e0d68190a1c300cc870524383ae14bc697510d819e00ec0f6910ca483018c19680aaa2ab1364237848491bb16540e688dc9ce303b4456444988aa11243774e6d83ae4552494c6291251373e7388e6d0a66373a91fcedd074a3cea91ec0b9009548e62df91daa46338049828caaa44f0624912c4130809345e270823b1a2d487e33c9217a4ca1b42253c4a7187d4856299882ca3b310448ec51db8c76476a3bfc23b0efe1cfa475c31711d53a9e31b8ea6a28f10548a3477383da1dca08fc411023d233e05988ce918702c44614d37881e34da455c0e511553ece3638fb28cab017432a506d806a41b2841c6fb2429174e01a85d29a2f1754841809091e71df43908047000e09fa416c14511e6125c7f8882d0026001468b521180b24c7a905cf010715481620d9224a3e312047a251ed88363eda8e6c41b0ddd472606990aca16742cc36851c5820240e28c4c32b24e9379e6f38694a30f01840328568a2fb1bac34f516787661ad28abc0990b164ac288dc12f0785432635586ad01ed431e1a8865d0d3142e6209806100c6026404d917f209142c6364828f1ed542be14482548beb17d435a503d8832088c0e150338d921802807d29f022640d27f9c0eb038130b604a8c2c9f77008c0c2905c9e3f4b8c34d4f1183be442a780c41324053be62408bb49d4f19643174ea580c2018c2044ea18dd6070a74dc065004534c60f684049a4334847808d3905d23a9a690cd2105ca0bac6984d219a420b9c7504e0789d2162a6decfe90bfd16be0c385ae9b530c94195862e9adb078c09a4d3786e60e6a65bc1e301da04ca615ccb71afe4cdc6154d2f81b6049a65bcc8b188a052c6ea4c8b827e05046334c2387860efc0f4813491ff024c47f4bf7a18615a2338c3370ce12fc67488cd31e62387c4118ef882ff05fc0de81dd01ed2ebe299931e9737060c2b241ef830210d4106813103dd26e64dc8da897231b2458486b496ef009c024498393063fca5b5c3c306ef03c435a437586ea0ddc0114b0986f62c2259cc1eb02e52c261be8022960b19c434c45a7806e169a575c321017646a254dc07909992a5e65485a11a8129de35983be937326e47034a759e763c6c21d8e789373050465b4989933a25862bb899891fb03a407586b491eb025c0538234900707842c542198432322a3e8c23f11e916be2928564888310bc8be43cf8c763fe21ccc4131d4a0e62050ca77071635b41e285af11e20f1405085af06f2104c1e78bf1175e2fdc5b58b9115d615144dc81131536097c4018440879f0f3c0888d37175d16be1e280a112c223f43e885ae92c302844c48bf115451f463e885b712c12626050898917e22ff24c4ca7513120f14050837917e22bc412f8b97176a15145848113137d29d60508bf116e1262605088fd88260de447e496184be3eec35192b4920f097c48340a1871635b405042ed9fce1332050c3c505da02842d7ca6d0a8629e2050c3c505da02842d788f19726150c5d845af91ca1f4412f85af227e044c59c8afd23da2c223e8cac90a862b422d7c5af0fa22ddc2a789928fa31f442a78961227e25aa3e8c5b715fe2e6c55e45af8a86151c4c48969227e257a176c0a105da16ba353c519205916be5fd8a9715e10bb61e2838b0826326437982ed0b5e1aac35685291a5e1a9a2d7c38b0de61b8c53c8a6d0a8a0fbc4ad42ed87161bcc2098c9901420f146de87d111e20e2c2098c991b7a1bcc2d7818122ce1634054843708060b1c576825f21ce204c3c88f1105d91f461c58413193236f437987d111e30dfc1c084c51fda16a45ec858c8fa316dc1c58413193236f437990af0b5e06048b388f10b1a07c410e8d2f015213dc2798529086e1aac357840321720b1c30285c70fa2204c3de87910f4e481412f913d05da0db46118a75160a15144b84dbd8a4212fc29a4c23868219145b44b49a3ae0f321e2ca7707892b6612f91890f1a0bb254bcaa3227e2cea53bc38b08261bec37782230d4d29ae35e8ec688f72be44bd812116910f161e28d8514d611ec1e24a6f8d7a2ce2535c3c521d22bb461189359dfe20f223dc47b04be2a72471ce7d1e3e10ec79f43c5871635b41e24535831215a21e2c535078a2fea401c80521cd0f1647183791d36104c857853507160f14089821d0a5206f40e18935098e060403a90330b56163481e84f7015229bc1b4860f05120f5c8e482bc878b238c1bc8535201e104c1e28a7714d606f40e1818125ce04d440189be94ef0f144718379082642bc29a8a6b0a5206f40e186ab0d5e01d48e290c7126a4b9c21983ff20660da48ab4a6ba1d214d4471837915e203e429389351ac236f412f84910c1e2a5c53b911b14d523c63748ad922cd0f16874853511c642c41bc900f0716084409a8221082642bc0c98dff078a) (ReplayFast.packedGroup 6 0x2ac1988ce5047e09f4829804ea74733a41da8ce2a62b07ac09a5131a6d633da826c23b0626134c01c80c109ee13c467a8cef00ba413466f81cd0b2e1f5c3f193932629413602e84d300724e4c82687cb210e412c845827d03ae074c1d08cdb22623372826d04d19ed4e869c98ce7018200a4025871b0f8643d467c84f709e233d4677938d22a94e7e1728ce4a73b04ec66d510d89be443467a539b802209f2826c46f09b24554243904d19f217541528ce2a09b4e6c9638cdb03ba4132963c53119e54136065815f1ada04e49638cdd07420cac19b8331066a3f146738ceb19ca338c67880c1047e41329cdc4f7271a33d29ccc0bb00954e5e6739395856633a29c9c49519e54e461728346a71f0ed4674538d8a5a33ca2aec4ef0ab94e2e1d78ce890a700dc39e884f0fc2005425744a980b6214a141c283109a417c00184a8a6ff4e149bf53898baa1384843877b090e4e1e00a8090a70b03041908497113120561728814a21b13642698cef19e20194886538380b60164672938187fe3372821c313006e213c39d9043047208fc3fd82e319ca194c1f983ff0c220fec518537f97fe4df61568ce8a35f000c00691aea1df179467b4e7199b6498c87747f18fe233ac0e881d519ba336c738822108f11fc6277807d010e1f0433886730c2218a428187f119c94dee9b68ce8a1eb339c18b80c1092e226467190f526f30a5c67450f599ce125c26980c119c200a402587250fd643d29bbc2a319d14dd69b98cf3092a12646788fc517fd4dce674937182c62ffc9b7c49919e5471e26984e119e233e48bb8513238d4db60e2936d19be058409c536d838e48dc66e536b857233a29b1c16319d10b2617282c88bc7030426b86750a09177e2f185dea66328cc2b78bc0858b18fc1ac93308487090c1624c5f9cf2317c0a48dd09f5b3eb4596509f8b6a17726aec149029e05446ae4ddd816e427a680c41126c533f667e82e905ca340267eccfd05ce37729b4c1c90a6204aa9a8c0db20d94d3602d934ca48b02bc92251aba6a20c2a0bdc1cf1fe21d6c3b58127235605ea9b3c0bb0936141c86d80488bfb19642fe5365a0e2174c0098484a6c73fec0f28402a6c308542d6535f8d62189c333535d86b24d6e12b811ea38716248ab80aa873b3ee41ce416d82ea470c0b6535980ca018c8b2535780ca018c030840b0d6615a294ac05f00c618fc94a4d7380be018c94a445d88ba35ca9aac05f00c24b12953c5bf232d4a5e94b806326960e2c3588ea7254d4d4600f9350a6a7107408b929ea6a30d641395157813a455a81ac6eb20694d3e02f80630dd21bac185534d863641b29a5c40d1d494abe31d9172a2eb19048f05111a2ea18c2713c6c7222135c63758ea498df13649574c0b80c601841bc8ffa9813389c6b84c07981231bc60382e5181531be17382e918dd4d2631c8630a54f027404d806500c64a9a9a3c197040d474e20b91d2a413018c0308411080d44160318061081a101a644c06300c2103c9044c6d906e44144644c09981231b41758c88a41f48d47e484cc983b18fc90746a3a4663b1c40986a318394d0e35d9340993b01dc2088641193a0c2a9a0c59924654cfe20882f7065210240f280aa927f24fc50e533d8436044c915533b88224cdc16990b6a66f008c0c7905ca66b12c42bf8562a663106c138830486df0dbc07f8388a65f0cdc31750bf89e2451240cd0bf10314cb60658052a65309d415d4c4d901648346265327889a454a094c0db0251090611d8241070d426635e90991b314c963e187f2809b0134991d10722a94c7e11185aca6370b5c916504fa09e171a98cc23b262f0c4c13f531589a61402989c1d51a5d4c3e0f385aca61b07b42d650b38d7a42ca985c16d057205ba983d1890d2919863308696931326244d4408d81820232982c6c9078d4c0e2df862ea19f16ec32290ce9d770f74702455d8aba12e263bcc7709323aea8c4c4f7231120ae363882a912b12d444a4d3183ce34c261fc033187d4bfe05c80bd0182319261fc035007230fa104c59704114bf601980b906221ce2835c43b062a41aa97cc6ed037d006e00f801b082642da1a2c34521a1333e2908379031e333a97ac7850f714b8627b92e09d4f16fc75352f38ef21ca446752178cb2472a8e4c063066247226bfc31f050529de3558a769133138444c4d7b839602fc39e4d719ae233b26b9ccf31ae6065c6bf4d719af6065c6b8467ba42e19ea348c02d05d61a4446752e980520122970c3370cd935e66bc8151028a37fa61ccc3902a205146f94c399872051c64d52dd8042046296ac6fb25854b460128068a59f037c09352c991fa046216dc66505b618ba962c419037d4ad63b692b38fd6140286ac1eb0a52148c09a4dc98aa606421a2d0d506891c2618a8708986730cc6e484991b89466e072919aa55b11bc26c8486a54b0094024529381e204ea947c1eb0271342602d80591a11023618b808c8f0b08f41728784a17b072485e8124a51b04fc674504580b60c441729044a50b361c87352838df61314961527f9dae0e9479b4a219442251410089f8a4f7032c0ee8234a4ef1bcc2d8515d817e457203dc07b05ee09527f1cfe303ba06f26b6c0ed1ad949ce0658234a4e3391c243926d801e27d600a884e92eb25d410081fd128125d64ba81fb13e928069368b5f1302))) (q (q (ReplayFast.packedGroup 6 0x492c39d87fb08e233d45b985d5092233b25b9c08324ce18448b84471a49646946768ce90bf2338c2ea803701da337402c808303a2422c38f908708e24a3c09e816326e22dcc5ff44718bf2338c2ea80ed19ba016404181d108e1492e27084dd27a633b232bccf90bf2338c01b80ed0ba245c483086110ba233e466e81d100b2020c39d87fb0cad45c60768cdd03a210842fc8ce301de020c010875f19ca12a4830c4d709c24e94678475fa5da0b822fcd38f01e203bc01082930ebe33b42f8c5f10bf21ad23afc0f101de0084149834d19f203b466e808320c24c245ff91710ebe074c67a84e919e243d69e090f4a2e302e49e1475f869a4c245ff8cf909c200e402c875f222541869e2801d003205ec05580ad01e203bc0108293069a33e4270803901da337402c80830ebe4184889d06300524ec2830c01d003205ec05581d3038e33d466f925f24ea43d23afc17b027a04e2041c30f0ebe33e4010808320c24edc149506181064f04673831527151d7e3af80828f9f18e48e5475f862e4f0a2faccf50bdf2324677434d8bde17d2042d2ed0496102a041c30f00320074010817b19c60c84189831919f2339c672808301560214170834d24750216671831919ca0c7c67583ff01060c8467c817b010a12be67a84ada76614942c6408599c60c64672832119f218a46778611063e33ac1ff8cdd011603642ad88c90ebe1f84256408399c60c8467c84f119de13d4676846f09ee33d400c831919ca0c4c673831f19d6022c042808301b200747f283ff07e633742ad88c90eb21d7c3f084af0c221f3c670823b0e0e00a483050ad83b24db41d88cea9fa307347e8483189ae138426e8cf119da33bc032883090d3134c8b84861857233da3fbc32b21591cfe05b815100911a763218477050a17fa2e9c5d3090917ae37b85b0838b338c2f58cf68363412c34e417ba79605ec39f8cf10333126c679417b8e7e33c4959817b09aa33d40cc886917fd0666679937719c61cfc678817b09aa33d40f68ceb03d6336c1d281e119be079c92592b30b3a051c9b590bc82f71cfc67881c525b2337c0bd8ceb03d207940f68cdb249633d42cb886119e614bc093874f0fee15420bdc73f19e24acc0d8817b17fe066496c8cdf26ee338c01b81c5063e1ce43b5911319b607ac67a859726d64f34105536b88764e5a889d37719c61cfc67892b30332071418f911290c3051c67941998e7e33c4959937719c601640418cdd03c607940f38cdb19d633d49df801082f74b6466f873f19e24acc9bb8ce302f60164001800b19ba078c0f28cdb19d6051443091c082f74b6466f873f19e24acc0d8937719c6071443490fb19ea0c7c67581e903ca4f6466d8cdd2496013c390819902f54b6639f8cf1256606c49bb8ce3038a44c40ed81df17fe33746758059063e43ea959c0bb279506c62e881b119da029c2c34b738092002424341b18e7e33c40d88cdb03ba337c0f58cf50b2e33cc2d584950a5a2dca0d8ccf30e7e33c4269937719c614c40d88cdf2262076c0ef8bff19ba33ac05d883883631cfc678849509a602fc2ce81b125661d3a0d8c14726ee338c9b481b127ad41869ca8bfe8e7f33dc39f936b17fd1cfe9d2873f19d6079466e805903be337c05b81ed19ea07a466d924b27b233dc9bb8ce3038a137c29983a70b4e3fc4673872121a24f7a39fccf725b24f2439f8cdb03ba337c05b81eb19ea071421d9061041616546795061a7921cfc66d81dd19be02dc0f18cdd00b207ac67a937719c60c7c01b81c50eca1dac3eb88f309be17449ea8cec8e7f4f249bb8ce3074a0c7c67b873f20c2337c05b885b23524f729efc2ab19c11cfe3a6904b26ee338c1d28cf7038a360c39f80b927bb33841558ce6a7b71a1c28b53d983be07a466f814519b521a69bb8ce3038a07ac0f681e119b621a467553d7874a33aa434c86919bd4f5626d93d3a46a33ba9e8d26317fd4f3e05c93ca836307140f481e503da336c92581b119e941860ee81db19b6418466e538ba71633aa9e6d3c9279744c45ff47f98ff21f229e4ccf324c605440ee8cdea78f0a8c67144898a6612229e2d30917fd4f0e9e08ce6a6ef4ddc67b53c1853633a29dfc52f19e54ef605d90e0a72307a409d5309854233a296ccce7050b0ad4674401183aa00d41d292d9211642743bd801105094b66005800d26113ffe33a80c1061e0ccc1978ce319ca4dfc67088571ffe4e423a5c30f064e0ca46718ceb047e0e94142874b25b14ee69dc820a86ef03bc1bb53bb8896454a9dcc13d028a04cc66d42c986220b229cec53327394e869d08bfea76f179c67b4fd189aa3f429dac151009d4ece0f6915b8c52456a9d8cce9052e33829bed37d19c14ebe94093ad897633ba9d5c7c90f963fc48258127002209fa9d4c03b019a02aa474ccf5271a33d49b987c31afe04f40568485001e00246748049076a0ec438f8ce311d233aa9d3c1cb062a1f5a829c05b0636422a6bfd0531afe05860b08ce8a0a7057c9d3905319e14e9e26984d119da4d8e7f48cee9aff05d41da8ce317fe04f41d0807f099e33cc0ba83b119d6414c67884d3093633b402785870e3617446bf5053825e04c482980cf02d9414e098803d027a0e84679936317fe05d41da8ce320a64e967e18cec9aff417c6bf505380fe022c267849909b213846778cf900ca) (ReplayFast.packedGroup 6 0x4f3c0e7808300b200d43a587350eae036497186290bdd111600e801901564b8c8a984451fca12b4204474b83a2336c9bb8ce301ea0e9467583a119ce17e42578cf902ee03cc6768019003a05ec26784d9015633bc97186290ccf3f9433340f599ce17e49bb8ce301e633b40e88cdb003200740bd862519d603d426784d3221a02ac92f8bff1046337a07acce7279e03d2312c5f9279e4ddc67180f501e633b40e88cdb003200740bd84cf09a602ac67880cf24be2ffc42d8cde8bf34f3c2578cf926ee338c0e88cdb039e03cc676808301b205ec0548337066233ac67283a50c4a03d40be84df0aa6163467a44afa6ee338c0e88cdb039e03cc67680830baa13842fc874b19ce4f3c25783a5173233aa3a5c5f901e633b49bb8ce30baa074466d832519ca4b1c3a545f981e633b49bb8ce30baa074466d80d9003200740bd85f9015a4acc0558cf109d2139467a8c6d19dd17e60798ced09c24ddc67185d503a2336c0e78059006a020c39d873d20961f34257879519ce17e40488bff002a001c245812120c51e560e88cdb26ee338c67480f319da13840e7808300b200d439d904b0baa0a9c9758ce0895f03cc67684e103a2336c0e7808300b24ddc67185d5109907160798ced03a2336c06c8019003a05ec05692b3015633c427484e519ea236467740f581e633b40e88cdb00b2073c06c8083258e4272079c795038a074466d879903ae073c67a8cdd09e603cc07a84ae8f33074466d8799074a33ac04187950ba22dcc5cc83a102f633a48308ce7089610da830cf6901064f3c5b987950ba212a467281d119b61e641d28ceb19f2418482180592701418667c86751f8633c25ccc329065e339c67293cf09512dce267848c91f733ac9278ce49193074466d8019003a05ec8bd80d519d643dc1d28ce290a719cc33a87c119f1140e95985028f2b1e542c347f987fe33923cac1d119b6020c06c84cf09e613b42738cf519de33c40eb805d25661fe43ca90708ff3074466d84f3277e33d23ccc1d119b6020c06c848d099e13cc27684e719ea33bc67881d700ba4acc9df909c80971e6402547d1a47a1e66003827c8f2b44c49e8469da35e213232bd37719c5193e8778cf88c4b1d643bd823f06a70e9413e41d186a6074467c8331066e03b483c41d186a6074467380ed06520c9483c41d18c4a33b40e88ce306a602a414685868c4b0744671913117fe00cc0768cdd06a60ccc675832d19ca4f3c04a80d902f6138447d81930c4a10e421d8cdf233233a2312d3cf0f0a4ec22fcd3cf0baa4cac9be456ba2d643ea0e8d061279e4f2c0e8803701da337402c808321160d4c054848d19da4dbc9c441d186a602a404a80ed19ba03c407780830032007403e81d303a233d4675917722620ccc67c8bff19c612bc6768487a6de22621a9c0f101de121c1a98ced095f161c2f08cf686a70d4c67c801d003205ec24380ab015a17e467180ed19ba020c2ea84e1095e337c0e3864e895f02b4898925f08e34e4c44c8bfe86a705ec2388ceb0bf2338c07680f101de020c34e861106a61ad4313935f210233921a9c4870cae19bc339817b01da03bc078847119d61a743128cef003a006405580ad19ba020c06c83bb0ad610dc21c835319ce0d243ca8757119212ba32bc17b01da03bc078847119d61a743128cef0ba217b432b8cec8c4b1894314856b0d691a76243847119d603c407786710bbe33da32bc01d003205ec24380ab015a17e467180ed19ba020c26c864f038e337c898925f27261c045ff464fa6ea49c22fac3b119d115ae1dd8666890f121c2fc8ce301da337407892b30afa33c467c84e709d213946768cf50ad633bc2ea855b22622ffc05c8ce719e614b434e8b98890f11c4675848719d20ec49b64487899e17e4671803701da337402c80830e721cec845875b2096421c2fa8cf90c9e13b42728ced19e217549c384cf2726121a327c0ed19ba016404184cf0bf2338c01b87390eb617d467c908b210e036467788c919ea13cc67685d508de4dd424345f581b217d2238c0ed19ba036423886570eb6193c2fac4f709e217d2327c6570eb611c42be80ed19ba074421085f919c6016407880ef010600840bd864f0ba217b467687d119ca1d7c3cc86110c5233d467784df0ab6214a3e8c1d10106036411f84a910ae05f426c87790aa633bc84984b90c220b323ccd15b0ebd193e00e801902f602ac32b875b08e215f40768cdd03a217e467180d90f32193c3fc8cef0fa2462c7f347f981da33740e886570eb603642ac817c8c9f11c42be80ed19ba17e467180f1003a00640bd80ab0f32195c3ad80d919ea17bc66e864f0fa300dc30886290fa233923ccd14919da134c67885130cdd195e238857d01da33740e885f919c600dc02c80f101de020c39c865709a613446768cef0bda48d232bc0ef01e211c40768cdd03a2016404185f919c600dc2be8739003a00640bd84cf01561fe467a87990efa10840108cf124be443c66f8ce708760d24339865719da1364677866f0ba2215c67286290ebd1fe626f8ced0caf17b48a4457d803200740bd80ad256602ac2758cf088e303b466e85f919c6006400e817b19f211c405692b3015633c427384e909ca33b467a8cef0ab64e3494087f90af911c667c865708e127d64fa848a88e303b466e8059010607442fc8ce3006e)) (q (ReplayFast.packedGroup 6 0x1a0401b831305720abc5ff8ce1047633cc0a890d10e361c84851905f0ed609fc03f85d119d61f041648cf519ca020c4068cee80ff05440e5843b0b36082a01fc1cb00fd00c667980d3279e1a042758031025a339438d90a301ea338c19a803e825b44c45ff84eb002205ec096804f027a04d4931412d893233b42f2858681eb004482f8857208e17441d0914119b60e9467583370cd618448ce4031a2622ffc06984eb02f6018c19891c9223201040188cdb19da33cc9318531009e441c8aa93ac807f05ec01f85e724820a643358ce519c2184416540f3850a33da045c63b0619020e0e6927c80ff10ec105401581aa1fda002ccdf17fe051403f80890116001401f801519c6339c674808319d64eec1d09056810701fc044803f1b06338a002c01902f60014195910e8033004400f806519de33dc26c8ced0bca4b9200ac14500fe0224008817b007e338c411885b00620e84675804f22a61c8421c876b2772163c00c400599be2ffc6738015028a01fc04484cf02f6020c67180f319d610ec09683a101ea163c8e890bd041633cc33780050ed217dc2f3871f19da357c39f412d99d610ec5ff814500fe022c9bc8cf719c2179c1a28b3d273d03d6267817b267103ce66f8bff002a03cc817880681e705ec2e64083802a051403f8089011600440bd882310b60e846759153087200642c791d127721f043b585d111e50066267858a802b0cd419b8ce310b633aa008c17b003a00640e88cdb01e633b407a8cdd0022138426f84d909a633e467a8cef19e215847e3847919be173419a832b066e338c6738ceb2262216c5ff401181ea33740e88cdb0106036400c801d02f6071467a857d002204b467c85ef09ee02ac00a8cf124be44740678cdf19ce2ffc0a28276802b00440e28cf5025a33e42f7844b0afa03cc67681d119b6020c06c801519be0724416907117fe21849464015802204b467c85ef038a33d4225857d064e338c0798ced03a2336c01a808300320074898918927262ffc6738737002a1f2c3e6904b0e4a1f4408e804e802b03cc676832719c64e4c00e8019025a33e40e28cf52312339c8988bff10ca17440e88cdb010600d42be8011089617bc39b817b09ee02ac8aa848519de00543f8412d8022071467a801901ea33740968ce7223a33c40798ced064e338c2258083226211c2096c0f319da0c9c67185d5038a33d4008844b0afa074466d80830032007422281c919be44c48e78bff270a33c2008c57d064e338c0798ced03a2336c041812d095a33e42ea801119d60ca41978ce719ca3ffc42b8cf10f021f349d7412d815215f41938ce3038a33d40798ced03a2336c06c807d25664f3c6788ce711920cac192812d19f233943a685d5036112b62be832719c6074466d808301b20cdc1988ceb19ca07541d290dc865b0ac45ff432783a2336c0798ced258e44c45ff84af064e339c9e781d119b60ccc67581d5065a339402d8083095912be0e28cf501ea337400c801d02f612bc67c84f70156063c47f44af895e4c245ff80f321ea33b22bec0f319da07449638cda895f071467a844b01e633b40e88cdb003200740bd8cf1239e13a466f80ab0392033c5ff8145258e074466d808301b241c402e93ac8897006400e817b015a4acc05584e919e1071632b81c519be12bc67380f319da15f467c85d503a2336c0418ce9089602dc2fc444b83ae14cc22241c58afa33e42578ce701ea33740798ced03a2336c06c8185038a0ca467583a525b61ecc73641c5895e339c06880f319da15f467c85d503a2336c0eb853301ea3374041801902f6180495981c519e20e9483a8ceb19d233bc2258837045a04f49d5460181e633b42be8cf90baa074466d81d70a66020c222457d895e339c0e88cdb03ae03cc676853301ea337404180d902f60cac2be85ef20e24274300813d074a337c675845101a2061411645ef81ea17bc66e4601895e339c195857d03a2336c0eb80f319da14cc04180d920e2051494685f985662ffa257d3cb279e074466d81d701e633b429980f519ba020c22285d519f212bc2f7c05b00ba339467784f10c52063c25c44af83a2336c04181d701e633b429984ad81b2498c83844459c8e49b424540f581e633b40e88cdb006a020c02c81cf26ee338c2568ce701ea4f3c2e8844519ea14cc26f873d0f9a27d2222c5ef19d600742568ce70bf200640bd93cf088a02ac07a84af19f24ddc67181d102ee43240798ced19b6189426c84d3221a33bc678925f17fe471c66f860110461a041d089290ccd189600e84ad19ce17e400c817b279e111405581d119b6073c02c80350106036439a875702fa154c47f45ef895a339c9bb8ce303a2336c1d28624895b12bc67c937719c6074466d81cf00b203cc676808301b2006400e817b065615f422280ab2752034406a8bff19be33c40a284d319d22ebc8368cf507420e949dd8cea888b12bc67c81d119b6073c02c80f319da00d404184cf09e213dc275873d19de33d467887cd088903d62578cf903a2336c0e7805901e633b401a808319ce4f3c3a5873d0f9a03d427884f709d633bc67a8cf1088b11bc2999393090903d667381d119b64ddc67180f5074a33ac1d085f902ee006400e817b0cce074466d817b02ee12bc67c8ce70bf203d41d0937719c60e946758ce9088a33d400e80190156) (q (ReplayFast.packedGroup 6 0x19da193c37905990c9620e91e8859b104c8f991331a62430a164c63b05ae18ca142c3b3089e10da141c0230b860b7c13bc4b5232d074631c8641071506663208a9a82f713540ec87d682c30cdc93c412d81ce491a092c19d20d503d606d83a50efd035e06b8f0305d23aa206bc2eb05ce3a8a044c32b0d0e0da2041c0bf234501fe20a83c8809706ac33784f10c6500f62098fba803302dc90a401189661f3a002c65719d200141898ce7056a33da002c011003202b48988bff007a03d4002925f09aa135c03f8cf519f2338c0418ce9264e33aa002c03d2262022400c80d7000a33bc025812c800b004466d913109ba136c002408981ea00f4044801119b60064056809522622ffc0bd80d501a220c46788cdf19f2135403f814519ea338c67493bb1b0633aa07ac03d074203d467180890022336c00c80ad22622ffc931905681eb012c676807f19e2124c67b407f809633b426a84d719ea33e42fb91a48097004466d80192262134c27084df19e2497c002ccf9000a33d201ec07f19c6012c0088cdb003244c45ff803d028a33a466f83af24b103ce1b99260807b03cc07a871b2146004466d81cf19ba012c03f8ce3270600f467383ff19ca4ec411e82c881e7012c03f8ce327060064056913117fe00cc889407f802244c45ff92630096004466d8019015a44c45ff807f087203cc39081250ed6337c0e48ddd0ae2082a079c019015a44c45ff804701ea000c0794125889a33a203fc07f19ce012c0088cdb003244c45ff938301e6073c0eb81c919ba33d466f925f01ea1c6c392905f0fd60494676938519f2454c1d090470ff1049600c801119b6072466f925f03ae33d402581250a0619d43278852824b00640088cdb0392337c92f913103322ffa07ac0190022336c0e48cdf24be02b48988bff0332013a079c07f19ce004466d8019015a025c8988bff00661f5c84590630b4e1c6c3bd8007009e09fc24085d10b0e33b203fc04b270600f60088cdb0032034466f81c901aa33c4056913117fe00cc3eb871b0079012e0088ceb003202b48988bff26ee020c6714041824a4154868403d99e6126c9da4011802205ec09d93a3008200f4676801102f604ec09a813d003202b404b913117fe01fc0258cf101ae125c113804f0e36162c474407f8082339c189913117fe00f4676801102f604ec09a8d7f003202b49b98700808300440bd813b008217d46754041803200440bd813b026a04f41d080ad22622ffc0208ce3063e46a467082ab19ed0106008817b271e04ea01ec01102f604ec09a8d7f027a0e8400c80ad012e44c45ff803d19e2497c06a8cdf02ea339c1da83b119c633ac2c3831303961744141403d99e600440bd813b026a35fc1d08019015a025c8988bff093600f467380d119be05d414d83b119c633ac2c3831f0396174434e403da26213ec008817b026a006419d816101ad006601e8ced0032010427981d119e9010601e848d19d900c63f38500803300f4676848d006233c400c803d19da03cc9bb8ce3279e13d42768cf919de19d402e84910ba203d48218cea806300c401e8ced008217447e4404184ee33bc67c803d19da139c0bd804100fe0a149278ce50c2a4ddc671823f01e60c4c83e407f84ee33bc02e803d19da139c00c804101e64ddc6718313279e05ec03f84a901ea23ea03fc0f326ee338c18993cf04ee33bc02e913117fe006401e8ced09ce15ac2e8807f19e503d600c80f326ee338c189913117fe4f3c019801102f6213c426800707420e9483180f519b50a1667584e702f607640e58cf519be168c2c54277807a04b67f48cec803300f4676801919f213749b1401984ee33d4079937719c60c4c9e7913117fe04b40418ceb007a33b4020801922ed09de079937719c60c4c9e7913117fe04b40418ceb007a33b4020817b09aa138c26d8cf119f233bc19b9076825b00440bd8135002205ec6bf813a80971754096403d807a33c4025812d806233e2025d13117fe03cc9bb8ce306264f3c243403d88ee03cc9bb8ce3062644c45ff93cf02f64e14025849709a633e438085d119ee04b46728063066202ac01e8cdb04ee216401987d72116438439b871b0ef6001c027812104f909de0ea828519d504b69bb8ce322622ffc079831309a64f3c24b87010ba24e1467c8477009608fc13b8ceb0ce204b4308878705990a160e781d719ba33d43e0867f0cfa477213bd37719c608fc02d84d322622ffc24b80f306264f3c019801102f609dc3eb908b0e361dec027827d027a0e9409a8cda84ef44c45ff849701e64ddc6718313279e00440bd81d519b609dc13e905f0e36013c09e813484ef075466d83a126f5074667490ad03ae336a079c0f319cd071624b9398836308ec014939904ce1dd439140f5827a04ca007c4d30392051c24a853101ea003c9b240f5828e12540e485310ba5012e6768ce3009633840d88cf9270a4f2a025c31300724acc267801102f64dfc67c84f109ee33bc67a805d08de4e4c07a873b0fae422c825871b210e33dc242939d0742012c19640f5802205ec0eb8cdb22624e345ff91550f961f348258725009e012c09e80f483630cec82693a0825b0c4c9e7801102f61c7c3bd804f0fa204f493180f5874204ca041ccdb03aa39c203fc4991f9233b2018cce919ee4f1c67b80f319ce33a40188cdf279e) (ReplayFast.packedGroup 6 0x3b747afc5d51ebd441e12b90c8a1ff146429450fb822e492419250f7a4360e2a603d249073d0f86090836d07c11a766038d2102921a7287ac86d201143be32290eaa1db134c2424dc780ba01646e350df84e20c92867c6b9219d43761ac90c8a19f191490f50cb8676432620f80790c820c326f9c5331be5430e73183a51ba901f603e8048a17b48fc6ff50bb8a623b72857c62f071542b620784f4a14f1acc83d8dd385be10224f2c9e51ba6276a441c5211f5d078e076923703c6220a84fc4010d693de60958f7887bf045492483de83ff07fc64780b902ad426e2ba853a9f631b1c7d846478c8e13f433b44df91fa149c81440199ec23d2426f8f491cfa3d5c7018019195930060308c00a123424456f408d89ae023269ad09b1a7e030469a509b816602d478c50938dd616b283ed2930a51343e02b805d1a1d3ed60308fb520fa17e282fc0db20bd4226208840299ff1aec67f4f2789a2140485d806c9bdf14c42978f269ba337bc6e84df9807213848444def9bf210ec6f750818a5a37ea83ec6b520f7149401150799ebe19d478d507583be08ca835c4d309ae13447c0506380564652830c4d70cea141a82fc1d52699415e068845106d1369e2d881e10b511e1635c86451b4e4154719921f10861e1438a80c10ced415635c90cea09b0b2427891daa08f0cec9ad50438a9e150c4ca503b8a2a1a6a80cc63b0b860b543174fff88220b5c8764fbb831e149407b474183aa0e943a083529127018c4494f0380b2437a755c0b900660c5c270906290cb125c4324ea98126029c28b4ea38aee2dea41fd03b107e426a738c60f1eb929365308953149a290c40689c49cdb3d949288ee09c932c248b34e47816601aa6f5c05b0622422a6efc0d50a2d2e1e4c18b870a82262a0fbcf5f1d623d4c7a281f71db9377637491ee9bb733bc87f91549baf1bdc2878d9f8d3e13340638d809b071acc2918fb906492de64c1899716f2152c5d04d818eee13326bfc2d50b8642ba6bcc48d0c0935962e182549abf02cc8384d3b943e15bc5db4c25984a05246b24c17828e305a691c05f06051eae37584e70f552c6658c89e296b3007408c4a97a5162a5a58cc56f15a9288e56b89dd03fa2ad218dc31f06363b324d2c23b25e60d4a4d1cb1916b2288c0fc89a2929326944be81fd12913426077939099ff1af45894cfd8216008a67cd0492031317e0e38c5e91d347944744353863e0d4a244c4df0911003e05f800e99ef051c9b44cf58d72427a679c05b25f933c60f0919e99df1364990404781aa011a676c6fb1b3d33ae37d931e8afb18342be4ce987de3c8a044c0d50111339e94d929685b7170416d4ce5815e4a92671c15f24f524a6278892899c3050c92145f7834e17da66fc637242d337602b8d08807700ec8144b6b86fa2daa3cec4d70f39336e35d8e48998302cc83d439986e60e62645c143191532c61bd8cb0814718440514c6f9fd23f0c2664c6d881a4172121c2430585317e0589346983b073c96748eb82d23f12410c7490ef64e6c8e0479785ce4b422f1c03503aa1cea0fbc5e303ee35022f1c23b0122417c38d802d038a32a47ae92f3056e3c6a0fbcc5f047602443c087cd0baa31b43bd87970fd61de419084e1007211bc872882119523c6c97380c111d6178c60e884f03ee39e2636c05700ba350462fc4c11e9d30767fa815f1b4637fc01780db0e0520862ea92eb0f021f344108ca9056e3d725ffc0b31b012ebe2b08fe697330cc431491d690c71aac4314b738de616a258ccb1903f608044fd4b19998225ea54dc8810c35299619e864d0cf127d61ec8f2291f71b747d348f38c7e3efa474cfc1071512a609084a891b3107c60e48c98522095243ec6f30dc52186305900890b3215c7d9813501ca44aa42bd29322da14a2226c6fb083248a4226485385a61022426d103078e35b420248378a8e44ea37cc5b50bb10d7620b86f906b920c63f88b3d080509ee27f8fa882572fd45fe864517f5011e27593da802702bc01280470e36419c3e180570066075c26f83a70a66418c009812b04f6122a416c6330c5a20ae198866e90534c1c34f4459836a1164118482380b6429a34ec69d19fa33fa11ac0d10469203609085f4900f0b7c12a47f99bd2463a3fbce5f1bca051463e47f186660a4a3e8ca6513891f2e12f8c4c8f6709dc35791fa8f3300d401981548f2b104c0e147878be645923bfce971d560e946ef477586c211b23a8c145028e30523a5c4d310591cf60e482068e6f404c08c470181a2432a34ec06719fa376c1758dea8d0f02546eb467d8c1620aa335c4df0b2a14b424293250aa1199e26d925a8caf0174637464f811e0264119439d87c6045429486b30a460e72312d0410ce2100a300c371235917e607381908bef039c0ed81908beb04040a98751203d17be1ee8d368bcf1bdc90d45d3940208c473c45a78c724cca2ccc5990b9d166e2e182768afb1bc443e456b96321722281c63b05ae104418544f58c7a480a276c659247112be32e916e895b07e496944a98daa054c38b88448927143c34f40d781ae34ec69182e51a65121e37486ed08cd11de6fe8da10282329a238c56d0ade28a2227c4b30715113637d841923ed112e0c880e70a510d761ae8466888b16d441443c981aa3f621dacd7918bd0ece1b691c4875f44e41c3432d8c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc3bc87030b7a147438553398dd21bac18253378312442a999c1371e264cae2918528a63f05cc98f9390a64f0dd45c3532585a609528f2d1e5168542d637d90b499d7105c1aa8ceaa64315c44f5531f82ea03940b950958d561abc84a51e585a64792336c4eb0cd94c560f290d8a61315c44d45307830a008a97ec18d25ca159c3598d30a5cb06342b44fbb882242dc82e82cf031602aa75dc56f1505340e1c08fba8cbf1034681450d883618fc162827106b22cf418682bf057a0f8c97343cd8ae22c7a146c373081a451c1ee9003051a34dc2fb9004851b0dcc2068363228e3aec1ee83cd051a085c286865f0d314b660b28528a3bf4b9c15f4ddd8ae22d525e6c9eb0ae22c725a4cbcd0ae228b22ebc6ed043a175c6ee4431814a10c45a44fb99f7203ca146c095051a477a968cc0d16594b3e0729314a59b025c1b452c78432070a56dc57115b53ef637d8fbca57f41ec2b1517b88d216b48bd85b0a56713dc2d44131826210d41de5243a486282a954ca2103f207f44d052a58ae22d5a94dc5130a1602aa949c097014e08ca6ebcdb30c7a4a4c6eb485f8dee044c10e885f0b614a5e0fc8c8ea527190c966528d9b620afa945c359023d4a262b88a0ea503447c6c0527d8ae2277293dc35905ae4ae28a5c40d085a452a75bc4191d6d1cde39b92c8a23f024c88f46958c6e196434a5279a00a0e2c44152758a421ad28bec6ed22f90f1e5a18b90869b0d3434c4163877e058c1e3527185a60c121d8c433086a02aa1cdc371076204d4072839aa4df18f46eb526d9686498a933c5c124cd49a62c581e70ad1499e357926399fa14a2414ce1b10524b2a6d9c6f70c7a36ca930c6f70925497e2a78b7aa4b715c450b52598a4245327cfc3151f3e055a929c8ab0a510f061bc842d07823642927c10f0045446e8178cb119f91806364828f07ae40cc3004b4f93ee15bc5a7503386fa446a148c2912065363e21683d11b1d492e07283c296d72dac61152478c724b523bad335079b1bec6448373081a400c1ee9005031a0f34115c22b0ee9490612b85cea0f341e47a9522984ae494a8f5c3e90899340e22090b699d70fa467545efa1662e3458386bd0bde2b245298a6d0d42095c1aa811f1d8e2e4a2f7c5ef14160dcc5c690b3245220f4405857117124b5431c8b931a0649aa2f7d0b3022e17ba859cb0723d642cc564836d248142ce64491eb160e2e545058b412452211c2b787bd170248fc4c681f9216611d421091cf14d947ae58386bd171a2d04914883d108e1e7c3de92471592294c84c901f23d629b2923c373064a095c93744938c7a124a75dc4151d75490e2b88b889b0740849a98d82a377107c8dd52418d7a282c56490370ade03e48178b80a47f0454817523da6a6485e08b921699d71bec954444d84464a6c2268ceaa4531b4435e8b06a397198c33280aa8c0b18148e550f783f217d2479c8f321ed486e2b88ac085db0bb427a52179b0614a287bc41321ed20360fd8541101948565a18528a40b07e423a40f781ee008a8fbc34b06ae02aa7ebc0951fad47ce0ee81389717025c053822c958f2b1c4af85471579261e5c589870a8e2dd28f7cd99203e47ae12b80f91b6d47a63de8db6a1bf0dcc86f4c39987239ba1f0c6c307c136de9158db721912df65c2856d16f9479614592eea2cf107c8b34fe3996e3f8a853ce331589132626492f8a0e70794839434f86c20d3a472c8e5214d137e47284de912723944494c0191ca30027dac8e51f6941ee472907aa05323948144d8391ca360a6a2c8e51a8933f64728cfc98db23946364e4991ca3922226c8e5089920a647288289b6323946d8478791ca1e1a1cec8e5073919a647286688c03239430044af91ca12ba83bc8e520ed0056472801482c323940b051d191ca4cfa8e7c8e526752e464728b90a393239499b51c391ca470a64ec8e519390d3e472834ea16f239485b43cd91ca0f328c4c8e5231100f6472803c8433239410c4e9b91ca3a6a220c8e50881349e4728d2686eb23941ba45cd91ca1732286c8e50a192c264728b089ea323947a84fb991ca3ee27f2c8e51fc94176472905c9e2b239478a4cbf91ca32fa349c8e50d25471e47292bea1fb239487e51c191ca49d28d7c8e5249d46b64729268a10723948414dcb91ca372a8d4c8e523d5468e47291cea2ef23948bb517b91ca45ea887c8e5221d02ae47280aa804723940114b4391ca2d0a40bc81b102d467e1b983e3240946762f991daa33345d48f280a08c0b3fa4302488f8762223a8cac2c706764ae2435c25717710bb6287863d1c3616c443582eca317190465d517186aa43228b7c21d2455459e3208079061545962da904ea2b723948fd818f096a0ffc3c348df85ae237c164428391ca0a0a8a0d14107fe47ea8a9c4f70b15450631c84b504ee18c42df87c0949b47d43578a4ca27703e40795139904e43aa526c4b504ee0ffc2b34a0593b6097c502495394b6254c52681f9138944c647291fb031e0a0a895c5f30d69423e1c08373023117ce47285f2970f2394847407380e63ffa5bccb8716f13fce169807911ca104c01e802307fe3fca3d8c1cb243e19ec19184d7017e1ec288ec1db034e08b2868c0af235243440439288808302e4020511981ca04d21bbc3770269309e2dd8c268953151c25451138df608a4234510d9e8a) (ReplayFast.packedGroup 6 0x475404644a983f2430c256437588360dd41cf80f9129a285c50084a891bf08c495292a921864b4a469c63f0836480a465c63f061a4b9c33982e307da08c44d18e591cde398c633831304ca02e46c648bd93fa080451241b19cb23a2473c82a30572398c63381b1092e21a62488e8490ab003485086cf1086203c41e879f0bde215445e88d110d228b44d692a115d922f6366800d0c1e21541f885ef21421b3c41e880b117a1b3c41e880b24662bb460688cb0922234c2408f4891a728d408089b29197284c080899290ab17bc00690a10d9e210c4078855119623465958b27165203f458648cba1421b3c41e880b117b48cc59a44938926307c4998b5490ab09c42f7800d21421b3c41e880b10aa48cc366860f08364aec09b8e1f1762048407089b290ab21a442a489996c603f45a24869a1421b3c421880f17562fac07e8be490ab28b44d68b61174e07e489d84a8909f00747dd481f8dee40ea3d8c0b520c51e5e06090608eeb02bc3cb4753817e21a2104c0bf04111d2e05b874a8caf104446f46498652415a22cc16708b1191e0698cf08af7016468743b98772342207ac03701e914760478c9c89fb00e432b44a580be47421d9c6bd076510c605e93a6810707340414283a5320a0a1afd35723910d162a1934284cf02e41a2424186422262104c1cd0411044690491ce8207412485b40fd8d7e309a00bcf131fc5003608886cd07e21ec400b8d85165a10c400b90b3020609046c286d51076174435e8d6301fa00344658977075a2d12006c5d1001a09641b688470f7a20ec3d488430e2a20f43c5826706be26c41d6c02f0f520db4932928886bf481c48e4267932223b45d48647201a43ac23a864903ea04fc42783ac801b255c0068a7081fb358c35e8d850daa0b8c07e8977001a2d1207ecd6304ae03e436a91e9108d0036017883b0f520db4932883d103603f4090851d075a00341af92eb0236099a120c103002e30346c28b2c8207040c0888ae482071b5441e880b2466005e859811115da1b5442387bd10761ea44218715107a1e7c2e884a5002e2d845d38917165226b45f386bb06da358c090900d02061d4c1d68423084a090413f884f0ef213f43b88b3f04cd005e0888431094a03e457686d5108e1ef441e880b0ba21a84131825704ba0e142dc80171b6e0f1200bc6d510761ea4579847b12f62be446988d10e320eb407e8017063e15ea2dcc5b90b8d12963ba8aec892727dc4a18201143d10c608886cd07e21744218849304623d7473c86090daa20f440584a5105224b46c28bcc8927215421885d1117a18244b186d5107a206c249895912da2c344f586bb238a1a946eb44939b0a358c60686bd0daa211c3de883b0dee207c080819f12ee32442494963822210c442a89210d9e20f440d88bd0c122b944acc5b71bad22f642a84310222174436a88470f7a22f44968d851656293c4b68af7240a27aa496c6d5108e1ef441e879f10761af46068d991b0a207c080819f135e25dc23a8956903f00bc3d4836d24ca250c507881f251122f636a88470f7a3614522896313ba2b8c9028ab490ab0444576843110531b5441e879f1052294c7458a2c905325644e744a5894a2bb23d8c6091eb912969198a228863104425284310a52148c6a291e48863044421886d5107a202c07c87b1181a48cc59647b1822248cc572443195da1dd407c902f08611dd636a883d101633fc81c8c0d0d4a171c59444a580c6007404c809b253235ba218ca3b020215bc4cd44158dee39521a6c41106990f765768c0d15f225bc94b89ee8733190403b892c8223044413880f306e60d8e644841b257619a4992924e869b34047694111a03a0442146c50f0c7a4a74414411182221824218841507ba0d8c8a38e0503be3fbc1b98399200a220c1468609045e032c069834d058510c608890ad022218241c5898304622804748439b80ae2ffa088d01d073624fc0884177991234dc9938fee8223322490b811114de1b4441e876108622fac3ba8b3315f625c452a89f1094a12b40fc82570842323c079885505d603e40bb81a48eeb28fc3ba8b6e8a3f147c82d4775937a1dd407c8bf901e6095c252477583f212a45d94601947e15c45ee4431a08617ba1dfc26d072a4852088c431077e0f2c7f78c89081e0f2c818826d06e21b241479033022218043348fb514610efe218839b86e21b241e5828f077e0f0c0f4840f073510c680e8d8b0bde4cfc1b9840f19121ec41ee8b87200647fc8028431022e043c3ba81908f6333fc36788470f7a1ec46fb8a9d17d226ec5b68475078a07e451d47b1917e296445e8afd068211d43d8843c9bef33fc36788470f7a20f44058df71a6e3fbc08b825724d64d1a6fbc373081e4d341e28325175626c45498b65054e40141578121068232dc6fb534d99fe1b3c42387bd26824d1e4d88a9316ca4814519533f8a86153c4cc533b8ade2c6a6c5c5ef13060e2c1b9840f191233fc6c583dd200647fc993c26d249d362e36788470f7a1b3437e8a0104623a4423886ef0a4213142ef8e891d2613fc33a844316bd24fe20a83dd19122e1c294810f264d11c6238893e943315b42b88a1895132a242b889ce962f27ac2b78b169643362c5904b8787ba10543598523170d4c961459324a51303f428e45bda5122e7a28ec7a902421d4c1d6823b063e)) (q (ReplayFast.packedGroup 6 0x48f4022411b94e243bc5d440fb813e005c022800d214243a4367883b03620f1449589ab023a2b8205cc26d260d027e00b8045001a428436786cd247a0fc45768c0d078a03e45f089ad174e0484240841301f5005e04f8045083e003485086cf0d9a2e4c2f7863f247a05541f885bb1e02096c00b895f106e2af204fc045083e003485086cf107a202c366811b16da48f41f8809f0c7e0d6405c81f5130102e61308b44813f1b3400690a10d9e011408d8b6d247a0fc441d87ed1086203c05c836d026e027c28c817f01fa120428d897d16a2048429d85750ac62e6c2d78fe9026a37ea0bfc17f169504de00690a10d9e210c407804502362db491e80b9107624ac4bc811d168d046e022841f001a4284367883d10161b3408d90df07e204dc31f835902aa16ec12d826712ce07d690181f484cf2b2c130d10724d5096e41e879f107607fe80f86a71c41055613390a102a907d600b883682ab24ac3678155036336145d24137826e1b3400680450236437c1f885bb21421b3c421880f0d9a05fc0d8848119b617743078156836336145d4417fa0aa465486741578922494209bc00d21421b3c41e804521be211c3de879f026e47bc4b24137826e003449590a10d9e011408d90df02ab2ba441e879f107636641d6901e826f003485086cf107a011486f88470f7a1e7c8f78acc8237011400690a10d9e211c3de883d0f3e437c8f78aec81f720ec3f685390a3212446fd808d826e04e4077817e808b02340fa804501f62a945258a5315ed03ee0228b07001a07d4046804501f605540d886cd07e215c408d896d129e294c4ae411ba1421b3c41e88470f7a211438b8843101e1e7c0fc84ad08860cec18a811b06de04048e2838d03fe055c0a986a504ae010c0ea82bb04ea096c2ee848108fe22d484e425b94a2294c593411b955218f408d41b1801a02340fa804501f6055485086cf1086203c6c288d082ab1b341f890a10d9e211438b8843101e20f43cf8aed165e25bc57c8b0f160604048e281f909020e341ee81570d4a177412b833b00864ca207dc9c113ae294c4f540b995662adc07e8ab88147067c23a4045814602340fa825b008a2aec1d98d8512ed011604681f5008a2e344a98a531591011600690a10d9e20f404681f504b61b341f8880b008a08c491984931cf10116051808d03ea003485086cf107a1e7c12d88470f7a211438b881b10160984162850f0c7a01146c289b0808b1bdc2dd86cf107a211c3de88450e2e210c407881b03f212b4221842508460cec0d8869b04f205541d28643017201140a986170bb203ec27e42c58d9a09961f88e7084c30984339826504cf36144d54265a542291c570826524d509864968a4715ce48144b2425b90522bb2051c1f5011a28ec05189d913860db489e89f681471b340fa83f11476028c1188e791b0a124a08ecd63075a3032051c00d214207d451d808d023a028c5c689e512a5028e13385bb0d9e20f442387bd10761fb4421880f04b6098437b850f0c7a120466d85dd0c861a6c19d8365087a36041d2909b0145099e6c28a0e84c328bc4e887cb13bd07d600681f504c2099c1e680e11799099e4f680e113d509860fa924303ea099c00690a10d9e20f413082c51dfe3772162c2c501c227da130c1f504ce08c41c1808d001a428436788470f7a20f440582e5067e48cc2498e911cf2110c21f82a305720abc7318c671cb209e41d2802904d21a446ea876f1a3204dc09c923704c2428c3aa80d9012638ac4598e68867f08c49548e911cf20a8c46f813702ba4caa172d0a1268228ca162ca11068a28aa133c6cd0462023400690a10d9e211c3de89a31d2239e430782af056a0a8c15c86731cb239bc7318c670172425c73482611baa11ec21f83a51641098609b81390042029417041f5801a07d459a90ad21421b3c421880f107a202c2f7923311a107d6046800d03ea42b4130426583f212b42218799084a108c19f82e50c3a19543dc4261a1421b3c421880f107a202c2f7826104ca2da4919889884cb428436788430e2a0994133934112ae43bc4d74267a1421b3c41e85ef101607e49198beb108e1ef4421880f01fa11d45384265a1421b3c41e88470f7a202c132934d136909960fc9233151e11d45f1426184c227dc4fc878513f9098685086cf108628dc51f825b8e2a203c32280fd21d6271a0fad0ad011a003485086cf108e1ef42f781f516da26ec0fc844304b62a4423a8be684b703845f78341152907d636788470f7a20ec3f688430e2a20f440589fb1472251c445888d146a284c51689cf08ea299480685b51c6612040908cdb0b72096c13081f50a72192c28f408d801a4284367883d10161b3404683f104ca08c473c89a32466124a132c41510a9046e37b8aab155a2a9c2db811b19b505560fc84ad074a05520d8c6f70236176a08ecd851455046e2878da4811b21541ac863f05c600341c18271058a106c59e830d25ce234c118808d140239647378e6318ce0c4c132811b06850236006885506b2106c1628b3d04e24aec09b88d30c7e0c34973823105c6280472c8e6f1cc6319c6ea8313074a02349698266811b2154469823104e2106c95d8137001a4284367883d10360b141ac8383167a232c31f8a011baa39bc286929506ea0b8c4228717239a19fc34784a903623a4c3cc8e89023a) (ReplayFast.packedGroup 6 0x232c88f85628d2705dc1f2893f07c60ad415782a30ba21bf41c18c89081e0dcc07986ef257641bc00684a90a4e132c26286930bbe17a45cb87558c261e642a7823b04fe1de43b88755005a448a3aac755182925e617589d30ade2a021e6c4af079925be0ee885692db369c11685b08c3f170c30f496b9b520da243ac8750a5125a625d882c92cb12042a28f4492c72ce4617495f9c0e4a024aed29318e1187e2f9861f00c61872446c0a9198d189e04a80970cdd187e0d585f30c4e187c04d888c92b30cac1b449578cfe405242ac85517ad254e3078f78929f07ec0fc8b5c929b15b45e94947801a286a499c9a703fa25fa496d359095e187248bd06f001923b68598b9691bf02a496648d38c1a435a468c0a501260da2465c191221522d665b9135080922ce9548978915304ac7b14805900a483244cc1d71c8921ce2c18872911b18747f6866e911719145f2488997ee1592439c8371eb5219e6568e7d028a380a42acbc30aee2eb241bcbdf179215dc5da48298c72012a3f6c639218217ca3efcdfd1e720e9476d47558eaa354a3dcc55b19911ea631b869e8f33326c79684971e491d4668287511a3109fe975827f06263cca286c50d1eb91e166c8842d0ebf35b41de47558936125c6a54655893a1952325c64b18f91a9e73884a996f2260c25446919dba05246f2468fa77a43840578d3e8c6b3fa47b486348cab3d144548ca88c973b5c24b8eda8097012c317461d8c5e18c403285f28c2f3a4466981451c3d184e63c8ec3092e3af2174ce971a4a0ba476645bd8b7a320c24a8c7e8b7b126424d8eea8027004c7ad454f990a3bb424b8ef48a9b3cf470083a51dbd14ee04a80a5045d14e609581ab1f4d14de5c08ea31711147e3ef8b948a3302dc105450da68a32b2115c6fb045512a6254854b0a7a265a254c9a70a8a2e82251cf591e9a1854784449d893a329c24a8ca2893b1264439447b84764bcc98b4423995a3d5c24b8f48883b265c5d081fb14290f7672586d08757153c2a1899085cb18fc172439d8d7635da172c359051e18248ef830c801b003459a82e5001a2cb21bac5110b610b9667f8ec6824727a42b78b1481f7095c350400d81f60034172812306ea28b42b7923f177d0dd6172800d0d7a1b4441e880b022a4904079412382460b9635e82e501f62bb41b6903701f20dd41ce8a2d205e15bc5df439d86da1af481b80f914a6273c817856f14fd0dd60508be885cb0b948cf800c85cb03ec35e86d110761ea4576836d206e03e484c82570a521acc2088ea505c90bbe31f806300be46ac18442ed8dee0bb207dc0fb203a0032091cd8300190476163883e81f70dd407d86bd0bde150c7638baa81f71af4368883d0f3e107407d811d075503ee20e83dd06ea003409186bd01f61b444218715107a1e7c3c58beb05de0e7457242ef843a044c20981c31526019c87583410c260bba1eec41d024600341628ae50d7a1b4441e879f203e03e41d5d02f26610b16089916e82470dd435e80fb0da2211c3de800d027a0b146c283dd0b7a048c5718a45144611d2091c5ef0d7a1b4442387bd10761ea442187150fa620f43cf836d2132407c091802f0756287c5e780a315090f761c582c5801a10741628ad724fa044c2b688b715a50b1607d800d06ea107409e82c50bde1af4368883d0f3e407c84c802f06da20ec3d488430e2a1f4c2de81230756287c2b7819f176e4b4c2108110875715c4517888909fe219c24e86771d56128a091c42502460eaa1bac6bd0da220f43cf837507ba11ec535842301f2407c5658543158511ee35e86d1107a1e7c20e811d08471bdc81782ec883b1af49a043dd882a0dd21ced01f0d4e14da1bac375073a34a21e6cdb10d350e761ce8d848753486c4ed439d8d7a3b1c1ce8b9f0a922dd21cec54317190dd6006885f0716217c20f900f2042148c13c8b4281f70dd407d800d247e1af41ce437581f61af41ba80f9205e0e767638b4e86eb1af4368883d0f3e3b1c1d4427986b2351431f841124e103ee13c800d01f61074948839c81f7003413c811322de0dd407d854310be17ba07dc6bd01f509e658586bd0d9e20f4405827924662d5213cc00d022629ac1c588b72285003613c89bb001a151c13c8bb0867f1aec7634279867e09e4006896b0a8625a219fc00d04f2151c2a78afe84f309e419f43ad8ade271a13cc3ad001a09e42a790ad0bdd0eb64c1800c84f300342a7854704f21b345308ac7227e2dd21d4d01f15690dd65598a5d227e2d1213cc279067f1af400686cd1d8e0cfc4c8427986ea09e40064375801a1534805433f8a86261a172cb430d66005c169827507524222162c6bd0da2211c3de883d0f3e47ba13cc54f082a17ba133c19f203d09860fd8a5e84b707e445e41f595b6277a0d8cfe71101066674d819882ff3d44913415784e243720aac4ff065904de10090cb0885047607c901f15c9027e3af840a808b36fc669814b1d21005e5a182d325dd003600b8b07002e003408e8045013e1b341f890a10d9e20f44058491246647c4586409f802e2cd2022c017001a2cc200bc045002e027c89b85ee813f0034850809f01f62db208dd02d181903ee367883d101648cc5b2409f823a027c07d8017008a003489b86cd07e216ec85086cf10861c54407860f0236120466d81570bb9046e1e2811a823b))) (q (q (ReplayFast.packedGroup 6 0x9c23a8c2d3078d1b2e1bd88c883c7078c98246938b16381c27b869a8cd3150c5d1465f8b063d6c7a28f531952125c29b465d85be349a32cc6fb0b5a11940f6858c8c4b12d41644605903246322ffc215044e12ba2fdc17502e2077409d45f1896a169c416862709d636022f6c23b25e6024208ecbc3178a04745e3453985b2197a1f2d29b22f90f8e2e683931b9616c21e5c5bf0c090efe25980aa873f3fac8da439d8d5e18b21caca191a750e4e2e684cc871f12044c543739df22e5a1b1c08f00a50d4e6ac8d39182a354c6a593851a55071601481c486972fa45f2839d17550c961b280f2850f16cc2e342718ebe1012136c4af0c5d05de0bb93588173322405c826d1686493c29440b981723fba08bc201022d09568e5924c831713dc41641778d5e461a05cc3cb0171055e287931d1b65045e0fc89ca821f08040fc8a2681ef15c44f940f3a5c6207a05cc0b9069609c40798c89249d02e607b810f226e03dc49f817707c6103c1b98c89021e18dc9018325022e02e484240f782ae24fc07b818b06e6103c31280a704aa13c427b802106a5062e49f810f0c6e103c90180f706e6197414d862905be1bbc3428d8124020d7c23840f7821e42b40bb83e5127e03dc1f1840f06e60e3c0c5839504da23446818946831705dc1f2893f01ee043c0c5836302ae0dcc2078c8907c60e7c14382bf06a20a6c129802107261b2c93a4393801a232c05384b907250a1e59e8286873f20c412a839f2519062e15688a511d603ca07bc10f0c6e0d8c49f817707c6103c1b9838f19120efc1ca826d054e1a645a184bb0c5a18c42f982dd01ee062c94d43bf877e043a1b1c10f215a05dc1f2893f07c6043c15783bf081e00341b9838f06c5106e91a91a50c350efe31b80f3081e322495d87550c390d364bf894f13fd055e08783bf02ae0efc087834d226d0efe08790ad127e0dcc1a6840f02ee0f8c006838f07ca0d8e2548362873f0294170827e872712a4118838f1196160c41b80931dee3e5c7d28e8f1d8a3874029832100ba13744258cd0869b05dc08786090cb2337c6de8ea705be0a5c20792bb1d350d2e169827106e624fc1a6834b225d0a1e143829a871f32dc88581e908090d8e1188a010ea237521a9c61b11950a6e201843704ff100c0f28408821f1f3c08b817707ca043c30783e3127e09fc00681ab0256103c1b9829b19b24b9c15982ad0542356c79a80f31d963bf445a823b25e6388c02983532402254a14dc93f021e05dc1f2827f001a2e5c09581ab0c1e14e424d84991f423f247c9427f8f9e05dc1f2810f07c60e541c7839304fe014c0478527257617cc36586b484ff05dc1c9839507ca043c14d8b3d0c1e09fc95d836308e618e425d861f0c650d8e91a914926910a6e0bb839507ca043c30782bf0536017c5dd82f7069620a42e1924e853705dc1f2810f0c1e0e5415f8393127e0a6c31d8d730f010a6e307827f257618e430f920f12d60354239427f8bde2e5a087c177021e0ab487d893f02ee0f8c08782b9055a0a8413f8053012e48ec24685fe84ff03cc1c7839300a6024c88585f901ce0a0a087d23d021d06462638fcd0385043e087827101e605dc1c7810f04e20d8a087c10f077e09fc0c88529021e09fc1df8fc302ee24fc1ca8771049605dc1c9838f0d26100a0c8c6ab0d5e3f0c84a84eb0bf5043e0bb83e505362e5c13f810f04e2106c603827108364aec1c7852708e619046b98669249e17c4637807b057d043e0c8829b04fe05dc1f28b97021e0e7c0bb425581522234740410f82ee0e541c7810f0a4e11cc49f8c8911a217c4334848d04aa0b6496682be877f17b426383bf04e2106c31d92af06160b549278c06877f05dc64483bf06e6103c644827f0d26100c3aac2df249d1a4e0bb8395191224fc90091b30ea917b60c8829b04fe05dc1f28b97073e0e3c29385ed08e50e7e294869308e61acc14b848d0f560e7a14dc29b0f9f05dc64483bf877e03ca3c0c30b05aa493a3b8c781057d0a6e13f8177127e42cc006838f0a4e17b423984c7072a140c3b8829b0f0302242ff477182ee0e5413f8c890eab0afc145924e8bdb3fa42f687ce8ea32ed43a889be84ff05dc157827f01e51d460908b3a8bd31d4465c82eb187109fe49f817707ca0f8c0c882b5055e0a8c1c783930ee24aec64486690ba20e0c9278239264a095416c85271e2a177c2f48b97116a163c13f84c7098a12ec2e68fcd25ca26fc4768751197225e461c427f922e153c3aa86130f3241a485484c104fe4bfc46587790f02154c3ec87eb10ca3e0c6778f9490cb41ac282867519aa21947c64917937e23b62a28bb48ee34aec6448669001a201c927419182ee0f8c1f2893f03221dc4156840f01e623ac0298627012e1bf4307906f001a04ac29c85871f423e4c24a88ec8ee305dc1f2893f0dfa23a40bb83e5127e1bf420783e30322183c1b9891701e609c4837800d200a32dc3b8491786e6103c30786fd116a245c8378771846206ac0958e9519b2388c0a28933129514e600685388d2714a43559192832324fc0bb83e507c61a4c15686fd081e0dcc07980530126442c47480e701260644377911f097e186a349d23d0d261dc2468cc89249e3ee23b8c373081e32240bb83e5127e1bf437783bf23da03cc95d86690a4e12fc927828b04aa0b6415f88d106d2) (ReplayFast.packedGroup 6 0x452c738423f806e08fc18c88228897220c225497f8d8e21f240bd2d50c7209c230cc8170c31207e94d84cc8ee307e450643578d921dc2039c37923b247e4219897f103e0d5c039497f830a17ca4becd87231d25ee1bb901302691f1e36482191686008c3e38528861306a4184497989523e8a4b4c6e90dda11b2444c0d326010dee1bd888892b318e404b84b30a1236024a5c37b05123fac9438d6492431b1c479c6af0d662daa3e3c37d01ca1f1a278c6c9051e13c2412ca6d04be2b220aac155104a03f244ac62712b1213e1d8884e84f309e4011488984d635fa435cd45002d169e8fa85a704ee47ec88f81e711250dce1b98bf490af148444448318c7247d425a818a8f8f0a3c6f047719bc20394611470b86f21dc22fec521223513c630485fc84db18dc13641618c3a18cc27881608d1b1a34266466585a6006a1f3c0a9066e35e21e6d187266a02aa145c64104d63a6c3e38d4484cb018c691421980420dec1448c22841b044c46841b784ca06dc289850f0032003431c80f70d9a42e410c91e30d0a12a481086af0419086607b8019082602e413281b70d9a08641f886891eb9086607b8265036e086434283e6843303dc00c800d04ca06dc85c850f0a1612ec20986390c5a18c48c28219021217ca106c28b041a0efa1adc4130e150a2e209835a836f09941458019001a18e407b92032596084411081b6851703dc00c800d04ca0f34863828a879b0064006826501ee23cc85c867f1a4e19742e1924c8517104c85c8fe50cba0a6a027d0db009d06de31c86eb036e133403284b307990996145875f04c90b6e26081e70cc9099600c800d0c721b3407b828b04ca45cc2098d271fca0b6c16f829a84cb02e4132471984e609148a846658c721334316919700ea224a22fc18508110a2e22f80f7043a006400686390cca45cc2df811320421aac5a1828b1ed64c2c42b923703d6424c0de466588be03dc10e8019001a18e408990210d5e199428489688ccb18e42d885ab1d4213040c5c18b0c59117e00c86cd0dfa003431c91e301ed106620991fd0d5e20c21adc10911610b5665686051a85006605c801885a3091415d42478b7e2252084c185021206f200cc0f70cca19044878ff901ee199432080790832248441e880b0032083c10f90c1048e41bc22992b921920b4412b80ab0b964af425985b309d618b2123c80b246603dc332864100f2106412381c108a64ae48648245260d091e07c8718803303dc3328921107a202c03c933d26aa48ac96280f9021a32dc293923300463f0438c85f305aa406495c835b22ce465c27880471f9e117c029824708f2177c24680188e33190403c8aed10d6318a332c0f70cca088c20c80a103a21124882870a8ccb199437d919901ed199607b841926aa199438580a08ccb03dc210894b0142140c490883d0cca260c646836d0e321f2c74c4953968644aa4a5c0f726aa10640898eb7037a41cc03a894b0142221c0c287ed1129252e07b8419022606f41ff80a1110e061421787ed105122664a588991b81252e0e781d31c01248636a86d10d7a2c02458d24d05be008a44ad1cb077d20ee2598440877f18e4926862d230a0efa418c4b50b4e225497e91528e17248401e4133996e04cc1c092248ccb252c5584503a5320fda07bc0b901ed13b620884a50cca0e046a24123896618c207bc12301ee0034276870b14a64264649825701f212944ea902f1d75129620882d7023e140c02f8fe502062234252470b8d7a2bbc4588abb0e1629244258b188e171b444218715107a202c875896b0c860a1c2d344ed81ee00345588a5313e62964460884b2675048e38580f7001a20ec4a9860709da428436888470f7a20c4210812312f2408c389833b023e095c84c89f292f31c2c41d80f70c0e00344bc8afc824703dc0068831084213b4850897b0e260cec08f82572132048a418c2d708224764418840692f7003457a8979a6ba42624a3cfe5128d254e07b883b0e1625e4006483b882a1c2e07b800d10761c2c4a9896b22ae0fda490c2df020520ee35e894b12411c2e07b86f7001a4a7428783f7079e1b444b5883d1076292452c8a990f3e407c1b685b501f243fc385496b94a62c621fbc52122610f3e304869481ef02e41fb83cf0d7a03da1e7cec7079d03de07b8b2487ef1bec8ba83f7079e294c5358a5887ef0f3c4908ec6879f25ac32083cf14764b541fb43cf92d60f3c30392290d4125e68ab884a92d725e44b5860712f325e45298a5913aa1af463d856f01f240bc5414979a48e2bb24b5ca5312a72a342b889d49297294c52c484b896a0b2432b86af1095048e09185711295253e4a7856d0ade272a4a7ca7b0ae227224a5c56d13cd199616b92390cca0a6a403c37f100d251e8ec8e0d023d24ce2df8b90922f151c1d948078b86201a13cc01f04f122d62e088b490430e9441046cb8b821b2a476c6b324f1234694f92c6919702e48a640f5805e03d2464c0bf1fa122d61bf9324914b10e4954486580c63fca425d15b22822932410c31f104120c60308fe4894b031c252481f8c760b5c8ed8d012396012a40cd2a321cd1f3e18b91588f573a6c95f4781816a3c9a3b8c289100d1d7e3af85470a8626323afd25f13311d561eb8f5c8cd332d429445498cd214fc2a48b7a8cd319a45c4427186f21034216922d0496)) (q (ReplayFast.packedGroup 6 0x252217dcee305f63b3c0668c7d01a2397c01c88b302ea3b6c04984df091221243f3871f19ca04f428387f689130bec76780d11cbe033463e81751db6135445980ad0c9a00c44598093210e1c7c2448ce51bca04f4283c14b0f5d137e72f805702ea3b6c26a88b3015a020e04190f885f7015c01c81751db6135445980ad062e19d43cb88c90fca1f8c72f872902f63c0c0658ed51c6231f401284de838b24a476b80391dbe22cc0ba8edb018e03147678e5f09823b6402e81c51dc60c5c33a88c8838b3b7c76c805d018a397c0e680c71d9e030c63e803902ea3b6c45981c51d9a0c4438789c91191071676c80c318fa05d476d8507038a0bec4c541c598fa071474b450782ea3b6c26a88b3015a1c6c39287c30fd6439428389c98ba219cc31349c7898234924e0c1971c61252639f8edc9253025c2464921916605d476d80ad0a01246e63e802502ea3b6c26a891b116705d476d80971dba1254433c48d1dad1c8e6c48515897a3b620bac0c9019e349463e8723231a05d477180cf18fa14543428edc8d270ffc71846858932188677086031dad145638e8729019e31f40648d25004a034c72f80d51d9e02b428a81cb038e3b5426f8e308a2b1c74394872302ea3b8c0678c7d0192349406a8ecf0bca145225ec193032e38c407384bc8bcb491446782e305ce3a5c5cc8ecc8a2b3b6428a85e51dad145676e871b0f861c7c0ba8ee3019e31f401980c91a4a015c0698e5f01aa3b3c04984d922aa4ab421889210a5a174476a8ecd1dbe4b8c3e086210d0a145434945e582ea3b8c06780d505861a042f286268e47033c63e80d31cbe13860a88edc89bf01b417383a387fe3b320bac0d51d9e0c5c0678c7d00660324692802500ae034c72f80ad1f863b5c2708edd09321cfc38d871d0e4610c43eb87290f363b540e381c91c6237940ba8e971ffa0bac1d14175819e034c26f81751ad9137e07680cf01a6024c04788510776008c12484de8f5f44646c443079cbe31f43fb814b060e36223c2c1870a4a47ea20cc419071517c60f58e0687cb36c41f2425b84b625220fdc1fb116516f615a829f03ed153e0e587d688f30b4c16f80a086eb089c1ba4469831e008a231d1732395109e0d58335167a012a1e0c3c1084e319424a8c66884f125c24c8e8887833a0c630849b1d090efe2de854e877b3d6465784971e950d861b082b7053a0aa475a8ee11a2e3d921b0ccaf0baa32b414f8c7c852b154c2c14225871604c60988379269610b41ad413187a210b414a848708ca04c41e883792696363c8a5922d05ba4c6c1b0862d044a468c26680c5077d0d864c38627077d0a5614a8361026210341bc934b245a0b7498d83bd1a62443c1dfc6391b010ef61e88d91085a3d8414f83bd077e321a14ac40d052a118c83743bf82620f446c7914b044a189214ac57506c204c41e8840d1b1e452c91682dd263610b423486e9044a18b44c38d80844b1abc3548563078104c61e88d8f229648b498d8d91085a10e4311862b1252270437d8479052a0efc1128463084e17c411283bf07a20de49a58d91085a04c22f8c3a1053e0a747b28f3f1cfa32b42f881d925b602dc643846b10ce41fc701442787423cf47b18eb31cf6072c19184270f5e1dec1a18edf053e3d82112cd9107a248b416e842d04490efe21683d31b2206041bc934b13821bec916914b125218ac1b083be852b48b416f8d91052a061474d43d387a60c6214acd9107a248b416e842d052a08962328319044a12cc600429587a20de49a58d91085a0a54098c785077a04c464384b7069d27069168623258526ee10f80aa937307b48d749b5a2ce0b4c69349b38f9644e2309c61318ee126c24a8c72935f1b4435c8b8e935b3f9420549a790e63c924cdc5d509c24bc245ec03900ba136484548a586260d0a0fdc13d144222940fd8b568f531ea4582425b917a07ec12d8b5a932f00640064993994a32ac2ad8c52931f051c0a48c6a9317091405c82728c4b18e431285f0859347e435882c89307044c209821d038524860598dea91e73cbc439cdef1bea14b46f848559856357442a8c8b029a30d242acd5d182e306a2c6d3370b191f1e4ba898e8d4f26e4612814f028630f22e9cf1125d90e3e47a8c7082830504707434d8f8e043c4c186cd069a3b743538f5d0632174c1c746a79eba0e8497382b70562350478d8eb1062623ca2e9c6a7106e3b7424883271e8a160c32f8f5b0d023d7c42a4537931a26dc2408998871f260c2e9410f869a043c1c7837906ad0e3e791838e821f0d3418c8537124212a40878873106e0c9a490c34d0d8e08643638d2711330464584924a8a6f14dc1c7c4a9071d14de4908528848314dc120434d869a0a2469389830632174a087c4a9021e10762488f44871f40bc439434d913236ac18c84a910e60a3c14484a908363d14693810f895208c473c834d083a043c1c788a491330a3c35388991c4d26263758ea10382076c939489985122d0c1448d27051e183c7728299053e0a941448319046217141fb85290b060e8401180d901ca039c1da8899131232ac78e8eb3008238024c3c4eb0cdd0df61be901691e74bcc1a148a9906e14a2120ccab1cf63b7c7b18f47016e090241bc6ab11e5205e0d58583106e22a218cc42d06321bec1e891d3102d208e0108272863340ac25483d11b1e) (q (ReplayFast.packedGroup 6 0x164c077d1611dbd00d60038edb1dba020c76b806f1bca02b401a8ff51cbe02fc2ce81c911c23b8415b86031d9e3b8c3cb84d7062e1c32056c03509363b8463e82b1056e180c7fa8e971d9e3b8c72f80c109ae0c5c33a859d03920e6c69284c1072e017476c406f9dba001c76d800100de126c63e815b00a501be76e800700de3b6a041cedd000e3b6c24a8b7b0a623794037c8ab1cbe16745c4406d8a6200fc0ad8de4807f14b42988edf259e3792003c00700633f0c76b4007800e397c76e800309763b642378031007631f424c866b0be23b7a01dc15b1f8900a624c8028806312ec76c84d9098e05ac69280071cbe00e476e80011bca14c40188ee1005a12640298c7c805b397c6f281c90162000c0b982b1056e3a5c767802d119e0bac39587271fee1d242188311183a3b543498ecc806314c423780030cd645546ed8edf0f92154c27485891fe2079c60e8e30800f3b7400184c70976349476c80071fea056463e8de5093214c4014d32319c9001e76e80031f8a31f424c898c8007001c001869118f9000e09e8002800f04f40038e5f03ba04e441b9252801f126c76e400989ae135477191891dbd001e09e84e118fa000e0298001811e024c00186ad0012397c17d8d25018631f40038193000204f40a583071b120dc444c400185f634940618c7d018e3b3c0008edf0012397c0ba8edb116602b4014800f1d9900a601981cd09aa37ac38f90d2801f0bec69280c318fa00cc0638ecf00023b7c0048e5f039a05d476d859709aa000c35886ad0d6602b484f83fb1c623b5402c843b0e11001e17d80071a4900260008edf012e024c04a8dcb01a2349476780091b1200a43ac8031001e38c40e9819b01ba05e2018c0290e56024c04a80971b9634940658c7d004a02b40364029801236240498095012e372c69280cb18fa22cc38f8ce5029e3b72004c00900023b7c2fb8e3103a6000c0498095012e372c6928057019631f401280d11d9e05d476d80011dbe1354459868f062a0c4476a83fb1d99002600080030d66154c2b281751db6000476f84d50006024c1fe8ed508020de40ec8ecd0012349406180c7018a31f47678e5f19e6165c21d876b0a3204f4183400980060ff476a84011d9a000476f81d902ea3b6c26a80ad00123b3c06880cd1cbe31f4019848920a50026001802903261004766805b07fa3b5418d80011dbe07640ba8edb015a00c463e80cb1cbe165c004843b033a082c6c4813d211d00c60ba8edb00023b7c26a88b3004a4ef2014c1751db6000476f80830052397c0038d25000201bc76f402982ea3b6c0008edf09aa000c0568597039a00a476a83b91bca00c42bc87b50eda081c0a38edc8063000476f852f1db900a60008edf02ea3b6c004820908763b3c0668c7d11ba3b72004c0011dbe05d476d859709aa22cc05692b4800f05d476d80011dbe000c05680c3018e031463e8ecf1cbe00cc2cb800707723b54232843b062a08243b2817b0b56231a003c1751db6000476f80c51cbe165c06180ad1bca1fdc39e87690e3e0022000cedd006231f40618d25019a3b3c00180291cbe04b445981751db602b4049859d0076065c0778e311db2003c26887810802000400381b91d9900ee0188c7d007605d476d803f0052397c001812d22ba1d9c394803118fa030c69280ad00d504b60e581c91daa0ee46f2403b8186349400186ad0d66023c016802b1d2e3624074803a807f00a472f80030d621ab4049813d028e0ddc6f240318052397c0ba8edb012e00c46f28edd007e219a077c19d038900fe298874a8063000c04980ef06f204ea014c0030d621ab404980cb18fa00a40478097012a470476780931b9634940658c7d1166339438e872900061ab43599245119e0b8c4658e96805304f41bb8690801f000c35886ad0d660b9c84f8ecc801331f445990d280073b740048c7d05f634940628e5f02a205d476d859d018e3b3c0198031116602b4049808f12523b5c269803f1dc60c5c33a8797001e4d9c3f18de50006009c01484310fae21446c48e971daa071c07283bb1c6240a42af812c807f0bec6928edd001231f40628e5f02a222cc86981751db624a476b84d305f6349476e800918fa031472f81510b3a031c7678031015a1c84392876b0fd61d147708673090a00fc76a4485812e023c47f91bd228a4b842d885df0dd6157c47242fb811e025c018809505f6397c8e08ecf001231f44598485248a0b8c17582e71d2e262c76644bd89a23b62242c00918fa3b74049813d0d22053c3d742fb801231f40128edd006222cc0ba8edb0b3a1cfc38e87250e521fac45981751db602b4049874300d614046c484d10a29071625e8d88801300244948ed6801305d476d84d30196397c0618d251dba00c445980930ea61f9c3f290870fb21ca43a18d89038a002424285311bca056c88c41c5818634940658e5f0e863624056809300d607140c981970aa617e471841c5815a024c3a1806b19de1c8a018c1751db63b7c01880838b263b72018cedf12523b5c0e28d250062397c037c0cb123500c602b803902ea3b6c26a88b3015a020c17d81751db613540188c7d019a3b3c18a83111daa3b3449087e50fb21ca40378ed908de199c349406f815a025431488cf1d2e475c17183ff138201ba018c1751db6135445980ad0062122601288b30e3e) (ReplayFast.packedGroup 6 0x36c00780151db6165c05f80831db2136c0e6805d00061f3c77180350a0a1f9c3a4804f874e188201ac0091b12036c00780151db6165c05f81cd00060cf4770820b0c061da476b8749074d00a6014800e80630184000830f015613ac7718323063a0e8c76a40159dba005400781cd0006165401882070162013a018c7670e52131c00480351b1100560048d89033a013a007c0831db23b7c00784d90229003e76f800f002a049476d401580d23b8c76e800f0d0a31f400a80311daa072c76f81f101063b6402e800900023f140b781eb22c2224c76b8ecd063600e439d8ee10f360ac415b8e97106a3b3a007c0691dc600c476a81cb1dba3b7c0418ed900ba00246c48001025a31f401380b70e7e03ac38e872106361ca43b5889300de003c692859d00d504b60348ee300623b5400a814b025a0c54093c1271d9d052e76f80390229005676f81f1001202fc05880bd1db63494767805f002a07ac0b792e6825b3b7c0348ee309ee00c476a81cb1dba020c76c805d0012362400087350e761f5c394879b0eca01bc692805f025a064c0ca87771c620b8c0f380ab065644a4767412d8396020c76c805d0fae1d940019059005a45742c78ecf008e3b6a037c1cb00123624001819d016a230c016820505c63b3c21c808880d300c476a81cb1dba3b7c0418ed900ba00246c480030c860c8c0348d25005602c40ce806f01d6458476b803908de37e470483610eca00b476740eb806603aa037cedd1dbe01bc63e8499022901be0348d25001236240ce80b100623b5419181cb1dbe020c76c805d22c23b5c01c87351dc21ca4158806f118501a676f8069024a01aa075d03f0e7d01a60188ed506463b7476f91611dae00e4034806b898e3b6a034c0831db2017405f859d00d635ea018cedf01d600c463e8ee103da000427491af1d9a020c15882b71d2e3b3c0348ee30d020cdc33692a70f8101a611e80831db200246c4861511aa013e2638d24806303ac76e804f093200c2027c0b7001236240138edf03da000407584e9235e3b3476e873f0e3a1ca42638d25033a01a43ba82e9009e3b3a075cedd0012362476d80b5017e167469280eb18fa009c24d873f0e4a01ae3f5806a81d703ac093c2b71dc103ae0f880b51a4a02e476f8edb017e3b742ce812501d63b5c01c800100be45dc77180831db201747678797062e19d439987e9172a1e6c34c8349068e0ac40f98e970bd62814899858281d7000402f91771dc607b427980eb01560c3c1948ecf0f2e19d43f487fb22d6194a092cedd092a04568b08ed681d7020c000877303da46bc95b40e9908210c43c940b5801236240ce803e815f49a42c140ad8aa612e2041c083138d021e000815f00a5020e25d80091b12068c01f406f9d2e0bac7678ee1001236240158003056e31f4057915e80db3a6c316403f807e01b2027c2ab1dc100fe01f82b11dc100fe770806d1d2e00246c4804f01ba38c403080db1bca3b6c05a802b0006000415b80531d9e057c1758ffd1dba397c397859d121604943cd8087039a3b541a38edf22ee00fa036cc7d0012362476d80b50056000c8af404f9db602d40048d890056000c45d403f8cea3b8a01ac7431a4900b605e9108805314b476e4025a2c60122007c0091b12000c0f581e103ce379472f8e31032a1cf2004cedd000e163c001800100123b5c01c800f1db6131c6928057004a3b6426c802d006a31f467280af00521c6c390852d0a6200fc3b58edf1bca13a42d181eb1cbe258c62f8e3100c202ac1d8830f0a9e3b5201ac02d00123b5c0078edb1dba00ec6f2853116f500b60048ed7004a3b6426c800f1db6131c692805700723b7424c8c7d1dc200ec7e28ff51bca14c40164025801e12ec76d400f80123b5c76e8495001e31f405d802501763b7424a84d321e6001a007ced71dba12540368b7a80133b74000800918fa014c0ad8de501de3f0c76d80ad16f500260048fc31db500260278d25006a000c76e849b19ca1c943f587210ed61c7439480af001e001c2c7850109aa135c2688edf1dc63b6445680650bca38c47678c5f0012397a027cedd0006131c76d808318fa02ec24d804f00dd020e00784c7006a017c01180010eee001c7fa828b0b5622d48d240359dba000c0008021003a036407280e71bca38c40e780351a4a03bc093874f0fd601bc63e926d00a501be2638edb1dba001c2c780bb093601aa01ac0e51bca039c71881cf01d603a406c8edd000e163c00180ef024e1d247f887690e42317c72f8ff518fa339424d8edb1dc2139c2474025806a1f9a007c0251a4a131c000800f010631f2007c0251a4a06cc72f81ad1c62071c003858f0006064c76d80bf040e1da438f800f21a501ae26084bd0a01003e0078eda804b064c08a8c7d025a397c0128edb001e01ba012c14b1c6206bc0968e5f022a31f40038edd0326009405784c500d63f2c3968edf0ed623720a5c12d1cbe045463e8025015e001c0c9858f000645a462f412d822a064c0d38e31025a22ac6f2412d91de31f401280af2321045600080838226014a037c0bf00060094866403598fa000c88a400781f2000c0038edb1dba020c76b806f1bca02b401a8c7d017604b44c28115022605cc5608a0303e203bc2a887f30fea419c3908c1d19ca4ba43d081a481df14bc077412d81063b5c0038edb1dba))))) (q (q (q (ReplayFast.packedGroup 6 0xac31e80312416013c937915700d60d941a88d812536142c0c6806f237a159a035c02b0c7a00c4905803f009e49bc8ab86970d3e01ac037929b066a0af415f88eb205d01be0c68db525c901ae2899177066e159c0c6929a80d318f426680691b01013e304803f005618f402784cd25be01a60638f1e809f00fc287850b0c7a4bdc54d804d8a4202ba01fc0310c7a4bdc03284b1110215843778049007e0dfc56e89ad00d607b46d8869b0a1e381a024c88100ca18f4356840b03da36c4024806b009d00fe31e803125ee22042b086ef0962019401f804903da26b2024c6090c7a0f946d88660807f171431e92f7110215740328fe50d6900c60158031096a12c431e8049007e15748bc83f3009a182425884b50c7a4104027c4bb0d35013630686090496018c7c38db1056a4a1c0f5908c809318f401884b50962018c01f80490b0236c49304049805600c425a863d007e00d425880490d3e379c19d825304a200ac12582c70b1600ac69881ed03d6103c20693051ed600343628aa315e22b645f64049897600c201fd2f7110100d61708f87126100c631e86ef07f246da015c63d08221bbc1ac84110dee455c0158035006244b40c78d44806300ac37b9157006a063c0184035882215a4359885320f500ae208863d0dde0d6401580651a8a00ce99c803185a6008a015c02b09621044010835f22f21bdc8de402b9aea4ac413c40299e26445c046402781722aba012c13115d9005636686fd2331003e07381ad0231002635c83dd0bb5000e00f806300ca09cc31d86328003000463e80151f86123476d84cf09e63b7c76e849b0b260092000cee11dba00540078e5f0002014c0af8de501de00246c480db01063b640138edb09a20174001860305620adc7718e971d9e0c5c060867520e249740eb81d51d9a3b7c76a84f3238d009e7e18015801e397c00a802b004e057c7e240279dae31f401980091b12009c01480831db23b5c001804c805700ac0078e5f002a021c325402b9db600ac05d80c1024e31f2015c00f1cbe005400180091b12020c76c80291dae45543e6872516ee021c63e4029801e397c76b80091dba14b476f80291db640bc7e34029802a003c72f800903ba41f476b8edd002a003c72f8029005608dc63e849901063b6400180091b12009c05d80490e361f0c95685d10e3a1ca43df84d9004a14fc00081dd045e08cc237812f205600c469284cb1cc233bc255844906ba154c30888168063003c72f801503ba3b5c0418ed9001236243d88e311b9233ba015ced71dba14b476f800f1cbe00540ee80831db213642c785a31db61254012802b18f900960048d890006009c05d802480533b5c76e852d1dbe00c463e800f1cbe00540ee8009006a087401440359dae3b7424c803f002a03c40048d89004e064c0078e5f03ba020c76c8ed708de00e402e8003006a349402f81a91c0e38c476d80dd0176012438d86ff0472008a01fc0090a5100d60078e5f002a0774703803e8063003c72f8087002900ae004815f005322a409c40159dae379485d80151bca020c76c8ed7006a455401487470fb233bc0158edf0ab638c40078e5f03b6075c0048d8901b6020c76c84d900ba000c76e84951db63b8415b84c700623b3c6af8d2480573b5c0418ed908de13646f28035091600a43a387d90956184439485d122aa003c72f800103c2013c449802b00d201ac206810280d713dc338402b832600ac0358e308057064c0078e5f0012362403081a923123494767802b1c8d01ae00188c4809f3b5c0418ed908de13646f28035091600a43a387d9095633bc3a6846b22aa005477192b70ca23b841588e97009e15647184069801e01a472f404f8072020c76c805d0012362406d846f005e1c0c0078e5f07fe3b540ea804f00d601a643780691db501ae0048d89005e4144394800f1cbe000c0c981a9020a349412c8070809f10e4214402981063b6476b8de508de136400a80091b12036c01c805d00060e9c60e93131dbe38c476a8ee105623a5c017802909561f6c383823d074500a6000806122ee020c01440358012362406d80831db211bc26c800300021f143e487d91fe212ac1d38c1d26263b7c7188ed500c245dc014c3ff256d00566f28ed701063b640048d89000631f40138029006a00548aa403598fa3b5c019c4991db900a66f290bb1dad00563e487cd1fe21c9403e8d2e801f00540078edb0b2e15d40f88029006600e463e8ed70b563b8415b86031d9e3b8c33a890d0c121242014c00f002a3b6c2cb80bf01063b6426d81cd00ba00246c480030052067c82c4029802a02d4692800f1db6165c05f80831db2136c0e68003006a379402780291ed23b8c18b831d1d9e3b3403581070ce6064c2829181040d00a600a8edb1dae00a4034c4951db900a60418ed908de421c00a8edb005243b2027c015016a349402f800f1db6165c05f81cd0aea020c76c80091b12000c00087690fce081c1058fdd0326065419e87771c623b3c17b82ff01da321c3d592ef0ac500d600a800f1db6165c05f81cd0012362400180351d9e01a4339806b1dc6013c3a487690b3d013e0048d8901b6003c001804e80d70c3c00a80b51a4a0004191831d1daa3b3417b84cb088e0da2034c0091b1200540078edb0b2e02fc0418ed909b614143f3874919c23b7201ac0091b12) (ReplayFast.packedGroup 6 0x383a0dcc06300ca026c04e91108367431418641b1a01e193a0aac617131e05520d7cf171e6e10ec73a41ad8cca0e2a0d1c8a70cd106762208404833747cc94785ac82ab31240a88dd881fb20646cd400787d6001a009c49108e5001e37a86e70c1a02e4003902b1562001c07e89670346001c37a8ad11592120400986e30d521aac37081b315be13fc29e815515da20c4848858302e73e247e48f9a81fb001c0d1819b0dc240ac5688ac9027a04840b94013817203f400980070346066c370902b155e259c0908b9502e712042a284911c1e3c4c6d740fd800e0f7c62c81b303e903ae2b88ade8027001c05c8ace800f1bd4373860d0026001c5f54013800e066c81580131fc2462c43b8a5480270db40d185b503364c441c4400781fa068c0cd86e1205612440758007002605cc5d18965135105ce81586e1033619cc07e849101d6001c00981a309fe05cc4cc854b1ea6368c7e28ea9098a3c4c1da8889244505ce240853d1e89004e5bd898d171204842a08dff1e26368a003c0eb000e316492140078dea1b9c00982b701d603f41b681a303361b8c35580070a523fd44b48cbb033a2a32003c0070dea1b8c355853d2042496a009c0eb0ce6004c10d924301d61bd437084910ce61b8c35586551fb612ec2b1847080271bd437084910dc61aac373902b12c64c7c617817308ca029c75492371f9e159414f86550481001e07586f50dc2124433986e30d5640ac0d6800712c630bc0b98ea9246e159432f4007835a03ac07e8213027a1b8481581590bf604ec0038d970dea1b9c14f829920561b8459e867303461b8c3548487066620a48c584cb1a4229b45468a7902aa2a72003c4910ce642f42248451099613140038f45195237fc83c8d410f82004a0d6c19b035a3fd46d141ad8dea1b9c15b89691b2d06765e9825f12f903ae22683830dea1b8c35586e701d60ac40ce85290232449c411419da0560674114896281d706cc37a86e30d560e0c22686e1092203f481581ad0a520464893801d035e103407541af889a0e0c08c80e7003a00847fa81af0fe231b20d7c2170ce60e0c15d834f0c9214243bf8655104a2e3207ed02b1626068c59685b50b8e20443ea8b0701fa2c9429e827a81fb068c8158b2d0b6a1bd42e388090ffa1b8c35b8b13160e12042ee82750df2190c07e8b350ce620443ea88c1035e06c427d8fa9081a15148418972835f068c8158b130902010c0d784a10a8a25ca0d8d02b165a06e420681b08373095c12f82bb06aa29620d8c22b089a40ac58386f50dc2124437386e30d521ab430982ab23b611b4233895903be10bc8d641a38dea1b9c306918b0362068c0cd86f50dc61aa435586e1205606e45f281c521ce48cc54a856d106229f20e2c8130f4e37a412f901f14a106e658f8bcb150e0db412f928483631bd40d99125036106ce94190b4836311340d1819b0dc240ac24881b103e24cb494181b9174a2c9c51589ab03662e320dcc87714e629444e6895b14ce06ce090849d0be906c637a81ad0dc216c47e283b5136d06be0ce86f5205608a44b1844d0dc61aa437086e7224e18944ac82b70cb106b637a86e30d5614a4815933322da07ac0ce41a381721b84574419d84521bd42d6419b81f21bd443a41978d920f2a0bec0b915dd05ee2a4817d02f6063c3af4195931a151c5bd418f858a02820bec18f02fa065435d8543032e3b1c50441978a8615bc19f8b7e832b05f450b856f1739063e998817d91e205ec3af902f247e03e43518c211d8d05ee5c681778a862eaa0bac0b915bd045e08b893b12a207f44aa4117822e09844e1416f8092373c1738e671cd614cc6e6416ba4d62bb20acc021003a49b20abc1850be618e408193150c5d043e36683d9021d052e05c83f082733dec2998e16825f1bcc8ba412d84ae021a093c8b7083100b60e5802c824b04c413841098826042208ac5c30e15041e9ac826c816f18f405b41058b820a42078c26b11690046331801081df018c32e40ed98161d42075d17b08d9037604d8538818b18dc49640b78dee055a05ac5bf0c3d02c627592b2815746645c640a388263a949838a30811b023412f834105e6028c0d1838c81471e7c3db81a108e9023612f878d0f1e0d9c3dd80a30719021e1aa8265082e3644916842d07a20b4c243846708ca2ee437d80c50352076c936822e80df36fc7988cd31aae3ddc0378e9081071aec3678843101e1f4c41e880b0b6a120466d8fa90b9633d457584a080fb0dec9364071919e05f40d2406f833a2172035c02b036101a63628860809f04c400c404d809a136c2718f80809b3df426e8f908093346c68a853319f500fe2dd86190bb100c616c8f0c805700ac01886eb0dee455c29091311fca106431e80b9153600fc698895e807f00c437b86eb1102455c25a84b1175e46f47f28404806318f48f18030806b3ca47788e131d0e3dbc42d8cc4806300c40158035131601aa01ac0310c7a4bdc015803f009a12c45d7855d006a1824377804f073e262c024404f8d5a496201ac03f009a00c4015863d25ee2ebc25880350dde012492c4035848a00d2026c03f005601a4937804f0a160132034c02b253200c431e860905560a64377852125ca15a44c583f500d21a0419c929a807f18f497b8a9a806300c401f806b82ee1ecc2cd8468809f18f46cf403f807e)) (q (ReplayFast.packedGroup 6 0x42e4039406f971a2e5c0db8b970412082c5cb80b9171a01bc1d486a104ae4a2c3e8406f972e2e34037898d0426225c4e2856f07ee298a109c6f70c6e4a7428785b10bfe311a105cb97041203bc74e8a6c841301f441e80b9171a05d43e5806f12ce217c4ed856f00562afa103c1f101f2019c0e141ff855616f20f9c06300ca465a0f3c37f1ba5078e7cc8fa30ab639420eec50b09f1074e2088fd72526300411985d3086a10120e2d13102f506963208c9881c30f6c819402d83960c54016876b01c1065e36481311b2210b4916824b03c501f605c86d10d762b440cb8a7911f21b540bd807d0ebd065e36886bb14a62eaa03fc1cb09ae02fc215846b00fd03a644d81751211001600280e8832b00149a8414b800a266a0a2c0051df504fe00285e2826f001421840f5800a03d2097c0050f3904b600292d6823b001483640e3800a1c0a070c0050e71020e002908a80ff001439d4071971a02e45648a5314d901be0378637240601fc038826304be13c44d788470f7a211438b81310ce604f420981950822296c4e2810103f212b47cf844280e301bc27880b901c22b12037c071010601fc037813d04be29b420882e4810726bc040c83d1dfe2e4a03fc6a100e302e4564406f8172095c038807f00de20f44d7407f80e2095c37b80b90c6e01fc35080b923c2290a03fca53214d01c612b84f1017201bc41e81a480df202c0b5926b0f961054534405d80be01ba02dc41124da3edc169826b2671016644691bc80af0ebc7d540299702015c5e4802919d22f0c014805717920fbc02d8b9d0902107202bc02900b20e8405c8ad500ba2d4c02b8bc080b31b3402c8bc080bb00a402d805d17b62f1c0388019178101c69168d8f026201c202ec6d5107a1e7c05c8ad500ba366458d914b245a363c098811c80e30b1c5e1883f1789017605c8ad51782097c5418ceb08e100a605c8ad500b626740148bc900ba2d4c0388a1d02021b5441e879f25420e3458d825707a2021c092407180ba2d4c0148bc901722b5403882571782294c8b88a8280e300a45e480b915aa016c03f405d80522f2405c899d15aa016c02e8bbd08e201c412b807f8daa317441e86a51016172c5e0407180b62f0452986d51506211c3de813680bb02e456a80291792267402d8f0f0da620f442288470ec21e7c38b87bd00ba287495081f902020dbc6478153087e30dc0ea831508561eb43ab872900e101765e080291792016c78786d3107a02e456a87cb1506107c48281b71d8e19045e2920300e500a605c8ad5173a267402d890500ba2ef40878b1b0242203450e8bc1082646640148dff0dba387a02ec06911422e745e18481133a016c58d81210389016e5e0805b133a15145ce405b80ba016c58d405d80ba2f247d98bbd0a7a2e7202ec5431739016e1d0805901722b541f78f23178616d460c8bc31012204c3d381fe80b306dc5e44057800a04f44808b1b00ae2f245298a83173a3c3c2a1808301c60d145e1883d10862f1440587150c7616642e385b904ba098c27883d7051e1a945e38197000240dc32182810cee1de43be84ff0e0603fc2b94057920a3ec47d983db0dd21bac3788bbd178e2e7427f853d1e423d4c541847124da131c810826b10ca0c2a02ac0d121f901063c285210fda169a012c53b2345002623f848316f500160978005107a0022002c005025e002636886bb11ed0016105807f0706081c02b805b0c72001438c898b098234cc1578d2c800b1e7c03f812d00120154103800500170b7c90a400980aa081c00282df00460db4005808100b2017407c810d01ce03941c6800920d242ac5dd84c11c52371c62b8e3b028a0102004c055040e0b7c01180e719fa009421c812f0d9a016402b857b1a1618a4315814b1a260f1c47e892b076e48d41048d06800b0db43528055000a074c2608cdd01ce008c004813e83a7081c02a805900ba016c71b919701ce17ca09fc1d3025d001600284c1027d074e0db88b8827f017402d8e9f070a3652002c05700b6347c1c28004801304bc10380550042201c2e186cb116209d44958643001104b610380550e222d0c08a812f036e249203fc025108e1ef43cf820700aa251c10380551096009416b843900ba016c12b838d070e03e41b591f923b2108421f843d03e20cec9158fff190e13047838ded03a60f5c09f8878804b04bc01286d1025e1af445f812f0d7224ac6c788da804b236c012812f00322492012c12f107a206c46d892523aa01fc52980b9004901fe46d883d1016249440d91d503ba01fc097813115da04b4350407f80aa469c03f826f04ae463c2e4892b0b661b2447e802283bb04bc027889e834b05ec36a412f825e077446d412f834a04bc45141a583e606942b88912834b24dc10581a510f23ecc45f892500ae016c8c141a5841607cc49b805900ae016c0fc810103ce0bc40d2876306ce4a8448e8dab1171082e05c88ae825f07cc49b8571025e244a0f9c891126e07cc10589030ada244a105c055039d08262ea8d0c83cf015c02d81e6840f24bc492881d23a9081620f81f5837e1c140f0885683e71bcc8cc892483cf479c545847483bb001c49b41d79d36074e16b863b0cae0b2498a863082eb294c0ba82e301722b7c2b6841915a905d60ba8a530172278a0e7c5211fca0b320baca530ae205d20e2d3330922) (q (ReplayFast.packedGroup 6 0x110c5b340fb86f21044605922d1ff6422413f8421110610f45c88b6681d31a24307404f803203ec0db807d107a202c00a804f1816047c143904c81bb12cc32d81dc810319042608d7d0b9500660db807d107a202c05c801924662bb200cc1b7002a03a442581b701ba00541ac8019010203a432082d708223c346b48fff1ade01dc42784af024503a6605801481bb020405c80dd00c2018c43f87b30401037604081b700fa20f4405801505ae10441bc8f0d1ad210244258faf12660a1c4144081836e0054038cc0b042500660db801500e202e400c86fb0c0d00668928015802a00648a580dd01022a8206ec0150102006407480dd1b1e2a6206ec0150102006403e883d101610e48c780dd153903de2b1802881df10b42069113024903a60278014818b40bc0144081802a006403e883d0f96020406280b902622bb43228d8f15d1031600a801900fa20f43e5817c8103005400c807d107a1f2c0be80150172006403e88430e2a19e433b80c1107a1f2c40d880b087204c457692f502d5005600a81750102031407480ef07ee253a077c015036e020406280e901722b7c3508257022a349a062c56d0a0600a2040c015071605d45448031836e24d403e4015836e031404090b90826179c00a84131a4e11e408a8289006209248038635105235b408282af1bc5031606280ef01ee01f441e880b25320fdc9198a9c81df0314014856f13a9031600a80f700fa20f43e580b912ce211c3de896b00562bbc4f192051575005600a80f7018a049c0c780ef199e0a0a0c7c639031e4a740dc418f822a49b2093c01501ee095c03e883d1016173a062c01501ee0de436680c5005203bc17683d702f639c41478de1190e390c2ac85571e9e3f9c7ad40ef82ea253a062c01501ee1b3494c802b0bfa0f5c0bd8e70802b104c089929f031e06dc1c581270b0607bc00a835b0866349c07780210b861e1c06284b300ea23420c7c1130016063a115cd2705a609ac8b3422997d608a420886410dde1bf4216894d022200a2114c229046608aa11ac56d173d08ae81580b904560e52119c521064e34a2114c6c718160de44458bd10a4249d41be82290c3617142588249022214741d842298d8e14841bc9275082206ac24880b90082302c6988e070b8a09341ec834d07860ef40ad85288447143402041c7838e05120f5c1c9038e30ca0ebc56f038b250428d893d1282250c4a2836d0d8645920cbd0b91a4d058616f81608307097c3fc41779cb638942ad8e5682370de40cb40dd80fa210c38a9055065a433c11e87ee80cf31bc2738fd4801740844c184132522175c35784c1001618ca006c1b701ba2d9406e800d0082046c5968067152607140bb89271f5a211c3de84130bce2fac0c18f9c838b249c03381c517a5073e31b8f00838b073c117411b965a33fc06e80b9001a046c5729099208e1c4a08dc0dd001a10848ec837f0702075a06ec0dd003201041d5811b0032037411981c5046e4b4407c84cb2079071696a811b80322f4400c80dd046a08cc08d8b831dce303458e84192641046e00c804101ba0eac11992d50a42046c29a82230312130c97c411b803208da06ec1eb2532046c37d82290b6233b42bf858106ea49b406e85cc823707140f58521048208cc08d8019179907160f58521253207120f5c24104660064020824b0df608a42d88ced21e207ac07c82511926150c58641eb99da07ac1f492aa84a300646068b16849700641ca8241846a00648f58bd123d6106211bcb2d14660ecc4d842358032449c5e982350032164211ac233224e00641aa933d21922e0c12b80191ac62cb2119c019127e2b92117c56d005108ae674867d07b240d41a642178a960102109c37b1a4d047e08f841105ae12946b491f68163182428786f71b6649bc34a80b10971019e05c806684131bac2e1802105be0dfc0f382771acd019e03383a101ee003446689f7168a2ad448b897724da170c16f8277169d08162e180211161019e35e80b905ea0e8407b8ae500ce00343cf8d9904ae1292033c3a101ee28cc03382018ade00a2033c6bd074203dc0068a33152600ac31c8beb06821b4433d921f107a13ec321878b0ade00a425a8631099a0b1c03391e6830710841ad417f83da10da039cbe90c8a2faa037cbe111162f8a020c06f008201a403940ab87de21f2020c0ab008205fc1bc81830ae22df450385210599060e0208b8502ff02ac4fa806e815701bc0398d6b168202e45648b07171215c450580ab1b321e7c2b687b700521484810898d204e10840bf40ab80e62e242b88a0b171a239c41280f11a4d01ce5c7804180e602ac0378209008200a42b7856d141648845c44041815601bc90988e716821744055806f171214842b88a0b00f23efc20f88d9204208145bd898d0082060c0c38541040206ac28f802311f606cc11a8e7e8413082405c80ab00de2b245a08a6d1b562e345ca808d141648841094209960e08245364213971215b4105c4190051082605c8ac922422e32055c0b915922e343208a6d00e62d043748209172a02340558a0a84131bb490e806e80e7001c037cb9700de01ca040c17b078901ce5c68997010201f2038d33d063101be5cb806f0bde04c403780730c7206e45cb85ef06f201c416b91f91a02112c441913080e701bc039807180e22e5a039cb970bde) (ReplayFast.packedGroup 6 0x3eac02b88050f19013e2df863922e6008407888b1016e190c4d94033824600ac06b86f70a1e0f3a015c0d7024600cc0158415016100ce05c800b006615bc0148521002e0174577807310261e9c8168d93203e028c077804e80e748cc00b405d80be005c2db8123006615bc01480ed00ba449c2e38111102610843de87a7010e01cc133843e80bb00cc2b7802901da005c2db902f01f2171c40987a7120e407c02e40ed806615bc01485212532005c06b8cb124c6041408080ef023603b2077c1230a42035c6589299266a10446b0802304ae0e6442740ed80660224046808681af035c093802b083603b40d580ef023d049e014856f0065035e06b80330ade0fdc014411f8c1e3e4a009c013008103a607484150172047a074c415005649ec07441258702117a091c07b0ae200ca08fc11f005603a208fc63f083e0bbc03c802b0b06220434681b31a4d045644280288017002c5f64105801626fa07dc00b17e903be005837281db002c09540e98016286a06bc00b127102ee0058a3c816f002c4e940a380162a7a044c00b1545021e0058b7080ff002c5fe407d80162ed203dc00b17bd01ce0058b3a80bf002c578405d8016295a027c00b166d011600589fe8067002c520401780162fea00ac00b13c1003600580a117d9002e005800d002a00ac998400d8066005400b8b65002a00345f54017802e0054549400d801a0054491804e803b159401440178016003400b801d008a010400a83ab0d9a01747ae82b1053220dc294839106ae1244738850f0ca9017600b80410016003400a801d075609ac1d080b9052e0a9c15782ad00be2fc48cd888f00ba485202fc0170082002c00a801d07560ab41578cd30c8200cc5c5848d08ae104422d4045808200541d5800b0066124c1188e79055e3a4200ec00d002e09ac605926c802f45d4006801d051e4d3c584800b0dd60e640208641006602e400a804500be0eac03980170a4e04648cd80e7260a10848d8807d061a131c03d407d8066005419d82b50b0a05544bb407b851e4c142e882bf0bc20ec430983bf0f320f0426781eb0289005e006934f003a0a3c00b852880e720dc1ab852880bf0114006801d051e4d3c584800b05c604f41eb926d24ce378415d837b196217f4643807b02f6149c54b4045801a007414786c90ba24d3c584800b0dd60e64029816307ae49b493383e71bc200041bd85fd2162321c8d0815f02f60adc72184cf1cf23ac40e38f1a803b1bac1cc934f001a1b34248801d00a60f5c936837b051205ec3aa8e710d1219fc0fb401d801a124402082e30d9a01141eb801d01d21952022c6410016124402082e30066005436683ab008a183c34483ed092608c41e040458082002c01980b900263d7466984c708b6355c30280452336055200ec00d008204f41eb8423098e0b52005c00b083e190403c8c6f003a4ae418582a9054e0aac111401d8016006616980631a4d002e0068033001601840318099013645fc768400b801a2c24006800b01460a24209801d109a006420984f5002a1084549800d00fa211c3de8033002a2d947ce8bea8033002c039807f002a002c006801912122a1402f82288033002c1c5807f0016006202fc0790c82107c02f83590b0606cc0fa8187004500660068015003208a203fc0150016246403f822b152101fe005807385c60e2a02fc8850052017c00a823480df16bc014405f801a017c01986cd00de42c430486fd11d101be02f85c10066065a02fc01517ca1244020848100be01042a18f8880bf003403e88430fa601042a18fa909f61b3424884811f16183c31e91011612128405d80430d76005400e800b101e0e845e884d50a4216bc93a856317360e7c01185b3049e12c411c8cdb0bba36c419082bb04fa0f5c825897b025a129a00ec05f003a00540158bd080bf007431e800b001a200436486ab00824084287832500a6017c05b865480bf005400686c900160104321834a803b002c006817b0d920054366860f03563e9c039806e8017002c35586a9003a169c03f401d80161aac020801520420eac20985e70d52003436486ab0d9a07cc7388e4906b5002e31c800d003a1abc35985230a4e07cc4a9828900be002c0e780890976131c0c885090a2218b431986eb1056021c231930f03750226293800b001a0a2435781f30a4618e420980870b56070c16d81bc810f1abc1088221026a05842d2405f810e007600680331296007420f805f201e349a02fc41f0c72179c0dc8d26803b00344a580b904e6349c31c800d00fa210c38a8033002a018c00e805f119a2274880861d09f6022459f80d70d02247a043c52100ff00a400a894c80ef14840144033910e00cc1aa8077001a10b41e940778066449c0068033002a04c41148b488067005403b800d026200cc9168d8f058e2d245f290550c0101de006914f0449013e1d0807d1086211c38a87bd21d62cfc23a8f9d064601fa019c3d101dd00b605e802c806316fc0f98095014a0b7412a4019805608ba00ac1b7002a013c00c807d107a202c35082570062021c60584110c820c3489682d316860b3c03b90c923c2171c60c80330b66213c07680a7146a15bc2b88029079a2f52043c031003206dc3508257002a302c027807d108e1ef441e879f10160cec4da85c7183216cc352838901f603b451a8087033e)))) (q (q (ReplayFast.packedGroup 6 0x1b67a28fe9234a01b2080c7ff001633a45eb8c1917a503ce003800b00d228040759309020215c45d1891502161e9438b8153024203ca085c00b122a4a84079c10f164903ae0758999022226a2075c11f042e2e8a036c56f02c101a6079806d12ce02ac0fc8ad100d22ba408f811b10d2002c0038ad115d2046c5778967023e08c45c586870de6161c3378f8b1e8a3e3415a8f250c8a0d045768a49082241ba034c0eb00d2002a055c007157501b60058ce915ca002c0038ae901e62bbc55d818503e207f456f927709f602ac00385b515761aac35485290216171c222880b0c8619144138aed167e01b20c2c5b50ae2061456f406d9492406431d806c830b001c00586f301e62bbc55d85c710261ef423a9175149103ce075800b0de21834146408f8016001c379850f1b4e386c965901b0c7a25b4047870101e506060038b8b03c246e20bec87d0015023e0f0800b000e2e2c34386f3045a46e404780ed07c5055e1ec800a826b1b0432285bb023620ca099ccc3197a156c62a4007800e002a07ec0fd10ee04044f8410d95be2c8c07e8bce821341dc0b041079b92264a082c4110826045a07dc1df086d03be000910d25f614bc84040e992c226a2072cca11e76049c2488f3681c3002c0038a0081bb182c00540bb8c1a002a05ac1111e8902be7c28f9b024e3332044c4110111028e0eb8966814301dc25d80f08113069400540879fd20582040c1ed237101fe03b80ed015e03b40b04029805201dc7f5407b814a409203ad30d00e101be0768639026a03c4357818a80cb03b4416405f825645846d7404f824e3a0a00acc6718ca04b463040039c4e00543058002802b1ba47d840039c4e0a6402786c700061abc35880b5073d000e1ed8e270532013c00a800301721b1c4c588cb0e32187485f8a768007005405c80031c4e0a640278d44802b3ecc00a90c1161100567138299009e0f6c7d986c70d6a440c1e18fb11ae207a43758d4511d9002e005801480af076c6e440319bfa3d4c0a48147194e3fd473b402980420dfc803824504fe372200ecf43002f048c65140118022303c0918d48802304b40938c12801b0d043de87910101002e005800d11d2074437e801d002e0e2c14a80110922037400681d1003a01ec14a800b11d21bf400b80290716104c01880210b86079c16f802b0302055c786810712ae01d410689788063005c00681d10052349a008c00b001a23a40e886fd002e00a41c5865d1d4d002e00681d1003a015c03d8295002e00a41c1838b001600444bc8eb70e320d6c03a883a8023005c006838b044a243c0e8801d052a01ec0329237030200a420982af0562183c12380110062087c03a820d24620412005c00d03a20074037805700f6002c487806503020a5400b802904be0e2c2098ec90c1e091c008803100ea08342548ec480af24fc02f400d801a015a038c0710b59015e037800b002e104c7808fbd010e01fc1a080a10172017c12f80570f9603ec3db85b502fa11d4103856a81030f547d54073817616a2038c911237101be00b8088801b005c31c800c803b02c400e4065802e0e2c20981e700ca01bc0de801700520434011406f802e104c3778071014e364421c838b00de079c00e819308aa086c2298461080a04cc358862d0cc613dc149807b1c023c7479e8e450a9a037c18a875c80e3005c2274065802e0e2c0378413005202040df8075002e00a47f28072805342e47de8ce703720e2a00ec01d00ca023c04c809b013a42e40148fbd23850076209801d03ce00f601e80a3004500f607680f0803b00f40388413002e038400e8bd901ca3f9420440e5882640448d7905c81c3005c20986b3081228c423c800a80e302ec077403d88261bbc00b838b00de00f4070802901e213dc1ce406f8826461420484070d624cba01ec0170716104c0f38071037e06f401e8fe50046102403780a301ca04244dc81ed01e20414061862b11fa0a141da4071802e0e2c0388081841e26ea038c413201e02c40f38d2680330bf497c401781d2449c0c68181030a0064040801700e242e486c919c81030634074912700320ffc0c0808124aa4ae2040c0e9224e021c0c680190866002c2db80e9224e0ffc21081812172104c320807925720e4c19d87890101006607491272172006400d8d26831b03a489390b90826190403c91bb136a3f340e09007021a0662074c0e9031903be0778028831f104c204840703da48ba014c0b1005103a67e086f101d1063632090c10455062620f82d30366383400d4187987637fc0938dfa82fb060c044417b99ae1ee462d41759d1a3a1c0958c6a82d716c42d68fc521aa21520b1cd3f1e320bac757407da402223428b407b80f615dc03e416180ee03da0a2c0ed110104d607680288083127c020413188fa0102096c495008104ae24b8040824f1264020412589fe0102091c49b0081047e2a280408237120402041118a7a0102014c567005103c62b4802881df12c401440ed896a00a2070c4b70051035e0c68028817715fc01440b78b0200a2058c1890051028e292802880e710340ce40258b46009202ec45124ad013e36380e0808b104c09240338822174a015c1f31161005605c8123005618e496a80d70b7e45cc019800b07ee00a42b780bb002a01140278057016e0f1c276405784be26cc3219303058e) (ReplayFast.packedGroup 6 0xa40678003037a0634015c14d0109008604b8029019e030c26680ad00420ab415088068043025c01480cf0186133405680030042012c29486ab0f2a08240844021803e00842f98097012a0644337802a8097149c00f8021012e00a406780c3099a02b42f980951fca0b7c06485df009500d602892dc805300a431c803500520b7c00f80210be6040c04a804a818f01c40584029818e040c05c80030126008401481250276051408c80c510aa028a0a2c14f0359031e0db8029818e007c7f28003012600840a6815703320a2461186eb057605b40898028806b02ec01a40c98042007c2f982df0c5d031e04b80d5018e00d405c80030126025400f81bd01921a2c341858b103e081405681448193035404b81030b0e00d4049801f056a47dc00281fd03fe048c0968ca2806b040c00180970126004c0a780d5019212ec262858b02c200d437581b303a2021600f8fe501260254010819f03ea372416f838a806b040c00984bb0126025c001814f0b16058404a801f253619bc06a8fe50b0e00840cc88e9036e04ec1028dc9010a05ec0f181270069053e28881bc824b02946174015802a048c0958e848207025c2468216815f02bc0818cc3025a3342081c12302563e22068c5770019000e06980cb012e123410b80130176034409286eb0312053c08182890432000c15d4103819603440db8103167a0b42092c0d3012e123410b80b90126087c09281dd044e46e496e80c4824b032c0698013017604a40528005001a04942b88a3e843f08844744217829603748714105820a085c08889a1088a267a10bcbad088a2642082c217023e2e7c2228bac809f31940278e88800f001c082417f800e41d2005c00702fd000e001800a80fb001c03e41d3800e074a0fdc00703f5086e00391b080b3001c02c4213800e30b20d8c0070361043e087800a822f001c08b420f800e0e3a019c007006508360038988840f001c3e3420192fe002a0fec007112907e6003888c83eb001c14d41f3800e25b20f8c8d3001507be00389a283db001c24941eb800e4a4a0f4c0071715079e0038fd283cb001c88e41e1a1ea002a0efc00704b507765b9800a83b3216400541d7800e1a1a0e8ce270015073e804800a838f001c32341c3800e338a0e0c00724e506fe0038974837b49dc00541bb800e42e20dbc0072401069600388f4834321c4005419f800e442a0cecc9900150666960800a832f406c0054193a002002a0c8cfdf0015063e373800a831b1b7c00541898dba002a0c2c6f30015058e36d800a82a71b64005414f8dae002a0a6c6c70015052e362800a828f1bc4005413f800e2d3209bc007086d04a600382308243001c4c0410b8dca002a084c6e3001504060038afc81ff001c5b740fb800e2d9207ac00716d903ce0038b6881c7002c0028dbb1b72182c15c8c290922049c6d640bd800e237a052c3ef001502461ad81ac811b3dcc7968ef51b72332c8528e18810f001c8df4065829e310a018c007111a104c2c6402f8c720192016c111001900160058f2309223d4c0438f43024e329c7ab82b71e32023415282b1098200047578f4d000a00b445280f51e720cdc1978f591e12128c2ea8814805b3d0c7a98127194e021c7ab82a505623abc2608f4d000a029423780010476056415b8f19074200b473b813b017a00046fe87df03920cdc0a58f58805b000411d803902be05946fe87df1b42036c19b802f01c63d643bc8090800b001c7a98127194e021c08083a1000a057c07d87de800b001c08083a109b23d4c7ab8127194e0adc78c80010626021c0188e77017a00146fe87df0a62484421b81e51c81001600380bd09b208ec18980390062056c1808da11e7200bc09b80f30396001401684fd0ede4c64048844501fe09a2080c00b1ea63d5c0938ca7056e3c640008313010e22943be877b1fe2040473b9277017a33dc45e8dfd039a056c7aa829501890406018815f02ca37f46d08531025103d6237831301e602f473b815f02ca37f407a8da081e7412c3bd84d9117a04fc0e58dfd02be39da046c00b1ea63d5c0938ca70c1a3d5c15b8d351a7e3c6401c808705623abc0b182a500020c4c11d847b25e60d0c04880091eb206ac308808d06620cdc7848f39047e10943c1408d800e0e8400083130cde48644468f551e721f7c0ec815f20ca10ec73b408780163d4c03b80791e86049c6538f5725ce014c15b8d3f11a60a9415886271e32000475785ed1eb101e624880779e46002a018c07900ee00c423b407780ee39dc03c8ca7115636840a78f5280ef01e403b8ca680f3002c05c80791cee04f47a98147029a37f46d091191e2649dc04c810e80f3032c09e805280ef05447a9406d80d2278a02dc0a7012e02a42748108803b45840434019800e01dc058811501e201ec0c784ef10060062006c00b001a15f40058007001a2e8c05c8adf16be26a40758dab164a048487b921d082628a2006c0b915be00745e98915001a095c12f89b5151900360038b5f17ba24542e78c4d10261edc2098fe51a4e07440068a8d00f2062200eca2901e60404005800716be2f745d187bb19d20fbc00e8bd7092207c47eb929312ba046c221866f1e8619d47a5401d800e002c5ee8bd314522b7c5d18b5f122a33a41f78bd7023601b42488f491cea023454681a11a7a131c02d82b70039)) (q (ReplayFast.packedGroup 6 0x13ac27480ee805f0614038802e805b06ac07a8645026a3e342958e14804f00040058c2f076a0482000c1f10002005c002807d030a0424355800b00ea12ec26291dd01e1000600b80050066033c03b8fc90016009c0d78a75004207c40008fd909d205f435586a90a5200ec6e8853100de2eaa000c017000a00cc03b8fc90016009c0d78a75004200dc0168001054a238a000cbad000217542228baa8067005c002800b03e200cc4b181251d5206149b04033804e4ccc0194037830a16b2019c00b002e001403b8fc9035e0ed429b4027802e001406a8027056e0a740c9804703e2064c00b800502161aac02e80771f920242013c017000a035400581f1004e042c0c986ab1d520f2402e8c2f10a20ed40748f60804f0cec00b800503e20a7c0138ddf099e002c00b800503e23aa46178851076a01dc7e48c3f004203940c3800113520754410831f0106080c4174027802e001403b8fc9001606142d6896303360ed4072818700020e944b94021804201dc24881f100ee2fcc0068bb30222046c7a2402180ee07c45f9818502121aac00b800500ee3f240c98021001607c429485ad122203e40198b2b004e2c4443b811b14aa3d1408f897112c6131c02882b1056e0c0c4dc81ae806707c4019811b176500ce00b800500ee3f240058e751e8a00cc09e81511f8a328a019c18502121aac0f880b90066259c810803580d2277a019c18502121aac29480f9001616b400b81f1203e1e8c3e989bd0082010c4b1402183e203fa00dc1f90101005e00b84fb001601dc0f880b9037a1244010801b025a048c2ce8f4919460adc1528f17000200dc01981af00b23d1c0e6803503f245147a540358cea04340974033805a04fa00dc00b00ee124401080bf002e13ec0f88f450072134c01a8f5d056e0ac41528f1b1d6207dc000823b0c4e014c09e8159003645144158f3b14ea3c2c0e590448037029c27b81f902763d6c79d8dff0a661d0200bc1d100ee005c1528001006e053400d903305620adc0f881990dd20e8427d800b0922008405f803309a604b478d8eb103ee0c4c45281ab0ef64bcc0dc85f3010635040e684c103163d6a019c0bf006e08041d08f171d5a0c4c452877b25e634f42608f4109a2020c0e681c91e8e37ec14a815b0189005e01a8491002e3d1200dc20100ee02e4087809d06c6006a005c07900160154019819904021ba40d281eb204201140028035054a070c43140458d5e027427584e50c5a2d0c144852310d60e2a01ac12d025632a2019c00b12de02140498033034a044c0f54033801625bc04981f9014e05f4356809f02b2044c01980351b92016a019c00b03f2029c054807703e2102c0cf8033167a01140f382ba813f025c0f481e52449024e29481710d5605f40d24085801607e404e8ff5242a14a4355817d003e07aa03cc09300aa01e4042812300ee124400584cf012e328c0298ff5056e0a9409e815f1b3a14a478b800110c637ec06d80c1062607e408e81d51e6d024e02a8079010a048c03b849100160e840fc896f1bf6328c152927e810b01dc248800b03e200147ed84e500b63d1c2aa8f4080f301dc20e407382e6156c726406f975a13ec26284bb088a20b43228bb0808b0be44c5400b801601dc0f8804518e23f6c10e82150b0e01bc039812700f2056425d810702c101e6049817c80e7085410e81f11fb63d1c0ac84bb1e8205842ad8dc91c7d01be10a821d03e23f6c7ad815909763d3c0b0855b1b92390a022c00b027a015403b80050036057c0b282b705620a940228f1b1b4603042c38dff000a01dc0f881f71e8a451441584d31e7642f482f8f0a808b01dc002801b00160594022886d02f9011603b801b0016059402286e910da0422022c055025a01dc00d82a50002002c0b2815f027a07c40229145105601e40398f051bf6235c6ce404580aa04b403b801b054a000415882b7001605940af80cb027a01142488073063e01cc6fd8f4b1b3a3c5c1d281d509ae0212022d1c702fe104c02283050c3a0e2a00dc01b195204ac2c38f448037048c09685871945002e05680b9001606ec037834d0036021e0db8086803706ec00d8d2680df104c0c281dd040205f46d391b90d5a02c40cf401b803e006c16c91a8801702b403b81f1017204a40eb818503ba08040be8da703e6068c00591b90d5a000c037809e815b01dc0f880b901a631c40c281090d561ab43548529098a12ec0f2819d105a06d40eb821b25ba027a049c6ab25b101767548e070a2e139407b4055832607440c786e90dd6042c356805500ba1aac03b92ed0806076c59e82c125b20702048c19300ee39b42b68bd680bb06dc0fc91c700ba00cc18481d280ab042c354818f0dd207440c9809100aa06dc0fc91c7215e05fa02ac10b0d5a063c37581d100ee07c42018405167a076c4c582bd017a0152048c09102161aa4355818f0dd2074403b81f103fa109c96c82c28123064c0d28077042607440f881e702161ab409482430196021c6009224810b03040ca40739e6e04b479d404b82723e5a01ac18500ae01ca015c095012e00a406780cd0006051c0cb80bb0f51008673c812d1ce9007e00f8090800700a405c8021018a00d40108029019e000c0de80970126162c08a40218042190437686e90052033c00181bd00960ae401581088097008432086ed0dd2) (q (ReplayFast.packedGroup 6 0x60078005037a009c7e280b90012078401b81a3039e0534000815501460282002c00d000a001c02c8528800f00147e28047000a00b497380110b0e007400480030026002c0fd86bf02363b046a78f2905d6045c003808b060639540f782c703be191401f4013800a00b497380110b0e003c00480031d0e39cc72e8d1d00a6017404a8e650f5217b43378e948023001404b802700a5001601380b9002200340018529052a00144748cb4800b12440088009002612ec00240118022058425d800900250046004801100b6004a008c00d002a005c078858b246a103c008800f001201fc0358ea9004e03840ba4015802a005e06b858a802b000c377800d01e201ec8de84070c4645d467c40118006478c00c820a801f007c00685290922006a006c00900060682004c0b9002e002404d809900c6018401381370376102c5ac9248801302e4013800f004232d40138011004204a406e849100aa002425d80e10029002601180270042004409480dd0922015414a8009002a01140054009809e037400880b9001e009c0108023000645d4964873720de0a54248800d10f600241f980172666010c01d804b09f6131c0758040801b013c05d80dd002202e400780270042008c00191750e6e18e483782950c2204a424880172666010c02580550c62190c006801502ee131c0948025075a00ac02488cf0e4e428c1658e691b9a14bc7354025802a13ec690869d02de04144ca400d8042004406e80bb004e07b400581df03f6001c35f800c804702e4007802700424b7406e804f0e6e32d401e40218022007600188e880230374248800f01f2005c05c8027009e000c293801b037a00dc2ba9175098a131c7f291e30d6a068c2d980a10146009c00b93330086012c06e805501720044034802f023e146c2f483e114b1004603689d5120e28ca007c0550a52003c0148b42801f000c00e88e9003a003c0138003233226c2007c01d0826000c8f185290d66031401380172666015406e8491187e010c01d804b02d608440cf81a9098a16a401891b909ee1a9c0088021001e01c40198039193e31a40968675198231ca007c1230256003a010c0e3011a050c032401d8a521abc06280dd0922009c00b9333008600ec02580bb0172000c010808903e61ddc27d84bb0046007410d802503d2075c4c380090082028c08f83ad175601bc07e8034803b02e401180c501ba124400b8055004e000c0b5801d12cd008e2948523018a009c00181a300ae16b2010c5290a46031406e8491004e005c99980bb00aa02e409488550042068c6e48ea901d202ba010c0b9004e005c9998055025221544b380c501ba124400191750eee00760e28c051812049c22e400f8282017a001c027001e3f14007802725ce0d8c00b814700a606dc0018b430dd61ba42668cbf20b9003e00b80272666008405c86eb030a1ba4011848d003a31bc0fc807310aa003c82e40238046051c0c286e9218201d4013802100a201340ba90e31a4e0382011c07500a2061402681470dd2019c8718147030a1ba48608ea91c0e019c02884bb004648540b080e7000901d600b8027266600840288185028e004c7548e07097605540b080738ada26a2010c051030a051c00f8027041e008400940719862312c0a18cd480030574000405d8542000202cc1690001015615c800080a30624000404f82c60002026c1530001012e15a8000808f0acc0004043855e0002016c2ad0001006e05c801b0002059c0d38cb48037000400f8ff5005a004c0c481630172149c0b3801b01e212fc07686ef036a1cda00dc001003e3fd40168013031206640b38043036a006c0ee88e88037006c82e404583ba03440574043825206040ee402d80023fd405c85271156059c00f84fb01a6131c25d84c5038e0794078800502c6062437781b5082211640eb821b03d2023c08c8737056a232c33780d90c220a8c004856f005900be5d683ad03062eaa004c04d026200245d6402d9b8601040178133008611bc25587dd0fc21d6c3988179189e00b47fe8c028087325c63a8cb3190230444d28c408083010402180450ab6385c7958ef31aa23dc402580b31071011671a8e531c7a38bc2f68d1080873b1470e8f2f1eea35544d28ef6808301cc7bd402f824e00bc0218ee91a8e382c7b380411d7100be093802d1a1a38b46e282eb005d010e2ad8e111d7e3bbc6a68f6d0083037c0a483a521a100160f1817b024e001201dc2a3000100e66228c9b19aa0754097401180220d4a019c033025a31cc1758c948067326c1758c78805f05242d0401f81ba007a016cc51024e38e2015c9a711e621cc6f9401f8002055c0a5818d004e061404381290dd606c400f8d26804f02940004021830a04a49738ff50419005600a804e802f055c000400d983216d4404880b0ffa209c2ec90eb023604fa005c13f040e06fc3b840059efe3e3c2ad8e4e8003000410081f10332005c00286e9218202e4087926d0056145c02d856d00190006000807701e6000409f811b0016005c0028001027e01dc7e480b50019002e000813f001602e40c281090d6e008401b80b70a36009c07d8101015616d41b6904e80430764000813f004e046c0104027800201dc07940218326009c1528017000a061408486a9000204fc03b8fc90042002c0f880b9020202ac1b6802d005e) (ReplayFast.packedGroup 1 0xc004800102960632000c00f0012000c00281cf037a00dc356800123c6104c2648d31018d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34158 : (runProg 6 (evenMask 217) (s34158,get4 s34158 0) p34158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h98 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,(R (R Z4990 u63 63) u127 127),Z777,Z777⟩,⟨(R u93 Z1490 93),Z6714,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2663,(R Z7254 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),(R Z4074 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z941 u20 20),Z5290,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z6812,Z1773,Z1773⟩,⟨Z2910,Z7454,Z2910,Z2910⟩⟩,⟨⟨Z452,(R (R Z4645 u63 63) u127 127),Z452,Z452⟩,⟨Z1119,(R Z5447 u100 100),Z1119,Z1119⟩,⟨(R Z2052 u38 38),Z6906,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3318,(R Z7639 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4837 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2431,Z7081,Z2431,Z2431⟩,⟨Z3506,Z7822,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z5037,Z799,Z799⟩,⟨Z1553,Z6737,Z1553,Z1553⟩,⟨Z2749,(R Z7289 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),Z4246,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1004 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z6839 u28 28),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u57 Z2939 57),(R Z7508 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,(R Z4686 u114 114),Z503,Z503⟩,⟨(R u7 Z1148 7),Z5490,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6955 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3355,Z7698,Z3355,Z3355⟩⟩,⟨⟨(R u46 Z667 46),Z4884,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1341,(R Z5800 u107 107),Z1341,Z1341⟩,⟨Z2488,(R Z7132 u28 28),Z2488,Z2488⟩,⟨Z3566,(R Z7848 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z825 1),(R (R Z5056 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6758,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7357 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4368 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1020 84),(R Z5356 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6865 u108 108),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u57 Z3033 57),(R Z7550 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,(R Z4742 u107 107),Z548,Z548⟩,⟨Z1197,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1197,Z1197⟩,⟨Z2249,(R (R Z6997 u28 28) u108 108),Z2249,Z2249⟩,⟨Z3413,(R Z7748 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z703 u110 110),Z4922,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1390,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1390,Z1390⟩,⟨(R u121 Z2548 121),(R Z7178 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3627⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3967,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z883,(R (R Z5249 u100 100) u107 107),Z883,Z883⟩,⟨Z1651,Z6786,Z1651,Z1651⟩,⟨Z2858,Z7416,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z401 1),(R Z4487 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1072,(R Z5403 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u122 122),(R (R Z7595 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z578,(R Z4790 u107 107),Z578,Z578⟩,⟨(R u84 Z1225 84),(R Z5639 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z7041,Z2336,Z2336⟩,⟨Z3452,(R (R Z7766 u28 28) u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),Z4950,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1433,(R Z5853 u114 114),Z1433,Z1433⟩,⟨Z2642,Z7208,Z2642,Z2642⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z782,(R Z4998 u100 100),Z782,Z782⟩,⟨(R (R u93 Z1498 93) u125 125),Z6719,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u84 Z2699 84),Z7262,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4099 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z945 84),Z5294,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z6818,Z1790,Z1790⟩,⟨Z2916,(R Z7479 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z467,(R Z4652 u114 114),Z467,Z467⟩,⟨Z1126,(R Z5473 u107 107),Z1126,Z1126⟩,⟨(R u102 Z2058 102),Z6920,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3322,(R Z7647 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z635 93),(R Z4845 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5692 u63 63) u100 100) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2451 u127 127),(R Z7097 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7827 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z803,(R (R Z5041 u63 63) u127 127),Z803,Z803⟩,⟨(R (R Z1577 u29 29) u63 63),Z6743,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2761,Z7301,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4286,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1008 84),Z5320,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),(R (R Z6844 u28 28) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2955 121),(R Z7520 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨(R u71 Z1163 71),(R Z5495 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6965,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3373,(R Z7716 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z680,(R (R Z4888 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1363 u28 28),(R (R Z5804 u107 107) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7141 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨(R u65 Z847 65),(R (R Z5207 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1635,(R Z6762 u52 52),Z1635,Z1635⟩,⟨Z2829,Z7377,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z364 71),(R Z4446 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z5362 u63 63) u100 100) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1966 102),(R Z6872 u52 52),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z3059 121),(R Z7564 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,Z4748,Z555,Z555⟩,⟨(R Z1207 u20 20),(R Z5621 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2259,Z7017,Z2259,Z2259⟩,⟨Z3425,(R (R Z7752 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4929,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1421,(R (R Z5837 u63 63) u127 127),Z1421,Z1421⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7184 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨Z268,Z3990,Z268,Z268⟩,⟨(R Z888 u20 20),(R Z5254 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1655,Z6790,Z1655,Z1655⟩,⟨(R Z2873 u127 127),(R Z7430 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,(R (R Z5411 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z7612,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z586,(R Z4801 u100 100),Z586,Z586⟩,⟨Z1232,(R (R Z5646 u63 63) u127 127),Z1232,Z1232⟩,⟨(R (R Z2346 u110 110) u125 125),Z7047,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),Z4959,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1437 84),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2647,(R Z7223 u108 108),Z2647,Z2647⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R Z5024 u107 107),Z788,Z788⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6725,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2719,Z7275,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4119 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,(R Z5299 u114 114),Z958,Z958⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),(R Z6829 u28 28),(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨Z2923,(R (R Z7484 u52 52) u108 108),Z2923,Z2923⟩⟩,⟨⟨Z478,(R (R Z4670 u63 63) u127 127),Z478,Z478⟩,⟨(R u7 Z1132 7),(R Z5478 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2071 102),(R Z6928 u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3331,Z7668,Z3331,Z3331⟩⟩,⟨⟨Z647,(R (R Z4870 u107 107) u114 114),Z647,Z647⟩,⟨Z1322,(R Z5703 u100 100),Z1322,Z1322⟩,⟨(R u46 Z2455 46),Z7107,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3534,Z7831,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z807,(R Z5045 u114 114),Z807,Z807⟩,⟨(R u93 Z1582 93),Z6747,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2769 u125 125),(R Z7322 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4312 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1012 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1899 102),Z6849,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2962 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z525,Z4722,Z525,Z525⟩,⟨(R u71 Z1171 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z6978 u108 108),Z2198,Z2198⟩,⟨Z3380,(R (R Z7728 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z686,(R (R (R Z4893 u63 63) u114 114) u127 127),Z686,Z686⟩,⟨Z1373,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1373,Z1373⟩,⟨(R (R Z2506 u108 108) u110 110),Z7155,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3610⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3895,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z854 65),Z5217,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z6768,Z1640,Z1640⟩,⟨Z2838,(R (R Z7393 u52 52) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z368 71),Z4453,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1053,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z6878 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7581,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,Z4771,Z564,Z564⟩,⟨(R u84 Z1215 84),Z5629,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2264 u42 42),(R Z7023 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3433,(R (R Z7757 u28 28) u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),Z4934,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1425 84),(R Z5841 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2613,(R Z7192 u28 28),Z2613,Z2613⟩,Z3654⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4022,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z901 84),(R (R Z5279 u107 107) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1674 1),(R Z6796 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2877 u127 127),Z7441,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4610 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5417 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6896,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3301 126),(R Z7616 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4810,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1265 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7061,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3489,(R Z7783 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4963,Z758,Z758⟩,⟨Z1443,(R (R Z5865 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2655,Z7241,Z2655,Z2655⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R Z5030 u114 114),Z795,Z795⟩,⟨(R u126 Z1542 126),Z6732,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7283 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4218 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1000 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1827,Z6834,Z1827,Z1827⟩,⟨Z2927,Z7494,Z2927,Z2927⟩⟩,⟨⟨(R Z487 u66 66),(R Z4680 u114 114),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1141 7),Z5484,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6942 u108 108),Z2083,Z2083⟩,⟨Z3339,(R Z7692 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1336 u122 122),(R Z5791 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 Z2465 46),Z7122,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3548,(R (R Z7838 u52 52) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,Z5051,Z811,Z811⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7346,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4347 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1016 84),Z5349,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u97 97),Z6853,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u57 Z3020 57),Z7546,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4732 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1177,(R (R Z5507 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2213,(R Z6988 u108 108),Z2213,Z2213⟩,⟨Z3386,(R Z7736 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z695,Z4899,Z695,Z695⟩,⟨Z1379,Z5819,Z1379,Z1379⟩,⟨(R u57 Z2515 57),(R Z7163 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z869,(R (R Z5221 u63 63) u127 127),Z869,Z869⟩,⟨Z1644,(R Z6775 u108 108),Z1644,Z1644⟩,⟨Z2852,(R Z7407 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z387,(R (R Z4466 u63 63) u127 127),Z387,Z387⟩,⟨(R u93 Z1060 93),Z5399,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1990 7),(R Z6883 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3104,(R Z7591 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z573,Z4780,Z573,Z573⟩,⟨(R u84 Z1221 84),Z5634,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2304 46),(R Z7033 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,(R Z7762 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4939,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1429 84),Z5848,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2634 u52 52),(R Z7200 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4047 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z932,(R (R (R Z5284 u63 63) u107 107) u127 127),Z932,Z932⟩,⟨Z1767,(R Z6802 u108 108),Z1767,Z1767⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7449 u28 28) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4620 u63 63) u107 107) u127 127),Z440,Z440⟩,⟨Z1107,Z5439,Z1107,Z1107⟩,⟨Z2024,Z6900,Z2024,Z2024⟩,⟨(R u126 Z3305 126),(R (R Z7628 u52 52) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4833,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5678 u100 100) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2423,(R Z7072 u28 28),Z2423,Z2423⟩,⟨Z3500,(R Z7796 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z770,Z4986,Z770,Z770⟩,⟨(R u93 Z1481 93),(R (R Z5870 u63 63) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2659,(R Z7248 u28 28),Z2659,Z2659⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R Z4995 u100 100),Z778,Z778⟩,⟨(R (R u93 Z1495 93) u125 125),Z6715,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2664,(R (R Z7255 u28 28) u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z309 7),(R Z4086 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),(R (R Z5291 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,Z6813,Z1782,Z1782⟩,⟨Z2911,Z7469,Z2911,Z2911⟩⟩,⟨⟨Z454,(R (R Z4647 u63 63) u127 127),Z454,Z454⟩,⟨Z1123,(R Z5450 u100 100),Z1123,Z1123⟩,⟨(R Z2053 u38 38),Z6910,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3319,(R Z7641 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z629,(R (R Z4840 u100 100) u107 107),Z629,Z629⟩,⟨Z1288,(R (R Z5687 u100 100) u114 114),Z1288,Z1288⟩,⟨(R (R Z2448 u107 107) u127 127),Z7088,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3517,(R Z7823 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3824,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z800,Z5038,Z800,Z800⟩,⟨Z1558,(R Z6738 u28 28),Z1558,Z1558⟩,⟨Z2755,(R Z7292 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4251 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1005 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6841 u28 28),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u57 Z2941 57),(R Z7510 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,(R (R (R Z4689 u63 63) u114 114) u127 127),Z512,Z512⟩,⟨(R u7 Z1149 7),Z5491,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6957 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3357,Z7713,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z670 46),Z4885,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1355,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1355,Z1355⟩,⟨Z2489,(R (R Z7133 u28 28) u108 108),Z2489,Z2489⟩,⟨Z3568,(R (R Z7849 u52 52) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u65 Z840 65),(R Z5196 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6759,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R (R Z7358 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1021 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1960 102),Z6866,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3034 57),(R Z7557 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R Z4745 u114 114),Z550,Z550⟩,⟨Z1202,(R Z5618 u107 107),Z1202,Z1202⟩,⟨Z2250,(R (R Z6999 u28 28) u52 52),Z2250,Z2250⟩,⟨Z3415,(R Z7749 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z704 u110 110),Z4924,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1391,(R (R Z5831 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z7179,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3971 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z884,(R Z5250 u100 100),Z884,Z884⟩,⟨Z1652,Z6787,Z1652,Z1652⟩,⟨Z2863,(R Z7419 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),(R Z4506 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1076,(R Z5405 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7596 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z580,(R Z4793 u114 114),Z580,Z580⟩,⟨(R u84 Z1226 84),(R Z5640 u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3454,(R Z7767 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4951 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),(R Z5854 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2644,(R Z7211 u108 108),Z2644,Z2644⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R (R (R Z5001 u63 63) u100 100) u127 127),Z783,Z783⟩,⟨(R (R u93 Z1499 93) u125 125),Z6720,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u84 Z2701 84),Z7272,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z947 84),Z5296,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6819 u28 28),Z1791,Z1791⟩,⟨Z2917,Z7480,Z2917,Z2917⟩⟩,⟨⟨(R u106 Z470 106),Z4654,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1127,(R Z5474 u107 107),Z1127,Z1127⟩,⟨(R u102 Z2059 102),(R Z6922 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3325,(R (R Z7648 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z637 93),(R Z4847 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5696 u100 100) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7100,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,(R (R Z7828 u52 52) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R Z5042 u114 114),Z804,Z804⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z6744 u108 108),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2764,(R Z7303 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),Z4302,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1009 84),(R Z5321 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1894 u38 38),(R Z6845 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R (R Z4707 u63 63) u127 127),Z518,Z518⟩,⟨(R u71 Z1165 71),(R Z5496 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2193,(R Z6967 u108 108),Z2193,Z2193⟩,⟨Z3375,(R Z7719 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z681,(R Z4889 u114 114),Z681,Z681⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7152,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z6763,Z1637,Z1637⟩,⟨Z2831,Z7378,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z365 71),(R Z4447 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,(R (R Z5384 u107 107) u114 114),Z1046,Z1046⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6874 u108 108),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7566 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z557,Z4749,Z557,Z557⟩,⟨(R u84 Z1209 84),(R Z5622 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,(R Z7018 u108 108),Z2260,Z2260⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4930,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1422 84),(R Z5838 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z7185,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3998,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z891 84),(R Z5256 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1657,(R Z6791 u52 52),Z1657,Z1657⟩,⟨Z2874,Z7431,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z422 65),(R Z4594 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,Z5413,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z7613,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z593,(R Z4804 u107 107),Z593,Z593⟩,⟨Z1235,Z5648,Z1235,Z1235⟩,⟨(R Z2347 u125 125),(R Z7049 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,(R Z7778 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R Z4960 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1438 84),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2649,Z7227,Z2649,Z2649⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,(R Z5025 u107 107),Z790,Z790⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6726,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2732,(R Z7276 u52 52),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z320 71),Z4190,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,(R (R (R Z5302 u63 63) u114 114) u127 127),Z969,Z969⟩,⟨(R (R Z1816 u100 100) u107 107),Z6830,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2924,(R Z7485 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u106 Z479 106),(R (R Z4671 u63 63) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u7 Z1135 7),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2072 102),Z6931,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3333,(R Z7669 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4872 u107 107),Z652,Z652⟩,⟨Z1326,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1326,Z1326⟩,⟨Z2459,(R Z7108 u28 28),Z2459,Z2459⟩,⟨Z3545,(R Z7832 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z808,(R (R (R Z5046 u63 63) u114 114) u127 127),Z808,Z808⟩,⟨(R u93 Z1590 93),Z6748,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2770 u125 125),Z7325,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4334 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R Z5343 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1900 102),Z6850,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2963 121),(R Z7528 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R (R Z4726 u63 63) u127 127),Z540,Z540⟩,⟨(R u71 Z1172 71),Z5503,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z6980 u52 52),Z2207,Z2207⟩,⟨Z3382,(R Z7729 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z689,Z4894,Z689,Z689⟩,⟨Z1374,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1374,Z1374⟩,⟨Z2507,(R Z7156 u52 52),Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3907,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u65 Z856 65),Z5218,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1641,(R Z6769 u28 28),Z1641,Z1641⟩,⟨Z2848,(R Z7394 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),Z4455,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1054 93),(R Z5391 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R (R Z6879 u52 52) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7584 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4772 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1217,(R (R Z5631 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2295,(R Z7027 u108 108),Z2295,Z2295⟩,⟨Z3437,(R (R Z7759 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1426,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1426,Z1426⟩,⟨Z2629,Z7195,Z2629,Z2629⟩,Z3656⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,⟨(R (R Z915 u66 66) u114 114),(R Z5280 u107 107),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u1 Z1675 1),Z6799,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2878,(R Z7442 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5434 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6897 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3302 126),(R Z7619 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4812 u63 63) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5673 u100 100) u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7064 u108 108),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3491,(R Z7787 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z761,(R (R Z4965 u63 63) u127 127),Z761,Z761⟩,⟨(R u93 Z1475 93),(R (R Z5867 u63 63) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2656,(R Z7244 u108 108),Z2656,Z2656⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,Z5034,Z796,Z796⟩,⟨(R u126 Z1544 126),Z6733,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7284,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4228,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1001 84),Z5308,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1836,(R Z6835 u108 108),Z1836,Z1836⟩,⟨Z2928,(R Z7497 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z496,(R Z4682 u114 114),Z496,Z496⟩,⟨(R u7 Z1143 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6943,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R (R Z7693 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z657,Z4879,Z657,Z657⟩,⟨(R Z1337 u122 122),(R Z5792 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2467 46),Z7127,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3550,(R Z7843 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5053 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,(R Z6754 u28 28),Z1614,Z1614⟩,⟨(R u126 Z2807 126),Z7347,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4358,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1017 84),(R (R Z5351 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6855,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u57 Z3021 57),Z7547,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4734,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1182,(R (R Z5508 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2214,(R Z6990 u52 52),Z2214,Z2214⟩,⟨Z3388,(R (R Z7737 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4900 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1386,Z5821,Z1386,Z1386⟩,⟨(R u57 Z2518 57),(R Z7165 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z871,(R Z5235 u100 100),Z871,Z871⟩,⟨Z1646,(R Z6777 u52 52),Z1646,Z1646⟩,⟨Z2854,Z7408,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1062,Z5400,Z1062,Z1062⟩,⟨(R u7 Z1992 7),Z6884,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,(R Z7592 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z574,(R (R Z4783 u63 63) u127 127),Z574,Z574⟩,⟨Z1222,Z5635,Z1222,Z1222⟩,⟨Z2310,(R Z7036 u52 52),Z2310,Z2310⟩,⟨Z3446,(R (R Z7763 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R Z4940 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1430,(R (R Z5849 u63 63) u127 127),Z1430,Z1430⟩,⟨(R Z2635 u52 52),Z7203,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4055,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z935,Z5285,Z935,Z935⟩,⟨Z1768,Z6807,Z1768,Z1768⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7450 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z441,Z4630,Z441,Z441⟩,⟨Z1108,Z5440,Z1108,Z1108⟩,⟨Z2030,Z6902,Z2030,Z2030⟩,⟨(R u126 Z3306 126),(R Z7629 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,Z4834,Z621,Z621⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2426 u63 63),Z7075,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3501,(R Z7819 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z771,Z4987,Z771,Z771⟩,⟨(R u93 Z1484 93),(R (R Z5871 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2660,(R Z7250 u28 28),Z2660,Z2660⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R (R Z4996 u100 100) u114 114),Z779,Z779⟩,⟨(R (R u93 Z1496 93) u125 125),Z6716,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2665,Z7258,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z312 7),Z4094,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z943,(R Z5292 u114 114),Z943,Z943⟩,⟨Z1787,(R Z6814 u108 108),Z1787,Z1787⟩,⟨Z2912,(R Z7470 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z461,(R (R Z4648 u63 63) u127 127),Z461,Z461⟩,⟨Z1124,(R Z5451 u100 100),Z1124,Z1124⟩,⟨(R Z2054 u38 38),(R Z6913 u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3320,(R Z7645 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z631 93),(R Z4842 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1296,(R Z5688 u100 100),Z1296,Z1296⟩,⟨(R Z2449 u107 107),Z7095,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,Z7824,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,Z5039,Z801,Z801⟩,⟨Z1559,Z6739,Z1559,Z1559⟩,⟨Z2757,Z7293,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),Z4262,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1006 84),Z5314,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,(R Z6842 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7515,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,(R (R (R Z4691 u63 63) u114 114) u127 127),Z514,Z514⟩,⟨(R u71 Z1158 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7714 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),Z4886,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1358,(R (R Z5802 u107 107) u114 114),Z1358,Z1358⟩,⟨Z2490,(R (R Z7135 u28 28) u52 52),Z2490,Z2490⟩,⟨Z3569,(R Z7850 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨(R u65 Z843 65),(R Z5202 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1633,(R Z6760 u108 108),Z1633,Z1633⟩,⟨Z2826,(R Z7359 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4434 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1022 84),(R Z5358 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z6867 u52 52),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u121 Z3046 121),(R Z7561 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨(R Z1203 u20 20),(R (R Z5619 u107 107) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z7002,Z2251,Z2251⟩,⟨Z3422,(R (R Z7750 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4925 u100 100),Z705,Z705⟩,⟨Z1392,(R (R Z5834 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R Z2556 u97 97) u114 114),Z7181,(R (R Z2556 u97 97) u114 114),(R (R Z2556 u97 97) u114 114)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3974,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z885 u20 20),(R Z5251 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1653,Z6788,Z1653,Z1653⟩,⟨Z2864,(R Z7421 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7598,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z583,Z4794,Z583,Z583⟩,⟨(R u84 Z1227 84),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7044,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,(R (R Z7768 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R Z4954 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2645,(R Z7217 u28 28),Z2645,Z2645⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,(R Z5022 u107 107),Z785,Z785⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6721 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u84 Z2710 84),Z7273,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4107,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),(R (R Z5297 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z6822,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨Z2920,(R Z7481 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u106 Z473 106),Z4661,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1128,(R (R Z5475 u107 107) u114 114),Z1128,Z1128⟩,⟨Z2064,Z6925,Z2064,Z2064⟩,⟨Z3326,(R (R Z7650 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5697 u63 63) u100 100) u114 114) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7101,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3530,(R Z7829 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,(R Z5043 u114 114),Z805,Z805⟩,⟨(R u93 Z1580 93),Z6745,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2766 u125 125),Z7313,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨(R u84 Z1010 84),Z5322,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1895 u38 38),(R (R Z6846 u28 28) u52 52),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4714,Z519,Z519⟩,⟨(R u71 Z1167 71),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z6972 u28 28),Z2194,Z2194⟩,⟨Z3376,(R Z7723 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4890 u114 114),Z683,Z683⟩,⟨(R Z1365 u28 28),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7153,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3608⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3875,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z851 65),(R Z5210 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,Z6764,Z1638,Z1638⟩,⟨Z2832,(R Z7379 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z366 71),(R Z4448 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1049 u29 29),(R Z5385 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6875,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3071,(R Z7568 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z559,(R (R Z4750 u63 63) u127 127),Z559,Z559⟩,⟨Z1212,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1212,Z1212⟩,⟨Z2261,Z7019,Z2261,Z2261⟩,⟨Z3428,(R Z7754 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1423,(R Z5839 u114 114),Z1423,Z1423⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7190,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4002 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z892 84),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1658,Z6794,Z1658,Z1658⟩,⟨(R Z2875 u127 127),Z7437,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4599 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5414 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),(R Z7614 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4807 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u57 Z1239 57),(R (R Z5649 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7052,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3475,Z7779,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z751 71),Z4961,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1439,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1439,Z1439⟩,⟨Z2651,Z7232,Z2651,Z2651⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R Z5027 u107 107),Z791,Z791⟩,⟨(R u126 Z1539 126),(R Z6727 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2735,Z7277,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4194,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),Z5303,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1823,Z6832,Z1823,Z1823⟩,⟨Z2925,(R Z7488 u52 52),Z2925,Z2925⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4672 u63 63) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u7 Z1137 7),Z5481,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z6939,Z2076,Z2076⟩,⟨Z3335,(R Z7671 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4873 u107 107),Z653,Z653⟩,⟨Z1328,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1328,Z1328⟩,⟨Z2461,Z7112,Z2461,Z2461⟩,⟨Z3546,(R Z7833 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z809,Z5047,Z809,Z809⟩,⟨(R u93 Z1591 93),Z6749,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2771 u125 125),(R Z7328 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4335 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1014 84),(R Z5346 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1905 102),Z6851,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7529 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4730 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u71 Z1174 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z6982 u28 28),Z2210,Z2210⟩,⟨Z3384,(R Z7732 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨Z1375,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z7157,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,⟨Z859,Z5219,Z859,Z859⟩,⟨Z1642,Z6772,Z1642,Z1642⟩,⟨(R Z2850 u63 63),Z7404,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4458,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1056,(R (R Z5396 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R Z6880 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4777,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1219 84),(R Z5632 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2297 46),(R Z7031 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3441,(R Z7760 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4936 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1427,Z5843,Z1427,Z1427⟩,⟨Z2632,(R Z7198 u108 108),Z2632,Z2632⟩,Z3658⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4042,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z917,(R Z5282 u107 107),Z917,Z917⟩,⟨(R Z1680 u34 34),Z6800,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2888,(R Z7446 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5436,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),(R Z7623 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4829 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1270 121),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z7069,Z2401,Z2401⟩,⟨Z3495,(R Z7791 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z764,(R Z4982 u107 107),Z764,Z764⟩,⟨(R u93 Z1476 93),(R (R Z5868 u63 63) u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2657,Z7245,Z2657,Z2657⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z797,(R (R Z5035 u63 63) u127 127),Z797,Z797⟩,⟨(R u126 Z1545 126),Z6734,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7287 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4232 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1002 84),(R (R Z5309 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6836,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2929,Z7505,Z2929,Z2929⟩⟩,⟨⟨Z499,(R Z4683 u114 114),Z499,Z499⟩,⟨(R u7 Z1145 7),(R Z5488 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R Z6944 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z7694 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z663,(R (R Z4882 u63 63) u127 127),Z663,Z663⟩,⟨(R Z1338 u122 122),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2472,(R Z7130 u28 28),Z2472,Z2472⟩,⟨Z3563,(R (R Z7844 u52 52) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),Z5054,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6755,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7349 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4365 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1018 84),(R (R Z5354 u100 100) u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1954 102),Z6863,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3022 57),(R Z7548 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,Z4736,Z546,Z546⟩,⟨Z1191,(R (R Z5589 u100 100) u107 107),Z1191,Z1191⟩,⟨Z2247,(R Z6994 u28 28),Z2247,Z2247⟩,⟨Z3390,(R Z7738 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4902 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1388,(R (R Z5822 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u57 Z2524 57),(R Z7167 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,(R Z5238 u107 107),Z873,Z873⟩,⟨Z1649,Z6782,Z1649,Z1649⟩,⟨Z2855,(R Z7409 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4478 u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1064 93),Z5401,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,(R (R Z7593 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z575,Z4784,Z575,Z575⟩,⟨Z1223,Z5636,Z1223,Z1223⟩,⟨Z2332,Z7038,Z2332,Z2332⟩,⟨Z3447,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),(R Z4946 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1431 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2637 u52 52),Z7204,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4058,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z938 u20 20),Z5287,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,(R Z6808 u28 28),Z1770,Z1770⟩,⟨Z2905,(R (R Z7451 u28 28) u52 52),Z2905,Z2905⟩⟩,⟨⟨Z443,Z4642,Z443,Z443⟩,⟨Z1112,(R (R Z5442 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2036,Z6903,Z2036,Z2036⟩,⟨(R Z3315 u127 127),(R Z7632 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z625 u29 29),Z4835,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u121 Z1277 121),(R Z5682 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2427 u63 63),Z7076,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3503,Z7820,Z3503,Z3503⟩⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨(R u93 Z1485 93),(R (R Z5872 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2661,(R Z7252 u28 28),Z2661,Z2661⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R Z4997 u100 100),Z780,Z780⟩,⟨(R (R u93 Z1497 93) u125 125),Z6717,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2697,(R Z7261 u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z314 7),(R Z4098 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z944 84),Z5293,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1788,Z6815,Z1788,Z1788⟩,⟨Z2914,(R Z7472 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R Z462 u42 42),(R Z4650 u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1125,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1125,Z1125⟩,⟨Z2055,Z6919,Z2055,Z2055⟩,⟨Z3321,(R Z7646 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z632,(R (R Z4843 u100 100) u114 114),Z632,Z632⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5691 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7096,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3521,(R Z7825 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,Z5040,Z802,Z802⟩,⟨(R Z1574 u29 29),Z6741,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2758,Z7300,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4278 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1007 84),(R Z5318 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1883,(R Z6843 u28 28),Z1883,Z1883⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7518 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,(R (R (R Z4692 u63 63) u114 114) u127 127),Z515,Z515⟩,⟨(R u71 Z1161 71),(R Z5494 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6964,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3372,Z7715,Z3372,Z3372⟩⟩,⟨⟨Z679,Z4887,Z679,Z679⟩,⟨Z1361,(R (R Z5803 u107 107) u114 114),Z1361,Z1361⟩,⟨Z2500,(R Z7136 u28 28),Z2500,Z2500⟩,⟨Z3570,(R (R Z7851 u52 52) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),Z5203,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1634,Z6761,Z1634,Z1634⟩,⟨Z2828,Z7367,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,(R Z5361 u100 100),Z1023,Z1023⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6870 u108 108),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u121 Z3048 121),(R (R Z7562 u52 52) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z553,Z4747,Z553,Z553⟩,⟨(R Z1205 u20 20),(R Z5620 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,Z7016,Z2252,Z2252⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R Z4928 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1393,(R (R Z5836 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7182,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,⟨(R Z887 u20 20),(R Z5253 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1654,(R Z6789 u108 108),Z1654,Z1654⟩,⟨(R Z2872 u127 127),Z7427,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1079,Z5409,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7601 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z584,(R (R Z4798 u63 63) u127 127),Z584,Z584⟩,⟨Z1228,Z5643,Z1228,Z1228⟩,⟨(R (R Z2345 u110 110) u125 125),Z7046,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,Z7776,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1436,(R Z5857 u114 114),Z1436,Z1436⟩,⟨Z2646,Z7220,Z2646,Z2646⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,(R (R Z5023 u107 107) u114 114),Z787,Z787⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6724,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7274 u108 108),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z952 84),(R Z5298 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6824,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2921,(R Z7483 u108 108),Z2921,Z2921⟩⟩,⟨⟨(R u106 Z476 106),Z4666,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1129,(R Z5477 u107 107),Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z6926,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z644 93),(R Z4869 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1317,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1317,Z1317⟩,⟨Z2454,Z7106,Z2454,Z2454⟩,⟨Z3531,(R Z7830 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z806,(R Z5044 u114 114),Z806,Z806⟩,⟨(R u93 Z1581 93),(R Z6746 u52 52),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2767 u125 125),(R Z7316 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1011 84),Z5324,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1897,(R Z6847 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7526 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z522,(R (R Z4719 u63 63) u127 127),Z522,Z522⟩,⟨(R u71 Z1169 71),Z5499,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6975,Z2196,Z2196⟩,⟨Z3378,(R Z7727 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z684,(R Z4891 u114 114),Z684,Z684⟩,⟨Z1372,(R Z5812 u107 107),Z1372,Z1372⟩,⟨(R Z2504 u110 110),(R Z7154 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3609⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3881,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z853 65),(R Z5216 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1639,Z6765,Z1639,Z1639⟩,⟨Z2837,(R Z7381 u52 52),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z367 71),Z4450,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1051 93),(R Z5387 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R Z6876 u52 52),Z1977,Z1977⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4769,Z561,Z561⟩,⟨(R u84 Z1213 84),(R Z5626 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2262,(R Z7020 u52 52),Z2262,Z2262⟩,⟨Z3430,(R (R Z7755 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1424,(R Z5840 u114 114),Z1424,Z1424⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7191,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3653⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4014 u107 107),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z895,(R Z5278 u107 107),Z895,Z895⟩,⟨(R u1 Z1672 1),Z6795,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2876 u127 127),(R Z7440 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5416 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7615,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4809,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u57 Z1245 57),(R (R Z5651 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7055,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3488,(R Z7780 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z754,Z4962,Z754,Z754⟩,⟨(R u84 Z1440 84),Z5863,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2652,(R Z7238 u28 28),Z2652,Z2652⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,(R (R (R Z5028 u63 63) u107 107) u127 127),Z794,Z794⟩,⟨(R u126 Z1541 126),Z6731,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7279 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4208 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z998 84),Z5305,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,Z6833,Z1825,Z1825⟩,⟨Z2926,(R Z7491 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u106 Z485 106),(R Z4679 u114 114),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u7 Z1139 7),(R Z5482 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u100 100),Z6940,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3337,(R Z7690 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z654,(R Z4874 u107 107),Z654,Z654⟩,⟨Z1331,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1331,Z1331⟩,⟨Z2463,Z7121,Z2463,Z2463⟩,⟨Z3547,(R Z7837 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z810,(R (R Z5050 u63 63) u127 127),Z810,Z810⟩,⟨(R Z1604 u127 127),Z6750,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2800 126),Z7337,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4342,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1015 84),Z5347,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1911,(R Z6852 u108 108),Z1911,Z1911⟩,⟨Z3018,Z7532,Z3018,Z3018⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4731 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u71 Z1175 71),Z5506,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z6985,Z2212,Z2212⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z692,(R (R Z4897 u63 63) u127 127),Z692,Z692⟩,⟨Z1376,(R Z5817 u114 114),Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z7162,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3923,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,Z5220,Z864,Z864⟩,⟨Z1643,Z6773,Z1643,Z1643⟩,⟨(R Z2851 u63 63),Z7405,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z386,Z4462,Z386,Z386⟩,⟨(R u93 Z1058 93),(R Z5397 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),(R Z6881 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3102,(R Z7590 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z572 u28 28),(R Z4778 u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1220 84),Z5633,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2299 46),(R (R Z7032 u52 52) u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,(R (R Z7761 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4937,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1428 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2633,Z7199,Z2633,Z2633⟩,Z3661⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4046 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z928,(R Z5283 u107 107),Z928,Z928⟩,⟨Z1765,Z6801,Z1765,Z1765⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7448 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4619 u63 63) u107 107) u127 127),Z436,Z436⟩,⟨Z1105,(R Z5437 u114 114),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6899 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3304 126),(R Z7627 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z599,(R Z4832 u114 114),Z599,Z599⟩,⟨(R u121 Z1271 121),(R (R Z5676 u100 100) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,Z7070,Z2402,Z2402⟩,⟨Z3498,(R (R Z7792 u52 52) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z768,(R Z4985 u114 114),Z768,Z768⟩,⟨(R u93 Z1479 93),Z5869,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2658,(R Z7246 u52 52),Z2658,Z2658⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z798,(R Z5036 u114 114),Z798,Z798⟩,⟨(R u126 Z1546 126),Z6735,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2746,(R (R Z7288 u52 52) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z327 71),Z4239,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1003 84),Z5310,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1841 u34 34) u52 52),Z6838,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2930,Z7506,Z2930,Z2930⟩⟩,⟨⟨Z500,(R Z4684 u114 114),Z500,Z500⟩,⟨(R u7 Z1146 7),Z5489,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z6947,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,(R (R Z7695 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u46 Z665 46),(R Z4883 u114 114),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1339 u122 122),(R (R Z5796 u107 107) u114 114),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2479 u64 64),(R Z7131 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3564,(R Z7845 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),(R (R Z5055 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6757,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2813 126),(R Z7355 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4367 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1019 84),(R Z5355 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6864,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u57 Z3032 57),Z7549,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,(R Z4739 u100 100),Z547,Z547⟩,⟨Z1196,(R Z5591 u100 100),Z1196,Z1196⟩,⟨Z2248,(R Z6996 u28 28),Z2248,Z2248⟩,⟨Z3412,(R (R Z7739 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4903 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1389,(R Z5824 u114 114),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,Z5240,Z882,Z882⟩,⟨Z1650,(R Z6783 u28 28),Z1650,Z1650⟩,⟨Z2857,(R Z7413 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z398 1),(R Z4486 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1067 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1995 7),Z6886,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7594 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z577,(R Z4787 u100 100),Z577,Z577⟩,⟨Z1224,(R (R Z5637 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2334,Z7040,Z2334,Z2334⟩,⟨Z3449,(R (R Z7765 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z739 71),Z4949,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1432,(R (R Z5852 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2640,(R Z7205 u28 28),Z2640,Z2640⟩,Z3668⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z940 u20 20),Z5288,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z6811,Z1771,Z1771⟩,⟨Z2909,(R Z7452 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z446,Z4644,Z446,Z446⟩,⟨Z1114,(R (R Z5445 u100 100) u107 107),Z1114,Z1114⟩,⟨Z2047,Z6905,Z2047,Z2047⟩,⟨Z3317,Z7636,Z3317,Z3317⟩⟩,⟨⟨Z626,Z4836,Z626,Z626⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5683 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2429,(R Z7078 u108 108),Z2429,Z2429⟩,⟨Z3505,(R Z7821 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z775,Z4989,Z775,Z775⟩,⟨(R u93 Z1487 93),Z6713,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2662,(R (R Z7253 u28 28) u108 108),Z2662,Z2662⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34158 ok34158)
