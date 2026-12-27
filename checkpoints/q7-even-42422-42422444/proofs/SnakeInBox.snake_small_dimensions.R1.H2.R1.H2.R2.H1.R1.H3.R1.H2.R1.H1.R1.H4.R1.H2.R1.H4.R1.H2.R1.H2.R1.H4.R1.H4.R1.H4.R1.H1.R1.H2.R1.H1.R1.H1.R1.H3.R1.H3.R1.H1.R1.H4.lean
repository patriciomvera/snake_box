import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911876090232843) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 8265096207105371308084) (lf 11611185315) (lf 11611185315)) (node (lf 1827015) (lf 936825696159399948) (lf 1827015) (lf 1827015)) (node (lf 62129856929895) (lf 8781541996272953114686) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 94568470126724) (lf 83569997840408) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243495) (lf 963870382929657910) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 7305676339897124077576) (lf 118211661586583) (lf 118211661586583)) (lf 16712007896)) (node (node (lf 84023517438318590189256710) (lf 8855301932278463594524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259547) (lf 123158187999296) (lf 12819259547) (lf 12819259547)) (node (lf 14832853197) (lf 7674755338759085572108) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 88521223397525) (lf 1008900880974020652) (lf 88521223397525) (lf 88521223397525)) (node (lf 126458200121538) (lf 8855401042256591503444) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455)) (lf 3457383))) (node (node (node (lf 1597587) (lf 131948912394251) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 9150566944242804670516) (lf 15503515811) (lf 15503515811)) (node (lf 132506252353741) (lf 7231754255613330292744) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 8781587036667273412678) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473609) (lf 117657945423896) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 8855473083357955145782) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 8781541966586139164680) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 1677910037) (lf 8855401011470265925660) (lf 1677910037) (lf 1677910037)) (node (lf 12953575607) (lf 1008922871206674504) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422495262) (lf 7969687075554907602964) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3211591)) (node (node (lf 6375596059) (lf 8855446056262632734764) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 14227947604) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 8191147090228696973344) (lf 135805726941351) (lf 135805726941351)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 7895981166252251250712) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 7527136373262611120182) (lf 127554490237064) (lf 127554490237064)) (node (lf 1744981) (lf 7969660047360073564168) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 8781695136252470034526) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 6641602571436743295004) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1116998268757803072) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 6493920523659648335884) (lf 136903762043093) (lf 136903762043093)) (lf 3227925)) (node (node (lf 88520954929289) (lf 810742495758942252) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 15033172040) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 8191237155624174780436) (lf 123710025179345) (lf 123710025179345)) (lf 3490125)) (node (node (lf 87046201075363972919787536) (lf 8855256909476329340980) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698504387) (lf 8486511200076538052698) (lf 14698504387) (lf 14698504387)) (node (lf 1621361844068098120) (lf 7305658340891777351716) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3219847))) (node (node (node (lf 10201669764) (lf 8855256894083166552088) (lf 10201669764) (lf 10201669764)) (node (lf 90673421238057828838834188) (lf 12214403126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573102740) (lf 8559982879317617229832) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986798679)) (node (node (lf 117108525703317) (lf 8264952078723155656732) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 116561118134336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909840411) (lf 7231817308207136849932) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 10404368998033136959498) (lf 8264961094718503436332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295802051) (lf 119860458373196) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 6125039690877872898070) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 11208532131) (lf 981883680853655604) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 9150666047623862812768) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 8191246172719034187814) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1008889885857349643)))) (node (node (node (node (lf 286727) (lf 589835) (lf 286727) (lf 286727)) (node (lf 1482917) (lf 116560312827956) (lf 1482917) (lf 1482917)) (node (lf 1712209) (lf 972886379418288198) (lf 1712209) (lf 1712209)) (node (lf 1648378493627318318) (lf 7969885260326791331908) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 918828892453707908) (lf 7896125281440327368728) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695688749) (lf 8265123229802647207990) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 7305766411889671651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958573)) (node (node (lf 100615582834835) (lf 963856087936204828) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752076954) (lf 1080969471202246720) (lf 12752076954) (lf 12752076954)) (node (lf 15101304989) (lf 8560226075896518934540) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 121506572181645) (lf 8265060173910305767468) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 9150566961834990714964) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427989127239) (lf 8560226081394077073430) (lf 65427989127239) (lf 65427989127239)) (lf 3342697))) (node (node (node (lf 872488965) (lf 6346382606463792283672) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 8855446060660679245876) (lf 11879637157) (lf 11879637157)) (node (lf 6107603027) (lf 8559919828922833928200) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 8781650087062056714310) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5436219409) (lf 119856968712216) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 12214681654) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 8191291192222633558024) (lf 66526426882073) (lf 66526426882073)) (lf 3293449)) (node (node (lf 1677910025) (lf 9150566931048665137180) (lf 1677910025) (lf 1677910025)) (node (lf 4362592289) (lf 981902372551442504) (lf 4362592289) (lf 4362592289)) (node (lf 14967070935) (lf 7305631310497920057364) (lf 14967070935) (lf 14967070935)) (lf 3342663)) (node (node (lf 1318945) (lf 1080958476085968940) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 8855419057754612645974) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 7453376406470775062560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 810731500642664472) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8486367065097252634678) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12544308436063486509076) (lf 5903633718300100444168) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023603)) (node (node (lf 29139004497941) (lf 7895981168451274506268) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148048020) (lf 8043699256020504772672) (lf 12148048020) (lf 12148048020)) (node (lf 136903762043033) (lf 7453151215494289850380) (lf 136903762043033) (lf 136903762043033)) (lf 3293463)) (node (node (lf 119307817394325) (lf 8043591158634331406380) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161584323) (lf 868424) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 8560181044298291658772) (lf 123709890961569) (lf 123709890961569)) (lf 3342673)) (node (node (lf 123708011454621) (lf 7822284277342989189172) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 9150621008329054142554) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 7674737337554715590692) (lf 136905372803303) (lf 136905372803303)) (lf 3441021))) (node (node (node (lf 614411) (lf 7822284261949826400280) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 918834386655871030) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470535) (lf 7969714090555602108424) (lf 52232641470535) (lf 52232641470535)) (lf 16712130775)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526773) (lf 8855401031261475225664) (lf 4362526773) (lf 4362526773)) (node (lf 12765696388194831515674) (lf 7231844329804901122060) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326241)) (node (node (lf 14698111123) (lf 9150404810258172526636) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 15906660549) (lf 8560009908611962896406) (lf 15906660549) (lf 15906660549)) (lf 3539291)) (node (node (lf 11476983971) (lf 1080962874132201524) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 15435907174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742797) (lf 8560262118987189125158) (lf 7315742797) (lf 7315742797)) (lf 981870486713761803)))) (node (node (node (node (lf 286739) (lf 963886874261880843) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 963869283418030132) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192777) (lf 1044949471014486096) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8191291225207982391364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385031) (lf 112160387203096) (lf 385031) (lf 385031)) (node (lf 11216124835161333678096) (lf 9150566945342316298294) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061472918) (lf 7969876220142187741192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1933532)) (node (node (lf 100065759912082) (lf 10469572636) (lf 100065759912082) (lf 100065759912082)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 8265136760400524181660) (lf 7305586274501646270484) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277113)) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745223) (lf 9150593983432754987092) (lf 57730333745223) (lf 57730333745223)) (node (lf 108202919607636519910162470) (lf 7305631313796454940698) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 7526974227183351070744) (lf 1409392645) (lf 1409392645)) (node (lf 15637815463) (lf 9150620987438333214772) (lf 15637815463) (lf 15637815463)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (node (lf 1085497268139327664) (lf 8560226109981379395658) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 918839882200711232) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 8560289124092278980616) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 2214797333) (lf 126454307012636) (lf 2214797333) (lf 2214797333)) (node (lf 4362477601) (lf 1117010363385823304) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018337) (lf 7305658332095684329492) (lf 53332690018337) (lf 53332690018337)) (lf 3490121)) (node (node (lf 53328528777241) (lf 131952938975276) (lf 53328528777241) (lf 53328528777241)) (node (lf 99135754527527676485861384) (lf 9150593984532266614870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 8560181050895361425440) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 319495) (lf 8264952076524132401176) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 954863182198407222) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 7305586267904576503816) (lf 121510599237829) (lf 121510599237829)) (lf 135255098540210)) (node (node (lf 83418980732527781374738436) (lf 8855211860285916020764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691307031) (lf 9150503900445091135552) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930329) (lf 8559955859918876213260) (lf 136904298930329) (lf 136904298930329)) (lf 3244315)) (node (node (lf 972865490711134356) (lf 8855247897879028072492) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161633475) (lf 954875278302806092) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 8191291198819703324692) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473749)) (node (node (lf 1008911880453062808) (lf 8486367063997741006900) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12249124497688531386380) (lf 14630600794) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2040041) (lf 8560226089090658467876) (lf 2040041) (lf 2040041)) (lf 3383707))) (node (node (node (lf 42334217674757) (lf 864774698452910104) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062944631225090188) (lf 8265096208204882935862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511405016791359471638) (lf 7305649318299359805448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 7822230220957885309074) (lf 7896026204447548293148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 981890278997311552) (lf 8120705079) (lf 8120705079)) (node (lf 122610245001371) (lf 8191075021639542636556) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 18143888236557) (lf 7822284272944942678060) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027664485213765386246) (lf 126457528238156) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709669) (lf 8191102048734865047574) (lf 15906709669) (lf 15906709669)) (lf 3375457)) (node (node (lf 15235113123) (lf 8043699249423435006004) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 1117024657037197418) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 8560172049193664806954) (lf 7315497005) (lf 7315497005)) (lf 1080958476085461003)))) (node (node (node (node (lf 1204357) (lf 14630469639) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 8265123228703135580212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396716473473078722576) (lf 5534653800828964536328) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129454063665) (lf 8560199086184591867974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 116558433779736) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 8855446061760190873654) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603593) (lf 7674737322161552801800) (lf 48934106603593) (lf 48934106603593)) (lf 3252619)) (node (node (lf 117659959222418) (lf 8486457122796149047324) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 1080976068271767624) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 8559964871516177481748) (lf 53332690001951) (lf 53332690001951)) (lf 3408193)) (node (node (lf 4228128799) (lf 8855401020266358947884) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874309) (lf 9150621005030519259220) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288167) (lf 7305649331493499338784) (lf 135805324288167) (lf 135805324288167)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 9150287705672744402968) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 9150666023434607001652) (lf 15637717129) (lf 15637717129)) (node (lf 14430134467) (lf 7231790284410349322248) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8781623070961850581072) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 10201415704) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 1008911876090298432) (lf 4094074917) (lf 4094074917)) (node (lf 53332287234073) (lf 5903624713299868942348) (lf 53332287234073) (lf 53332287234073)) (lf 3260687)) (node (node (lf 5972893705) (lf 131951865233436) (lf 5972893705) (lf 5972893705)) (node (lf 12953567408) (lf 1117012562409111624) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 7305793440084505690132) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375437)) (node (node (lf 87045020344130017658339344) (lf 7822239241346715402292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175328511995280900106) (lf 14362165334) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528037642313) (lf 8191291205416773091360) (lf 66528037642313) (lf 66528037642313)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 98966247473176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 1035927976699035702) (lf 33538124898317) (lf 33538124898317)) (node (lf 990910679573217476) (lf 8559964864919107715080) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023543)) (node (node (lf 117108525670547) (lf 7084360458003596869660) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 8486457142587358347328) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117012018962530456) (lf 7305586270103599759372) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3473693)) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 9150548943038434689100) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 8560262109091584475156) (lf 7181492323) (lf 7181492323)) (lf 3408215)) (node (node (lf 2617548835) (lf 105565196386356) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 9150621011627589025888) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 8560145025396877279270) (lf 61030076604459) (lf 61030076604459)) (lf 954846689523597323))) (node (node (node (lf 95118293049477) (lf 918817891968155672) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 9150539923744552026166) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881943) (lf 7305658325498614562824) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 8486511185782886891584) (lf 8120606745) (lf 8120606745)) (node (lf 990912328639266970) (lf 7674638245168773726220) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)) (node (node (lf 18143888187405) (lf 8855301941074556616748) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430036163) (lf 9150666036628746534988) (lf 14430036163) (lf 14430036163)) (node (lf 129757943185572) (lf 7674728322658879438870) (lf 129757943185572) (lf 129757943185572)) (lf 3490145)) (node (node (lf 29140078338053) (lf 8855355988668131672116) (lf 29140078338053) (lf 29140078338053)) (node (lf 1958097) (lf 972852294557827080) (lf 1958097) (lf 1958097)) (node (lf 1941709) (lf 8191210149419573297200) (lf 1941709) (lf 1941709)) (lf 963869282075574283))))) (node (node (node (node (node (lf 155653) (lf 1080969471201902599) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 8486457135990288580660) (lf 12148056227) (lf 12148056227)) (node (lf 1958087) (lf 936825696562053132) (lf 1958087) (lf 1958087)) (node (lf 62129856897071) (lf 8560226103384309628990) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112160656171140) (lf 1080947480969412632) (lf 112160656171140) (lf 112160656171140)) (node (lf 7449468967) (lf 8855401025763917086774) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 7453250292487068925960) (lf 122609976533143) (lf 122609976533143)) (lf 1007723)) (node (node (lf 84023517546404981246148614) (lf 9150449837458353291292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819194011) (lf 1035933474525855808) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 7969903243938975268876) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 121506840682651) (lf 94565114118188) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120453701) (lf 9150548947436481200212) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273482311) (lf 7674755344256643710998) (lf 57731273482311) (lf 57731273482311)) (lf 3178857))) (node (node (node (lf 1597603) (lf 868363) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 119858847760436) (lf 15503646887) (lf 15503646887)) (node (lf 131956429430988) (lf 7453115184498247565320) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074417) (lf 8191327255104513048646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957257) (lf 8486484142194890063896) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 7674755336560062316552) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)) (node (node (lf 18143619768329) (lf 9150548916650155622428) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886466742) (lf 1080980466318344264) (lf 12886466742) (lf 12886466742)) (node (lf 123710025195735) (lf 8191048004439824875540) (lf 123710025195735) (lf 123710025195735)) (lf 3227975)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 57730333810761) (lf 9150666041026793046100) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 8191210140623480274976) (lf 131407143297191) (lf 131407143297191)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 9150359763266782461976) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342088) (lf 7822284278442500816950) (lf 127555161342088) (lf 127555161342088)) (node (lf 12544308436063486623812) (lf 8191020976244990836744) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 111830139851395718072385586)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 12885491776) (lf 12148162724) (lf 12148162724)) (node (lf 119311441764505) (lf 7010429357724455305228) (lf 119311441764505) (lf 119311441764505)) (lf 3162391)) (node (node (lf 119307817394327) (lf 7527082324569524437036) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033746499) (lf 15435874376) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 7453376399873705295892) (lf 123710025179297) (lf 123710025179297)) (lf 3178833)) (node (node (lf 87046201075363972785569808) (lf 100067638165556) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 119860459299010) (lf 1008926170412744794) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175145191) (lf 7674593222366639472676) (lf 16175145191) (lf 16175145191)) (lf 3375485))) (node (node (node (lf 106507) (lf 100065759117336) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 7896125297933001785398) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 7231844327605877866504) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 117108257235077) (lf 8486313007608072929308) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 8265105220901695832128) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844703002698) (lf 7305604284502109274124) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244321)) (node (node (lf 10537361555) (lf 8486322023603420708908) (lf 10537361555) (lf 10537361555)) (node (lf 14295867589) (lf 8486511192379956658252) (lf 14295867589) (lf 14295867589)) (node (lf 15504007331) (lf 7305631311597431685142) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 11476967587) (lf 1008905279020531764) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 131956428636256) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288167125515646877738) (lf 8560181054193896308774) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 774704900767711243)))) (node (node (node (node (lf 155659) (lf 963882476215304203) (lf 155659) (lf 155659)) (node (lf 1351813) (lf 8043744285419708792884) (lf 1351813) (lf 1351813)) (node (lf 53331750395977) (lf 972891876573773904) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 8560181070686570725444) (lf 16175194343) (lf 16175194343))) (node (node (lf 253969) (lf 8265060162915189489688) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 8486484158687564480566) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 7305793433487435923464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 892989)) (node (node (lf 118207768879251) (lf 981870486714122268) (lf 118207768879251) (lf 118207768879251)) (node (lf 11946770586) (lf 1116998268758081600) (lf 11946770586) (lf 11946770586)) (node (lf 14832804045) (lf 8560262104693537964044) (lf 14832804045) (lf 14832804045)) (lf 3326257)) (node (node (lf 720662262378037388) (lf 918828889097732140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852103) (lf 119860995244116) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 8781587010278994346006) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 6641530511643681980440) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 9150593965840568942644) (lf 11208532105) (lf 11208532105)) (node (lf 5704933395) (lf 8781280757807751200776) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919587504) (lf 8781695123058330501190) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 1008889886529028120) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 9150666024534118629430) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 8560226073697495678984) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 48929945346057) (lf 119857237147676) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356162593) (lf 1008923970718318664) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373654) (lf 7674566191972782178324) (lf 123160269373654) (lf 123160269373654)) (lf 3375433)) (node (node (lf 53328528793629) (lf 1116987273641803820) (lf 53328528793629) (lf 53328528793629)) (node (lf 99135754527527676485877828) (lf 9150566962934502342742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8781695141208057757862) (lf 7674737335355692335136) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 7527082313574408159256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 8855301946572114755638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237843) (lf 6051207670890045292552) (lf 121510599237843) (lf 121510599237843)) (lf 1859795)) (node (node (lf 46731190542357) (lf 8264916049926136627228) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8486421113790339317824) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 7674512144379207122956) (lf 136904298930389) (lf 136904298930389)) (lf 3326231)) (node (node (lf 119307280490633) (lf 8264952087519248678956) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235326147) (lf 1117024657037197384) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 7674755343157132083220) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 123708011454617) (lf 7896071253637961613364) (lf 123708011454617) (lf 123708011454617)) (node (lf 42336231399437) (lf 126458467762266) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 8560181053094384680996) (lf 16712016103) (lf 16712016103)) (lf 3473789))) (node (node (node (lf 1155085) (lf 7896071238244798824472) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8855355989767643299894) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 8560009900915381501960) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 117110136283269) (lf 819740898920677404) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421721) (lf 9150548936441364922432) (lf 3691421721) (lf 3691421721)) (node (lf 122610379350171) (lf 7305631306099873546252) (lf 122610379350171) (lf 122610379350171)) (lf 3195173)) (node (node (lf 119857237680274) (lf 100067101294636) (lf 119857237680274) (lf 119857237680274)) (node (lf 954875284410613892) (lf 123158993305676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906660517) (lf 7305649325995941199894) (lf 15906660517) (lf 15906660517)) (lf 3162463)) (node (node (lf 12013854883) (lf 1116991671688036404) (lf 12013854883) (lf 12013854883)) (node (lf 8707800064226900869260) (lf 9150666050922397696102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742765) (lf 8560289140584953397286) (lf 7315742765) (lf 7315742765)) (lf 1008892084880637963)))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8855401024664405458996) (lf 1368103) (lf 1368103)) (node (lf 12396644407632368042000) (lf 1071971068376105040) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856913457) (lf 8560226106682844512324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385055) (lf 8265096191712208519192) (lf 385055) (lf 385055)) (node (lf 11216124835161333661712) (lf 119858981978166) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 117657945956498) (lf 8265060165114212745244) (lf 117657945956498) (lf 117657945956498)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 7453160227091591118868) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 990879889489035404) (lf 954857686116761644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964745) (lf 123159530176596) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 7674566195271317061658) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211631))) (node (node (node (lf 2483134469) (lf 7895909108658213191704) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 126455917625396) (lf 15637733513) (lf 15637733513)) (node (lf 14295916739) (lf 6124985639985762959368) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 8781587038866296668234) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 9150620972045170425880) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 954868679756546112) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 8781695088973470040072) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)) (node (node (lf 1677893641) (lf 1116978477548781596) (lf 1677893641) (lf 1677893641)) (node (lf 11806208975238779502624) (lf 14362001480) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332689952801) (lf 7674593213570546450452) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 53328528777233) (lf 136350985551916) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8781541979780278698016) (lf 66528037642343) (lf 66528037642343)) (lf 3375481))) (node (node (node (lf 581639) (lf 8486313005409049673752) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 963870381587365942) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 7453160220494521352200) (lf 121510599237781) (lf 121510599237781)) (lf 991349)) (node (node (lf 86321931657363) (lf 9150359765465805717532) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 112163071557696) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 8781316788803793485836) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277083)) (node (node (lf 972861642219094152) (lf 9150395803058917769260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235375299) (lf 8855392030659290234956) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 8560226080294565445652) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490133)) (node (node (lf 123158188531868) (lf 864790091615698996) (lf 123158188531868) (lf 123158188531868)) (node (lf 12249124496039062568972) (lf 131956025983066) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712081641) (lf 8781587017975575740452) (lf 16712081641) (lf 16712081641)) (lf 702645106632753163))) (node (node (node (lf 42334217805837) (lf 8855301930079440338968) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8486457137089800208438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748167) (lf 7674584199774221926408) (lf 119311441748167) (lf 119311441748167)) (lf 1117028512710705334)) (node (node (lf 7822230218758660702340) (lf 8486322014807327686684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 8855419045659984740416) (lf 8120623129) (lf 8120623129)) (node (lf 999920078253867210) (lf 7674584201973245181964) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 33537319477275) (lf 7896071249239915102252) (lf 33537319477275) (lf 33537319477275)) (node (lf 12027736542807803314182) (lf 1080976068272013388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15637979301) (lf 8191210135125922136086) (lf 15637979301) (lf 15637979301)) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 8265060178308352278580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712331) (lf 16107044970) (lf 1712331) (lf 1712331)) (node (lf 1974509) (lf 8560181056392919564330) (lf 1974509) (lf 1974509)) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 14630469643) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8486484157588052852788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15101206733) (lf 5682227753418909384712) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 7969930297422576746566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 8265105198911463276568) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 9150593966940080570422) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 7969885227341442498568) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 1253401) (lf 9150539909450900865052) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1117004865827602504) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520478) (lf 7231817312605183361044) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3547567)) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 126458065109076) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 7674584212968361459744) (lf 128108608413863) (lf 128108608413863)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 131953475846196) (lf 15637815433) (lf 15637815433)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 8560289163674697580624) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 9150666008041444212760) (lf 10403111059) (lf 10403111059)) (node (lf 4094074901) (lf 1035933474257174592) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769369) (lf 6051198665889813790732) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 88520954929301) (lf 136349911810076) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953567392) (lf 14630469704) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457250336) (lf 7453367392674450538516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391821)) (node (node (lf 87046200935750735069642768) (lf 8043600170231632674868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175328519691862294538) (lf 9150666042126304673878) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1621357445551800392) (lf 8560226086891635212320) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3473785))) (node (node (node (lf 9740205143286557491204) (lf 819738699897421848) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 100062672257078) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217428) (lf 8781325793804024987656) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121147495)) (node (node (lf 117110136283283) (lf 810733699665920028) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 954868681233039424) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454570648) (lf 7453160222693544607756) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3490077)) (node (node (lf 10404098780955983101962) (lf 7822239236948668891180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11953832472922519257092) (lf 117661435084876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 8781623037976501747732) (lf 1892579) (lf 1892579)) (lf 3424599)) (node (node (lf 2885984291) (lf 918833285130944564) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 126458870415456) (lf 130306155323589) (lf 130306155323589)) (node (lf 58830516477995) (lf 7305793449980110340134) (lf 58830516477995) (lf 58830516477995)) (lf 963853888912556043))) (node (node (node (lf 112710479093893) (lf 954846689523990552) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 7674593206973476683784) (lf 135804250415303) (lf 135804250415303)) (lf 16712122600)) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120705049) (lf 1008911876761583680) (lf 8120705049) (lf 8120705049)) (node (lf 999919527894007962) (lf 7969786150348663422988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)) (node (node (lf 33537319477261) (lf 9150449846254446313516) (lf 33537319477261) (lf 33537319477261)) (node (lf 15503777987) (lf 131955086458956) (lf 15503777987) (lf 15503777987)) (node (lf 127558517031076) (lf 8560172038198548529174) (lf 127558517031076) (lf 127558517031076)) (lf 3514795)) (node (node (lf 1315075282931302404) (lf 9150503893848021368884) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1663175) (lf 666609718516678668) (lf 1663175) (lf 1663175)) (node (lf 1941677) (lf 8560262124484747264048) (lf 1941677) (lf 1941677)) (lf 12080021515))))) (node (node (node (node (node (lf 286725) (lf 123151745351687) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 8855392017465150701620) (lf 11611185285) (lf 11611185285)) (node (lf 1958111) (lf 909815093511405600) (lf 1958111) (lf 1958111)) (node (lf 1648379043718709294) (lf 7453376426261984362564) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 112161729912964) (lf 1116976278525247512) (lf 112161729912964) (lf 112161729912964)) (node (lf 7449600047) (lf 9150548930943806783542) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068439) (lf 7674611221371986198536) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 84023517546408279848181766) (lf 105563585773596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752142506) (lf 9150620994035402981440) (lf 12752142506) (lf 12752142506)) (node (lf 15101305045) (lf 7969930265536739541004) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 86322065875085) (lf 11543314476) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 117661971955796) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 7969930271034297679894) (lf 61029942616135) (lf 61029942616135)) (lf 3228009))) (node (node (node (lf 106663500726404) (lf 16643981319) (lf 106663500726404) (lf 106663500726404)) (node (lf 127005875298467) (lf 8486511179185817124916) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 7674476113383164837896) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 8560262136579375169606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 8855419023669752184856) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 1080963973644107830) (lf 1482931) (lf 1482931)) (node (lf 66526426882121) (lf 8560199052099731406856) (lf 66526426882121) (lf 66526426882121)) (lf 3227913)) (node (node (lf 2214797335) (lf 117658213859356) (lf 2214797335) (lf 2214797335)) (node (lf 1581121) (lf 1117009263874179144) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 8559982885914686996500) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 131955623329876) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 7305793446681575456800) (lf 135805189808295) (lf 135805189808295)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (node (lf 127555161325704) (lf 8043645207327418089526) (lf 127555161325704) (lf 127555161325704)) (node (lf 12544308436063486623764) (lf 8559955857719852957704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 774704902646890524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 7822338327135587500096) (lf 12148162708) (lf 12148162708)) (node (lf 136904298930391) (lf 7231790286609372577804) (lf 136904298930391) (lf 136904298930391)) (lf 3227927)) (node (node (lf 119307280507017) (lf 7822230229749414133804) (lf 119307280507017) (lf 119307280507017)) (node (lf 13356277955) (lf 131948912394312) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7674737328758622568468) (lf 123710025113761) (lf 123710025113761)) (lf 3211601)) (node (node (lf 106113677893785) (lf 864790089333997620) (lf 106113677893785) (lf 106113677893785)) (node (lf 1679437) (lf 8855446081551400173658) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 7969759141945038684196) (lf 16712016103) (lf 16712016103)) (lf 3391869))) (node (node (node (lf 221195) (lf 864774696171208728) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 8265060179407863906358) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575)) (node (node (lf 117110136316053) (lf 8855247889082935050268) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 8486466149786613104704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844703002650) (lf 7674539165976971395084) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277089)) (node (node (lf 120407060603027) (lf 819749697295401004) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 1008918473831350348) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638225093) (lf 7674566193072293806102) (lf 15638225093) (lf 15638225093)) (lf 3473755)) (node (node (lf 12013838499) (lf 1035926877187407924) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 136354475212896) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8560226090190170095654) (lf 1941613) (lf 1941613)) (lf 918820090991050763)))) (node (node (node (node (lf 286731) (lf 1008918473160097803) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 8265105214304626065460) (lf 12148121765) (lf 12148121765)) (node (lf 62127843418185) (lf 972891876976427088) (lf 62127843418185) (lf 62127843418185)) (node (lf 16108085478) (lf 8560199085085080240196) (lf 16108085478) (lf 16108085478))) (node (node (lf 385041) (lf 8855355973274968883224) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 981884781439172662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 7453367386077380771848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711434936395595836)) (node (node (lf 118209782161559) (lf 1008892084880998428) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465551409306) (lf 12885770304) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832803997) (lf 5682272796012252938260) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 990879889489084564) (lf 8855355984270085161004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874311) (lf 8486511196778003169364) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 8560262110191096102934) (lf 61029808136231) (lf 61029808136231)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 123157382692916) (lf 15637733541) (lf 15637733541)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 7969930299621600002122) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 8855446045267516456984) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8781587002582412951560) (lf 66526963769429) (lf 66526963769429)) (lf 3178765)) (node (node (lf 5972893719) (lf 9150593952646429409308) (lf 5972893719) (lf 5972893719)) (node (lf 4362575921) (lf 117654858416200) (lf 4362575921) (lf 4362575921)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3408201)) (node (node (lf 18143888220177) (lf 11543593004) (lf 18143888220177) (lf 18143888220177)) (node (lf 99135164195684672269221896) (lf 119861129461846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076843046387410583718) (lf 7969885240535582031904) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473779))) (node (node (node (lf 73735) (lf 7822230218754297856024) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 105565330604086) (lf 11611234467) (lf 11611234467)) (node (lf 119311307530437) (lf 6124994647185017716744) (lf 119311307530437) (lf 119311307530437)) (lf 1859763)) (node (node (lf 46732801155093) (lf 8486276978811053899804) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309031) (lf 918839884214009920) (lf 4228309031) (lf 4228309031)) (node (lf 123709622493337) (lf 7969660049559096819724) (lf 123709622493337) (lf 123709622493337)) (lf 3162395)) (node (node (lf 119307817394313) (lf 8486313016404165951532) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 16107044936) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 8560199058696801173524) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829)) (node (node (lf 105563922071704) (lf 8043645206227906461748) (lf 105563922071704) (lf 105563922071704)) (node (lf 44535388872717) (lf 1080983764853407834) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 7969930278730879074340) (lf 16712081641) (lf 16712081641)) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 8265006119719660945432) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 9150503894947532996662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 8781370829800298774536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 6641530511650192507012) (lf 7527091322972686172188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 117660629778496) (lf 8120623157) (lf 8120623157)) (node (lf 121510733373595) (lf 7674566187574735667212) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 1286173) (lf 864785691287486508) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1035940071595622476) (lf 1630279) (lf 1630279)) (node (lf 15235326117) (lf 7674584207470803320854) (lf 15235326117) (lf 15235326117)) (lf 3277151)) (node (node (lf 15235080355) (lf 12080185396) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132620) (lf 131956831289446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 8781650069469870669862) (lf 7584194637) (lf 7584194637)) (lf 10469212171)))) (node (node (node (node (lf 548899) (lf 1008923970718318603) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 9150548929844295155764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716465226405969936) (lf 1044953869060997208) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856716849) (lf 8560262135479863541828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961448981879765155846) (lf 8486457120597125791768) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12953460909) (lf 8486511180285328752694) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 8781532959386884407304) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 963870386017198226) (lf 9150503880653881835548) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074925) (lf 963882476215304264) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 7674521155976508391444) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 2214846491) (lf 8855392013067104190508) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 1035944469642133588) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 7969714100451206758426) (lf 128108608643239) (lf 128108608643239)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 8043483061248158040088) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 1080962874132480052) (lf 11879620745) (lf 11879620745)) (node (lf 14295916691) (lf 6493920521460625080328) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 8191327260602071187536) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 963875879145504832) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 5534689831825006821388) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 2214797321) (lf 10469851164) (lf 2214797321) (lf 2214797321)) (node (lf 106115691323553) (lf 1035947767908483144) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 8781397857995132813332) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 53330676293661) (lf 819754093060210740) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 8855473100950141190230) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 7674755349754201849888) (lf 62129454243913) (lf 62129454243913)) (lf 3408249))) (node (node (node (lf 1122313) (lf 8855247886883911794712) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 981884780365283382) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 7674521149379438624776) (lf 119311307415701) (lf 119311307415701)) (lf 958549)) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 7896161332227578953792) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008925627905638552) (lf 5903633720499123699724) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326235)) (node (node (lf 972865490711134344) (lf 98967589650476) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 8781587009179482718228) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3539285)) (node (node (lf 123158188531864) (lf 8855301945472603127860) (lf 123158188531864) (lf 123158188531864)) (node (lf 12249124497688531337228) (lf 136354072559706) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030211084363) (lf 7305766428382346068006) (lf 61030211084363) (lf 61030211084363)) (lf 774702701744422923))) (node (node (node (lf 80999653353768227677749252) (lf 9150449835259330035736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 954863183674900534) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748119) (lf 8560027915313891016712) (lf 119311441748119) (lf 119311441748119)) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 819740901202378780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362510361) (lf 9150566950839874437184) (lf 4362510361) (lf 4362510361)) (node (lf 999920078253867162) (lf 7969732107153134878732) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504451858438) (lf 1117004865827848268) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906414757) (lf 7305793441184017317910) (lf 15906414757) (lf 15906414757)) (lf 3440993)) (node (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 16643981418) (lf 1712327) (lf 1712327)) (node (lf 16175177933) (lf 8560262121186212380714) (lf 16175177933) (lf 16175177933)) (lf 98960878764043)))) (node (node (node (node (lf 1597573) (lf 15033171979) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 981883681927544884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948557) (lf 5903588682303826657288) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992432) (lf 8191291226307494019142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 8855401009271242670104) (lf 5435957261) (lf 5435957261)) (node (lf 131954281685164) (lf 123157516910646) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106603545) (lf 8191246156226359771144) (lf 48934106603545) (lf 48934106603545)) (lf 3482023)) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893667069982) (lf 13690830920) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312652513886238) (lf 7305604288900155785236) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3195205)) (node (node (lf 2080595991) (lf 119858310889516) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745221) (lf 1080980466318524500) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 7305658338692754096160) (lf 131407143526567) (lf 131407143526567)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 6641602569237720039448) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 136351522422836) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 7453151213295266594824) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 8781650092559614853200) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 105560230395968) (lf 3557072917) (lf 3557072917)) (node (lf 66526426767385) (lf 6124985642184786214924) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 84122774184073) (lf 6715425585324827770924) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953452704) (lf 123152416637000) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 7674728321559367811092) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440973)) (node (node (lf 87046201075363972919820312) (lf 8264961099116549947444) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14698520779) (lf 131955757547606) (lf 14698520779) (lf 14698520779)) (node (lf 1621361843598311496) (lf 8781587015776552484896) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3506553))) (node (node (node (lf 9740205143287027277830) (lf 8486322012608304431128) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538393350157) (lf 1080963973643829302) (lf 33538393350157) (lf 33538393350157)) (node (lf 972894631594852500) (lf 5903651732698609958920) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147479)) (node (node (lf 86321931657349) (lf 7527082315773431414812) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 8855392024062220468288) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454554264) (lf 7674521151578461880332) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3522845)) (node (node (lf 85232590831888008332066826) (lf 7896026213243641315372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 8265123241897275113548) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 8560289130689348747284) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 3422855203) (lf 954862082686779444) (lf 3422855203) (lf 3422855203)) (node (lf 114912724033677) (lf 1117015860944126048) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261609034) (lf 7674728331454972461094) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 981868287690473483))) (node (node (node (lf 112711552835717) (lf 963853888912949272) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 8265105215404137693238) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 8560036922513145774088) (lf 119311441649815) (lf 119311441649815)) (lf 16712122584)) (node (node (lf 47832447000599) (lf 7896071240443822080028) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405189058732671000) (lf 8855446067257749012544) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 15101305051) (lf 7453376395475658784780) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 10478020865789331144716) (lf 105564659515436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023044291) (lf 136353133035596) (lf 127008023044291) (lf 127008023044291)) (node (lf 129757540286628) (lf 7674737329858134196246) (lf 129757540286628) (lf 129757540286628)) (lf 3359079)) (node (node (lf 1315079680977813508) (lf 112162266251316) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1827019) (lf 666609718919331852) (lf 1827019) (lf 1827019)) (node (lf 15906480301) (lf 8191246185913173721150) (lf 15906480301) (lf 15906480301)) (lf 12214255627))))) (node (node (node (node (node (lf 548869) (lf 123151745351691) (lf 548869) (lf 548869)) (node (lf 1417381) (lf 9150539922645040398388) (lf 1417381) (lf 1417381)) (node (lf 1071978771065159878) (lf 936836691275677728) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1648379043718676526) (lf 7674737355146901635140) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 112161730035853) (lf 10201137176) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 8560054936911655288840) (lf 135804116066455) (lf 135804116066455)) (lf 1007677)) (node (node (lf 84023517546408279781031942) (lf 954848888547246108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752142490) (lf 126456722931776) (lf 12752142490) (lf 12752142490)) (node (lf 15101305037) (lf 8191291194421656813580) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 88521223348365) (lf 7822338316140471222316) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 981901274113589332) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 8191291199919214952470) (lf 61029942616103) (lf 61029942616103)) (lf 3309929))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 126456052375714) (lf 1008905279691817012) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839167571) (lf 7969624018563054534664) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 8560289158177139441734) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436088337) (lf 9150566928849641881624) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1116992771199942710) (lf 12148170915) (lf 12148170915)) (node (lf 48934106505241) (lf 7969930263337716285448) (lf 48934106505241) (lf 48934106505241)) (lf 3260681)) (node (node (lf 48930482233367) (lf 8486484144393913319452) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592305) (lf 14227767368) (lf 4362592305) (lf 4362592305)) (node (lf 15101321431) (lf 7231844334202947633172) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 136353669906516) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 7674728328156437577760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 7084360455804573614104) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 5682272789415183171592) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023635)) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 7896125303430559924288) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509721) (lf 7305577262904345001996) (lf 123709622509721) (lf 123709622509721)) (lf 3277079)) (node (node (lf 88520954912905) (lf 7896017206044386557996) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624713411) (lf 136347495776328) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 8191246162823429537812) (lf 123709890961617) (lf 123709890961617)) (lf 3244369)) (node (node (lf 123705863938201) (lf 7527136372163099492404) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 123159932829786) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908967) (lf 7969786163542802956324) (lf 1908967) (lf 1908967)) (lf 3416479))) (node (node (node (lf 352267) (lf 7527136356769936703512) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 8486421108292781178934) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 7674566185375712411656) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 963875880487796800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844702937114) (lf 7969687071156861091852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293473)) (node (node (lf 14698127515) (lf 8855256905078282829868) (lf 14698127515) (lf 14698127515)) (node (lf 13758931077) (lf 8855446073854818779212) (lf 13758931077) (lf 13758931077)) (node (lf 15638225061) (lf 7969714098252183502870) (lf 15638225061) (lf 15638225061)) (lf 3490139)) (node (node (lf 15235063971) (lf 98963160629300) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132676) (lf 1080990361923174502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194667) (lf 8781587019075087368230) (lf 7584194667) (lf 7584194667)) (lf 963856087935844363)))) (node (node (node (node (lf 548875) (lf 13690830859) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 8486466143189543338036) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192781) (lf 1044949470611832912) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 7969930296323065118788) (lf 1974385) (lf 1974385))) (node (node (lf 385035) (lf 9150503878454858579992) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 8855419040162426601526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 7674728314962298044424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1941725)) (node (node (lf 118209782145171) (lf 1116978477548503068) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 9150666030031676768320) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 5903633724897170210836) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 990879889489084556) (lf 9150503889449974857772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453641) (lf 8855446078252865290324) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 7231844337501482516506) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 702645109585575960) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8855473082258443518004) (lf 11879637129) (lf 11879637129)) (node (lf 14430150867) (lf 5682263782215928414216) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 8191291228506517274698) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812111379) (lf 9150593950447406153752) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 8560262102494514708488) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575905) (lf 1080981565829988424) (lf 4362575905) (lf 4362575905)) (node (lf 53332690018385) (lf 8191075026037589147668) (lf 53332690018385) (lf 53332690018385)) (lf 3457353)) (node (node (lf 35736342732825) (lf 9150666019036560490540) (lf 35736342732825) (lf 35736342732825)) (node (lf 99135754527523827993837576) (lf 8855446079352376918102) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 8191246169420499304480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506547))) (node (node (node (lf 188423) (lf 7896017195049270280216) (lf 188423) (lf 188423)) (node (lf 11544125602) (lf 918834384642572342) (lf 11544125602) (lf 11544125602)) (node (lf 117112149942421) (lf 7231799291609604079624) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 46732801187861) (lf 774704904928591900) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 8855355995265201438784) (lf 4228309015) (lf 4228309015)) (node (lf 136903762026649) (lf 8191020978444014092300) (lf 136903762026649) (lf 136903762026649)) (lf 3195163)) (node (node (lf 720660063086346376) (lf 810742498040643628) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 16643981384) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764448) (lf 7969930269934786052116) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597)) (node (node (lf 123156108116120) (lf 8265006135112823734324) (lf 123156108116120) (lf 123156108116120)) (node (lf 12249124497688531386436) (lf 1117012562409242714) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974505) (lf 8191291207615796346916) (lf 1974505) (lf 1974505)) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 8486367048604578218008) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 112162400469046) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 6125057697579801018376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 7822122132367603810436) (lf 7822239228152575868956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 8486484164185122619456) (lf 4362526745) (lf 4362526745)) (node (lf 122610245066907) (lf 7969714092754625363980) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 18143888236565) (lf 7527136367765052981292) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 8855473095452583051340) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709701) (lf 7674593214670058078230) (lf 15906709701) (lf 15906709701)) (lf 3318163)) (node (node (lf 12013887651) (lf 7896125296833490157620) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 136354877866086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 7969786166841337839658) (lf 7584194605) (lf 7584194605)) (lf 963864884028997643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 117659824472116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078755344) (lf 5460866824533992112136) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722695761) (lf 8781695121958818873412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 9150539907251877609496) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 1008906379203444790) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348821) (lf 7453376393276635529224) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 117659959230615) (lf 112160655638556) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074909) (lf 112157300195400) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034719) (lf 8191029990041315360788) (lf 53332690034719) (lf 53332690034719)) (lf 3350935)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 8855473099850629562452) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 8781587012478017601562) (lf 131407277777063) (lf 131407277777063)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 8486204919017992585240) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 12080463924) (lf 15637815461) (lf 15637815461)) (node (lf 14698602707) (lf 7010429355525432049672) (lf 14698602707) (lf 14698602707)) (node (lf 1007735) (lf 8560262142076933308496) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 1116976278525526040) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 981890277923422272) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769417) (lf 5682263784414951669772) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 5972959257) (lf 9150666010240467468316) (lf 5972959257) (lf 5972959257)) (node (lf 106115624206496) (lf 1080983764853276744) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 7674611227969055965204) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342667)) (node (node (lf 53330676293657) (lf 7527091336166825705524) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175256454401242972170) (lf 126458199326806) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66527500755017) (lf 7969930276531855818784) (lf 66527500755017) (lf 66527500755017)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 9150395792063801491480) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1008906378532159542) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 7969669054559328321544) (lf 121510330671253) (lf 121510330671253)) (lf 958517)) (node (node (lf 117108257235091) (lf 6715425576528734748700) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 8265096213702441074752) (lf 100617327796375) (lf 100617327796375)) (node (lf 9150593986187843240088) (lf 7231799293808627335180) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3440925)) (node (node (lf 972865490711117960) (lf 819749695013699628) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734143692867) (lf 8855401037858544992332) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 8191327227616722354196) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 1335331) (lf 9150449850652492824628) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 8855473106447699329120) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 8191210143922015158310) (lf 61030076801099) (lf 61030076801099)) (lf 918817891967762443))) (node (node (node (lf 81000833945388945089052676) (lf 105563317338136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8855392018564662329398) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881991) (lf 7231871349203642138632) (lf 122610110881991) (lf 122610110881991)) (lf 8121032793)) (node (node (lf 7822230220957885309060) (lf 8855256896282189807644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705077) (lf 119859653066816) (lf 8120705077) (lf 8120705077)) (node (lf 999920078253801626) (lf 7969759128750899150860) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247)) (node (node (lf 33537051025421) (lf 864785693569187884) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504384708614) (lf 13691076684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129757943185604) (lf 7453367393773962166294) (lf 129757943185604) (lf 129757943185604)) (lf 3473761)) (node (node (lf 29140078338083) (lf 918833287144243252) (lf 29140078338083) (lf 29140078338083)) (node (lf 1827025) (lf 136355548954736) (lf 1827025) (lf 1827025)) (node (lf 16175177901) (lf 8781650071668893925418) (lf 16175177901) (lf 16175177901)) (lf 954862082686615563)))) (node (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 8855419039062914973748) (lf 12282290339) (lf 12282290339)) (node (lf 16175079633) (lf 6124949611188743929864) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 8560226107782356140102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731785) (lf 9150548914451132366872) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1035927976967716918) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 13745439023113) (lf 8043744272225569259548) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 963886874261880904) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312652513853470) (lf 7674539170375017906196) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3162439)) (node (node (lf 4228112411) (lf 1008900881645305900) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 1117009263874359380) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 7674593220167616217120) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 774702703623634968) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 864791188845625398) (lf 127555161342116) (lf 127555161342116)) (node (lf 14698569875) (lf 7674512142180183867400) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 8781695128555888640080) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1080969471201968192) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 6272559594774731063308) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 119307280507029) (lf 7084360466799689891884) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 1117015860944044104) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 7969876226739257507860) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457357)) (node (node (lf 87046201075363972919820304) (lf 8486322028001467220020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410282221763) (lf 136353804124246) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860044872) (lf 8560262115688654241824) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 819738702179123224) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 1116992771199664182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990909030104334484) (lf 7674539163777948139528) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147447)) (node (node (lf 99516339658901) (lf 7822230220953321111580) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 9150539929242110165056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 7969669056758351577100) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 10404368998033204142090) (lf 8043600165833586163756) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13758931139) (lf 9150566957436944203852) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 7305604289999667413014) (lf 1859747) (lf 1859747)) (lf 3359067)) (node (node (lf 2886000675) (lf 963869282075738164) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301325) (lf 15033253984) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261609002) (lf 7674737338654227218470) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1008889885857349639))) (node (node (node (lf 112711552966797) (lf 1008889885857742872) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 8486466144289054965814) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415255) (lf 8781397851398063046664) (lf 135804250415255) (lf 135804250415255)) (lf 136905708339416)) (node (node (lf 84022336846697872777953286) (lf 8486367050803601473564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259563) (lf 9150593972437638709312) (lf 12819259563) (lf 12819259563)) (node (lf 14832853205) (lf 7674737324360576057356) (lf 14832853205) (lf 14832853205)) (lf 3309867)) (node (node (lf 10478020867438799912972) (lf 918828887084433452) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15503909063) (lf 8265105231896812109908) (lf 15503909063) (lf 15503909063)) (node (lf 129757942939812) (lf 8191246163922941165590) (lf 129757942939812) (lf 129757942939812)) (lf 3424615)) (node (node (lf 1351843) (lf 7896161325630509187124) (lf 1351843) (lf 1351843)) (node (lf 1958091) (lf 891789700288266252) (lf 1958091) (lf 1958091)) (node (lf 1957999) (lf 8560181067388035842110) (lf 1957999) (lf 1957999)) (lf 105557948629003))))))
set_option maxRecDepth 524288 in
private def p28328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1940b0437380a60dca03ac06300e90ee603483b886e3014c1b8437780a60dda1bac05306e9057e032815e8433014410c421d80a2087210bc051042d086e028821a820f013c0834101809e0402081c04f02050416027810481ff013c07f43b780d20eda03bc06300ed1e162078e48857f195c15f44498caa1122223c655088d111632a8444877701a41dd44e98d0a13a2221c65508851dfe3dc877e8eb71ee43ad477b8f8e1eba39dc7c70e75005e3d880168e671ec43c246c18f621b0238dc7bf0e651c3e38d870e8dbb1c6c36e47798ef61de23b3c77b0ecd1d763bd875c8ea71dec3a947418ef61d02398c77b0e611b6e3bd86da8f231e943c847818f4a1e0239fc7a50e7d1cbe3d2872e8d2f1f4434b478b8fa21e2a3bec7d10ef91c5e38b879a8f131c5c3c447498e2e1d223b7c76f0f311e1e3b787868edb1e5c3b647118f2e1c42372c7970dc91c763e0871c8dd71f04375468d8f9e1a323e2c7cd0d191ebe3e2868c8f5b1f2c34646438f5e190a3d4c7ad0c851a5e3d48642802f1a5c00b4f15813e013478a4ed380a23b4a775c0b1009e3baa272c68509c93ad63348eb49e7f00f43b54f3d8bf21a4278acf1500ad3cee09d8ede8e031e943804f398282044279bc54303a11c4e77a87128e2b1dbc38a4ef781423bda364c2d10d911cde38b87368d9b1efc36646b98212031204ac6b901293cd6030801902253cce38f86a09e233c440e04ee39dc60252769c27d1da53cc65e5836f16751cd63e087348d67013404a86b30f7e1a8402c80051da93cbe02180829e5b050c0894ef3812a3bcc0804f2b897e0daa794c04d000e0162793c2d30d913c963008b489e4301341a18f209e470134790c38f06e53c7e3a184148d7b1af404a4f1d812a1acc3df86a100b13c6e1a385768d33013434c4f1382463c4a78cc0950d661efc381833105213b5676a82169def04a436447ab8f8e1eac3214ef1809a3bc202ec04d00b93bc601680569dbb0cac14846f58a661062364c04d0d921dbc37a82150022001476e46c9809a1aa43648ef69dc73bc410d4ee1812a3b840e04695802e025477186948dff1dbc37f4f1788f2044a394c7170e511ad635a80949e2b3c240dc44e5885a1454272424980ce0922789c04d013e065c0dc80ff1e233bd43714f0f8d1a1ed43e387c48d3f1a7c3a947618f8e1d823dbc7b90f6d1aee35d80948e9b1f1c3a64f0d8b52100c2d64f0b807201823e1c7c30d191be63df86f88de31ec43784f098dc61a963d886a49e0f013c04a8ef3020d1c162a581d48df71bec382828e8d5f1f043574f059d9a0a3a730c6430d1a39843d447c98f921a32781c7c10df53c0601b80609df7014476a8efa9de33bc43784eef83920cf2391c5cf0c551bb61ee86b78086021234dc20704dd1a4e37686f50d261a6c35087271ddd1a6604a86b30d6e1a4c34c86a10e463bbe77780589dff1ec43914efd8dea1dbc3934efb83be085a77cc34308d60dda0a3c039028d1b1602780a10252025435986b70d261a6435086c51def015c00180fe851b01d414686af0e0b1f043824ef58f621b12779c6c51de31ec435b47098d361c22777c00706e53b260c38ec89ddb048442c46c38f7e1b0a768c057012a3b4435046d38f2e1b4a76dcedb0dd93bae0ce80fe9dd31efc37646cf8f821b3a773c0ff0d8a1a64772c6b701291c7e3df871e9dc71f0435a4ee19da21b7a76fc0b302211b1e36387970de53b7607f80570d863b6e3df86a08d7f1b843e086be9db31a6c37a478d8f8e1e3276bc0a703713b5637a80950d361aea769c1df04293b463df86b29d9f0a34766c7031d971a4c35980949d9300fc0404ec78ba219ea3d1c61d0d3b1a743d14ec5807a0182761c40907cd3b0610482c29d7f0a6c75ec62b1d770fe43184eb9896e10442dc8e869d6f142c22c4eb5898219f2759c1eb03da194234fc69f0f793ac608682e29d5f196c2db86789d5b19841b7846c9d570a8c1624ea18d1a14ec75087c49d5319ac33e41e783ce0092753c669099219f206fc0df1d4b0a941624ea38e9a3a863e387729d3f10bc2618e9d8a1a038422d4e9b854a03941624e998a021a4274bc6d70e9f1ee43a745c98b923a56333867a9d271d2c3afc7d10ebd3a460e485549d1f11b4746c74b0eaf1f443ab4e8b860e0c24158824e8e1b1ee4386446f8cca128c07e846e9d13142c2fc836307cd3a1e33c85371d0b1edc3dc87749d07195424c842708853a0600c802106d507960f281e3061539fe1858e7d83c6093a73dc0b301d936b673d8dad071a36da73dc3a3072236aa73cce79194e0e3464d4e799cee32ac1c88c989cef0e8c1c58c9e828f051c0304e758e4a39ce3cb86c69ce30a9416141e783ca079c3284e6f8cd214aa736c4050c5139ae322864b091939a60a081ce8ed7053403044918f7e1daa245c4910c8e122a733c2090afd08461fa848a8407084410180249ccb143c3484e638d0a0ed42f484e30d1a1d7c730c7d10f85397e34285e9076a178272ec68d0e021e943e54e5b8bfa396628386909caf1a141da84e89cab168c7264e53818605aa728c433086a0092727c5ef05161882726c1e9044d392e3428515085a138a724c5ed079d391e72384a1094a2ae2723cab5096e2b8a529ce4714a612dc53e4e478942129452b46798ca619e2722c40d08222da2721c36f0755) (q (ReplayFast.packedGroup 6 0x401e3389006a127004c1bb509199460f2c6124da59b4a0e3c6d3508fa11e0e941d38e24a11f386c1d48e1ea11b0e1c6474f278ab615e26c8c64b0c8a123a398c7310f7916be1408f268b5716bc32285aa99c7338c6c8817519d5338e0bc816f19c53ebe217850b1f5d422e2fe807f07e130c660e8c31182e05c46174c1da11630740ba8c5ca11705e40b78c1a9ee300540028f70a11317cc2bb5087884e3ab2658c38f071a32c2842c6690cf5420e0668448a103109c221507f825a312283ec1251859390662481211861343e09a81330252343a363c21d0d8e041a6f6cc55023a30fa6f5ce411bd637842c28dec9c83390471385871c5139062c5858d1c8141ee335867aa0f3140c0b3818ca0ef048c0978d14a0eb140c34841fd83b21c8439386eb1db21e1c0fe821905da16f2195c19906551b2609486c88d271a4c10b50738c96193c0f9507188fa0514089506f8a06064a836c1d920d70a0c10b47b98f721d1a416c839105a0bdc4155069864e0a42833c0811cca0212832c4e102c1418e02781a50d75418621c83530ca104ee09d8112a0bf14041de8f62a0bb0da4022857ca0b70bdc50947658f221d92820c0730632410282cc65b0cf1415e2f883cea0ab10bc829c6710ca141462848550a09f10dc27983fb0925412618c9048a09b1a3c825c18f031a00fc0424fc18af215dc0248fc0a09317c403990478f5a1cfc1ea50458ce212223e3c2a901b60b1a3c2c7c70f09410e30085590bb941060bf8e97088d40fe0218088a07b0a1c30e503b899e19f281cc77b206f18ec22250358196405a819c50b1e7940c633185591cc1375e206861a99af375c66e83c719ad375e1e483cb1af135ce6b982d11bad1f2e20787caa05f3fc429c502d89aa19f2815c4c51f7140a614d902783960cf2812c6430ea6110a811c3b51c950b0e32682c2a043141425f8fa2a03f1a3436e817ca03b0ed4271501b895e40662148444a02f109c24e8444a02b1c3c3aa50138f5a1a7430d47a38f461eb27c1cf830bbd40463d6869d0c3d403e11a833ca01b071419d500b8d3e1112672c17902de33927c5cf8b0f9140267dd844299df05d46775007821a10bc802c48d0802123a801c1ef03e21942800c7610ee614e27ffc06704ea1aea7fec3430b1a0dda7fdc281034e3b927c9c4371f253fe61e483c719893fde34e87ba825733340958cb49edf0e3c7b783749a6b09dc13d8d348df7176437d4ff5808a03ca7f9c19d0162056a7f8c7790f893bce0278ef29fdf09540ef82489fdb1584125c66f0ca1076e13a81db04a6092a7f5c58506e53fa630a82909fcf02ec08c46d9863201cc1ea86d902f909a613480849fcb0c8415583049fc7143c03f81929fc313443404fdf839614147e44fdd87ee15527edc1cb1fa53f662848fca9faf109c24b84449fab07147e9c29506793f46282845881ef19ac7bd40f181ee00640784fcf8c9615da7e6c43108b13f2e2fd86909f9315547e3c3f70a9d3f162f986309f871eb434e86209f830d1c1b54fbf8b9a1a027dec64d0af93eee3a987c49f7319a433e4fb789fe10c422d4fb58e9a110a7d9c43108bd3ec610682c89f5f0d8c22f45e18bd61f0c3c585e09f5b043433884929f5719c41704fa9885e11727d3c7ad0f22178a7d2c64b0af215dc024834906d53e8e217845a9f430a8c1634f9f86c615f27cec671021a0b827cdc4fd0d213e660e4833a9f2f1dcc29b4f958ce20434261848c9f27059c27a4f918abe00927c7c06500d23dd42148f8d8ec63e2e3a784448e8b0a6c19e471d8e3a1d127c4c20d1ce13e1e2808f3c9f0b039c22f4f618abe3d827c1c78b0f853e0621884f29eff17cc3484f7d819e05f27bdc5cd0cf53c3e78786789ef31cfc3b2478f8f6e1e3a7bbc29506713dd621484e88db31cfc36c4f4180a21c9c77f8ed91dca003410b47a980d23b2a0dcc7810f5101d60dc8f4100e933e60518097014233e27b9c343072a3dc61b98f6f9e6601627b6c04f08d63be473a81068d5b1b0c356432b84f20cac18e4f6b84f20cac35d871506393da628481929ecf00dc0414f6581763ce27b1c529086e13ca277c4ef1ca5188e14e862304813d862ae80249ebf10dc27e852309e53d761d18f5b8cee16fa37dc25303b61bea7acc5650ca13d5e2868690869f0d3c1a686509eab1f3c1b54f53885e11627a8c1d91de23b6c10a4f4f8c8a19ea76aced504313d362878f3c9e971aac3a484189e930c9478a4f478a161a427a2c6a30dd607ea077c0ef01ee02dc1614f43816604627a0c6af0dc13c7e00c80609dc7085c00a83729dbb0b2c10d4ed59dfa0dd2769c2d11dd61b1c10d41bb9e1206ea73cc2d11dd5189e313869087bf06241ef80829cef0d141b54e4988d6041a3e8cecb1e3d1ee635280588dfb1ee437e46fb84ea1bec125402b80563c523e7c34b06921942135c26b0d211f361f286908f971f143bc85368f8f1d043e247c188520d6422147bf807601823dcc6f11da50b96089867105bd0b7616e864905c91ec677e8372851b018c14647af80a23b523d2c0511dc51a4e02986928f3709e476e47998b6239e23cbc3a51ced0166026805880af013402b405b809a016a2f0c6830bc1178e34185e28bbf1a0c2ef45dd8d061772273c68509cd138e34284e282b701940ad421580a20852125c06704950576032815c82c3) (ReplayFast.packedGroup 6 0x255a8dec0cb10b146ee1ff8628a333141c8cc517f8be645fa8dcc7870e4d46de32082bea2fb1d3c8be8448a36b0aac7f283210cd646ce85a82dea3631df43d951af8f761e042c746978542198c34b51ad8cb626fa8d5c57f0af20d9c7c851a9896e27728d3c5cf0c6146960db8ff0a34707d42bc51a1899219a433f50858b9a4212804c6552011467e066882ea33b3f941909194a23f447c15f519b8ce204342465199884215328cbc4210c51465685a90cca32706d40d78850a3231c3415f518f85da29ea316c5ff0c59463617b8ac4a317072c2a751898c9219ea3f8c5030fe1461e1768aa8a30b08a4317518385da25628c0c2f712f945fe1f983ff21e7173c314493f8bd617a44a1482380e60f4a1e0c319062624fa0f7d177101e208485a81671046063c1e0802509ea064474581ef0c8e03cc09d81c521e525c6187831512e145f624a8680a2f70aac1908306a2f319bc8665177803e093a8bac0730f8a45ce3a083d2a2e3173c2bb515d86d615f2899c0410105290e5218a0722ba2b7a521ca43226545be1748a9aa2db0a5c34d516b8cba2bb28b4c2e914d9459e2ad85c30af1459621f816909e923b617688eca2c70c8419c4fbb9f7611228b0c40b1fe1457e33685a69fdb0aac7f6515d85d229e2548c2e91521456e57b8e4b15d945660678f8ea08b4114245515787e615328aac2f910d9454e728845908b60d1c8a8c0d90049453e7c9878f2251453633c914b8cba197c543514990b20bcc4e1514787e60fc28a2c0d70d713a1629c8e850cf122de45b8b0a9f0b142c1b28f84891319a475383fb1d521224245843b02213e5e3b08f96a2874164519486985ee0be44344a4385ee0bb4521514185f20bdc43b513f85f20bdc439513d85ee2bda522c2ed148944ee58982f5117d44e614a8272916f0bd445b51378872009289ac2070af944ce4e482f11371447688e89ce93770bc44dd463f8cda122231ac669091118ce31f86330c6a178c3b284e88c7f1f0c7d3875f0c7d3c6e1a98f1a83c707c40f18578a263131c244512f85ee2b0a896c4ad09622d02895c2f7161944a62d99058a24f16e433c512585c2448e05d816aa2430bdc56c511f8c82111288ec2f11379446e3bc853ea2330c5c1878902a22f239c18989d6a22b441422251138e9e0aec22251098b8a156c88451118ba2081c2bf50998b8a4262887c4111fe13ee62228bb9092a3ee2886c78d0f3e186a885c295040e09ca884c6670b4d41867dc84c920c1441e18b830f1209441606780cd107541861a880210cd2124c83082ab02212c7e25084b7163d440e01282b30f3310ec32847978f321e5a749c4291eea3a4c22151018c920c1a3e8c0a90fa12b6e17b8ada8ee31d7c3b850ff854240c287ec601173543ee1b7858ea1f3078c2be50f78cf2197450b50e18bce438287acbf308222d22573c2f715cd43ce1718322a1e323a418989d8841f083c2be50ef8ca6195450350ed85ee2b5a875c2f715f543a61768a969f4f1a0c7d350e7892a19fa872c1b51fe1438e25584ad168d43862088fc2a1bf06dc41550dd819e06d469650db816a03d286cc1b5161d435e25584ad092e2cc24e0c9d513820bc451c50d58cbe270a869c2f11385434625584ad13d5433e3418a36a14b109c818428d936a0bc44f541bb813e06ea04dc09b051941a613c90689fd302a47f44ffb80a23fea36cc5f10db13dbe0518f6ea00f130c8034f6d834a3db277bc2771ded423e204908ea14702bc851508d872a4232832c1a120c91bd605386f48f3702943cd4521834e148277cc0531df1178627f85e0a11700c485250438a1e422a7c9c5e72085208e2818f9287bf00fc1ef4821810a203e00d824e8fe71634349463f8c7e13a23f8c1670e0313d4327830a84c3021400e803f1f660f0a12fc25f04c217cc41042618ff6097c2f98657101e1fcc2fd86830bca1fc43d6806900c6019c380873f0f2209841e985e303ea0d542ab85590af6171c40f47f3862a17ec2f987f084bf1fec411880f0bca097c2fd87f29cbb072482845e182ce42ea12fc6830cae01a403383150bc201a403180671cba097c30a87ad0e7e0f42407c5f9101d433615582dea08b411479d45cb8b963a527b8cf7104311a4e7b88692a19704a402d50c983b208526cac04501e92e764c985ef173933be18b831912a5339e6738cef1b29431e282845aa18b198432e8beea18719c43378380a11f0e3c2d74f259e4a2d0a3ccd08f0f31430618582631cfd425684a89c505f2219284ac2f705f621223cbd08f19561e5c657508fa12a423a85fc1d90502085285ec4fd217710c427a45638ac6009285cc86310b20bb445f50b786820f1c1db50b583d2093a859c135013e015a1adc03507320d6a858c1e1044d42be0218080893b127425184a9172141ae2c6906aa15b142c22f50ab8852110a7dac7b508523ed27f8cff10a7d13c6278816a8a8f151c34846ff84921bfc7ff4075813201d2673c17902de339a854c4cd0399429e0d2846b020116be2d7839b0742387a2d7ce07074e382a0d1c1a30b5d42960bc809900ed0b9e33882e6a14700c40ba80d0a14315dc84fc64b08bd318e6318c670706319284ec38318a942361c6908c8377048c0dd8056a13719b424950998ab615da34fc69f0cf11cc639883aaa12f193c3248492a12b0e4c1c783951c6d))) (q (q (ReplayFast.packedGroup 6 0x3e465ef89a50bd60c543418bc70cae0d445f18f4d16d61eb41da87911f262f6c17b8b0105da45e454e4e538a1a192c2af855d22a2117a5a2c36906c2143421784c11f4603647c88669004a0ac43284633a2f63f940ac82470c6526862f385eb13412a0621784c108b1291e8b782ed05ee291a1a8c50d1efd09861fe82b522fe14342f083fb150209845a292131e9a0f0c1f98023003a0d441a9834722a6117c8ee84cf1e8626c44ce899b238a264428a840f1b0d2d1613085e1136633745a291cc99bb46044d948ab85da259a130ca810bc20fec13086830cae45fc1d983150bd6394c8bf8261150233742f583150bc21a0c32b83b30f5a1a343e187910e1e1d7c4558e4b1fd922ae2f083fb0a1a45fc1d990371f2622ac1e1802106a20d1c22f80e10222418417590b8a0c32a1c84d8aa2915717e41b188ab0afa15dc0fa906105420afc17680c71f5e2efa830c5c7154540de5568bf7177a0bcc74f88bc9fdb2f547dcc2ed152533762f583150bc20fec341865707663374729d21307fe44243d687c30f221d7c7298f931796392c5db4e5397a6392c5de4cdd968a17ac18a850d0d06195c1d986910bf20f0c1a883531fda47c43d687c30f221d7c8ad82f717ee3e4c5f74a81934a45fc2f0826115022d14341865707660c542f587ad0f2233742e58be31f262f6a66ecbe516e70bb454e4b459fca2d148e383c29157192c4554b4586c617e487c8fe49503269458083b30d060c5432b85eb0f5a1e445f18f9307f62a045ed83ff22112a0617b8be493170aac8ca47f1899e48321ebc68517a109863f8920904c20d5432b917f07660f5c42f903f07e6262c5ef43d784c217e41eb869089131a148e742618fe24824130865722fe0ecc5ef848910be2e845f98a81135a24d45fa8b77019e2cf439e873f0e9e1eb47eb863b1f712cf6207807307a12a069048657076612b44d6893516ee033c207807307a21cf439f874f206e1eb24d4c40b168912267c38488901f0a2c30f46d9881a2cf2244d17f0fe2098431a8bdf24121b645d08bf517a2195c1d9868508521f24540874f09123a9c24a91148db30fec90483b31352394c36c47f184c2203c0f7c5030fe20ef40f7480fa2fe195c1d983fb17be203c7a683c310be2f444d68bf5062a41845404b4797e217bc4d546358c6a2fca407d17f17be2fcc8958b730a1e203c5a34b738786008c1278fe5230d2d1e1d9921507f618d44d4c65705da0be45e88aa911723eb4540480f86a23cf41e146d98c96193c1a88e7f078617e42be43f188222d1a1ecc66f233909861f8917f07b2178427f843109ea05645ef826106aa0d8c5fa8b77135a24d487a920b0db109868bf83d90bc213fc21883f117be459422c880f07f609845fa8b7717e626b449a84c1099e103c03981131772108c6838cdd08d633fa407c3d909fe3cf21f8d17f07b2178490484ff22ca195c1d983f117be217c4078355207e108c4c5cbf316ee26b449a90f50f0a01cc601487188164122407c3d90bc213fc8b2880e90bf262c5b985f11351203e27f843108be0bdc17682f9242e03b4438885f101e3f9290bc45908be05245548b0d23670c8419d43f1877e0fc231ac5ef13590fc627f843106c6116422f82f705da0be41f880e311710fc6076813f15522c340128321043e0b721ecd17f07b20fc41b1834707850fc61fd83b317be0fc41e1835117a2195c31a898b2366485618a89ac931717b42f7898aa3671a148d946358cae2dcc4d48bf1062a17c431a8a8087e32f7c1f88bd0a42710bc31a43f187e22fcc4d685ef062a1a141fd8657076646ce3e1875f1c962fd431a8bb8a1d711b4874c75b0ec50fc628585f90c9615f41f983f10082419a546c65f15512a0634287c50ece392c5dc43d987b2195c8bf83b3225640cc1e18023049e3f9417682f914d225945528a8d10be103c2f683150d0a1f143a0876707a2392c0398a811d3e23d27c2c1ff1ca122ae285836308be17e4326855f23ea02d41f98f8502d50f6687590e90a1622ac1ec8690915746cc22f82ed05f22a5c455917b01ae03840b551b38c8e193c1768a971fca0c848d950e98786008c1278fe521d148460888492a41f0be4438520d81c21182905c0c701923edc26788b8a4130c5c18a88ce965b128425b8b2ca40f0c544ba5205953a0ba45804635898218d2901caf505ea229a900c31511a547fe07084daa32b465418251fd861e0c544bd516fa2de2bfa548ca9115e947ee17d8852a3f3252c18889ce9f0b142c7c28025068e0fc48fbc18508bd47d6127830aa1a7434c4ec51f3881614da8f8c2ab20a93c3e3298f0ea3df0e8c1ce83911c0d47b61758a6c9fbf13347ef51eb85da29928f4c55f03fe15e28f3c5f30ab6170c2bb51e58cb62dc28f1c4b713b547863368650a1531544854854ca3bf125422d51dd855619ac32850f9a1f2093a8edc3230609476614b82729183142446051d7885247562138baa918305ac18543c18782230418888d891870c3c18b8315118543fe53790ff16e143e62af90f8a3a7155c2bb51d193b20bec42c51cf88524022889d1130e7a0f3a4b0c2ed12c1257e176895ea2f30c841119178a39b0bb44b551cb856e39828e4c2f71601471e011824ea38b25ac4cd80fd1089470e039817ea3831a0c32a8bd513662f945a784290bd612ac7c551bf85da) (ReplayFast.packedGroup 6 0x1fc42868a8100e228b431989f793ee212425189de93ef12e424f884e8c6727dc4e980710a1a2a047bf8f4d145a28443f88633084638bc22f80e7147628dc72984111c220e840308ca89c5f16c43258f84946b27e450f8a3513d20ed471749f780e214344e98a811efe3d345168a110c66108c2e88a3b13ee38ec2088e529423288c28a8a1693ef27dc50e8a111352145471d4e5393b6277c7c889e093a701c428689d3085e3a7c22f80e9147a45248f8850d085e117c0738e529cdf2764188895493a714344e980e122e2274c070850d228601c44e980e101d23d3451e8e6f22ca16c481151718c9e450a8b2c64b22ca15ec0ac8e7e9cdf39bc42884a91419408e51e8a2d21ee1ed43b08a37144627f48118a16a2cb274c325842500e203a40708f4d145a28f4737916521ee16c47c25165a2ca28b2737c4bb0942213a4e9c50d08c2136c286845f0866192c7a683510a56108c34889d3038a064c737857b008209a419e4e6f8786171c73751658f6a1d8451b8a2309ca395c4f74e6f8c1a0e0420349d38a1a3d3422f864b0c9e39bc3488159084a118424a807113a63e162bd820b1f09454e2dc89e493cf28d42dc89e6a2a3278c2dc8a2893a715c41638a3d0b62171c4e9514389b611628a0cfe7029d274e867865322861ed43b089d3228224fc8a3c5f113ed274e3b0877b22820c444e989c71cae27328a0c94f1286395c4a4513da06e0c1a43ec4bb094212dc43e5057a06e00940b191f49137226c25484bd1655226e43f84a5113540de15882b300493e5e1fd92109f23103c5a24e6f81c214340c891f5003602125e7c6850d062f3a578c6850d062bc25a2c3b513192cde8a383ee93630c3c903499b8f861d7c72b40718a1a01c42f0c4310bc2059c440c3fd09f118d62f991708c6714ac2868a8106d20d84295842f0a1a39bc260845b01b20094313c2b10abe1942130c4cf0d0101c6130807107b2113c1b18626889f113c2f485eb1321113e4d685f116ed0f6631a85eb0bce26c2038cf910cae143403883d906aa0d8c1b083690c662f444ce8b6117aa2cec5a28683062a3dfc2058bad0846411c24f806b1fe206a40c980d901c2113c22a80251152044c2af8d8523ba03f454946338cae18cc4408b37062a26cc4c28b45093e266a59bc68506c60d5428687ad0e7e3e5c7bf90370a2a10b424f8e63163922065fa8b49168a127c5dc463386c6195c3198315135a26cc4c88985076a2d1420588808c671a141b183550a1a1eb43e2873f0ef218cc59b8f971efe40de81b8363168a2d6a7cbcb7d13662d3c1da840b20ad2cde8a08b368c670d8c2868bf516ee3dfc5a289a90c650f66038850d1e9a0f645b08bd515023dfc5d68bd3081e1fc445484a317a21a0c32b899d062a3fc40db8af7236a0bac54947f18a1a1fc21ecc6570a1a0f6424a845908c210bc0708f97227a0c544cd84a3108944f624a8459085e109489e88a109722cca89ec5150946398c4484f979772128c45c43d98a1a0d441ec8315135a26cc4d889911502103c1da8881931a266a1ecc3510d0a195c28687ad0f8a1e443bc8881227a45047cb83b507b22a045de8f930b962eda1eccbf7177e3e4c74f8bef117e0f641758aaea2831a143e1875f0f921d6c28685151c9610b4272902f076a05640d4917b031a29bc070846f112144f634286570f5a1e442868b371f2e0ed489e8a8115da266c5de828b081e3e4c7e18bb70b623a5289ecbf716262efc2078e9f1fe206dc45f4f9796fa2a045ad4b378d0a1f0c3af850d0a2a392c272902f076a05640d48ad3031a06dc070889091032fd45f98b771502103c319cbb90a2a14da038c261110218cc1b1913d06a2108c0388315136226744c8840f076a38b422a82bb1a9501c689e836306aa1a0c32b816d0f5a1f14397873f0d3a1de47cb899d16c22f4c59d8b370b723fc41ea85371c9e0ec40cd807105f23c527cbc6570d061eb439f836306aa3e5c8a99165206f0ed43c283cf08162d327cbc36306aa14347cb8691206e15a45698b5b23e20bc4537513d894212ec25b88871d3e2cca81bc6830cae1eb439f83b5079e102c8974f97885a4542319c88122820d447a68633062a26c44ce8991081e0ed44c6899b1d3e0be4422498d8a2a3e5c7254633a2821a0c32b87c90f6e18cc5e99129179644f41ec8fb88c674504341898d22a645941da86330cae1eb439f8675056a143481b840f1fe20f440d4806b032603848bcc2f9217145965ad8e9f22b70be444851538d06195c3e1875f0a2a13942168e6302b20bb48bd8a6e931b14344c6845f084a10bc8a882f715d9454632b851505ee398c56951418a1a125425084bb08b2118421780e111414456187831512f92636070914091032f441eb8657135a0c543e287790f921edc7a68b7706a22fcc2078881169244a429b85b917d2145433c855b177247c4546485f90be17a42f585e713192cde207840b166d442625c91a49353103c4d44b2d881612dc29b4881897612dc5968e9f11012d1e5a385eb0bce26ba4d5c9ab0bd217ac4c749ab935617c45ba509b8bd6179c4b34e2f881638ba830c66f0446156c2e385a89fdb25dc2f88acc8c4f17cc2868e8907de189c2bb857f0c9619348fb8e7e9f232f7c4d285eb062a1a0c5e386570a1a3e445f28f7f17c63d345b587ad076a1e447c985cb17b5)) (q (ReplayFast.packedGroup 6 0x10345a04b5f963e0aac5a8ce7f23ea2f0c2bd4ab78ba21c02540c5f30b9a46248a1482180e2059c5b28f4d13122f7c5c98821062a2692410c1590cae1f143b38b6b232a2f1a380c4f7147a1c04038825902ce3d3454084f70a0607bc289882122f628ec4e1865f1d7227b2410c51321de217c348904d035239bc8678a09095a40ba380ca2d09ef3d340388259150207bc28984f717ca1c0418a89b28e032bd432b885f02ce140c5d387c50e822fdc5be840f0e023a8424b81a9177e063c21b806b09f20ecc1e844f780e209640b384f703de144c8bd8f4d1502208455b831523992ade0b3917b0cae217c2818071231e12b455b8683205e06a48254ab782ce45ec8c3482184b2059c27b917b16e513de32b84f723fa2d4455b47018ef61dcc0b385031fe214dc0d48513031e20843804b519e9a01c412c8a8103de2bd4281869102ce144c4d58bf716fa103c75081a920992bd63418bf495b714dc3b9874d20712ade27b8be49503140c7bf4a27a1ae0c2a34fc65d0d3e3a0a4b8c3591d0513de038825903de144c7a68971239212b4513885f222a0bdc5618b0d15a62c441ac868322ca3ae20f7c1670a0607bc27b4a2782ce2c7c2818a2694d31a0c3bd49718cae059c58f850300e225244b88a69144e2b6c34187ad0d3a4634593899715c22e9420585b91c9d289e2f985cf144d29a603890ec944f3f047d284f89403033480d49bd8ab615ea4a7c1c50e8918b62f9916685cf17cc2bf4259929e3d3403882e704b22cac3168a23127e27f44f6895f88522bd44af462d929e2ada12cc93f165627cc4f189bd1456280450c894b144e0d6432f83b5091242ac8fc87510ea61cfc3c887bd079e0f4c33c840904b2454472f829b0be618b24a7c2e71e9a253a4c9c429076a2586255895f86b2102c22183cf0e7e1d424a7c071129e25844c9831513660c544af84ad062a1a2c2148a69130a26b41ac840b076a444a534c3152305264e4c989ab17aa2df45a78a6589560d64244499393260bb450dca1b0be217a44b24a1b94d217ac4ac499385da2a4c25682ed091229bc1ac8a6092c301c44a7898913260c544b089a293272f941eb8b7f0cae1f143a982ed14ca295c3e08a88929f463c5d34949929217c42f4899292932d442f5898685cf01c41738b2b1e9a2adc877894f143643344a44a1ba1de253c50d876316be05648bd8e6e943743bc4a7874f21564334540835913d9253e49f8a1d05561f143bd87530ece1ed450d894f1441286e49f842916be1224222815906aa031c4f8cb1f1cfe47d42be801b0d1e06424a7c9f113c20d64757900922e2286a49fc93f228e253a5afcf7513fa2bd61da8a36956f01c450442e79e9a2adc8668071174e2f3c4d58657055647f43e2875317ca46a485a82e723ea006c011836b21f21a3c5ea84290322031c22291c121c50646042819085cf2f3c3e287670ea60aac0ac8303234a2d7c57a8b3908160d648848e83114e2eac08682e6a35326ac32b8bcf0f8a1d9c155830b02b22f548d2cf7516fa0ed45fa4ab7956e43367f290b522f6058c19090cd05ba19c48068112a32b10a472b50d7a1f2093c5e1c01b00460daa5b2c6850d062f0a55bc65705563d3403883d716ca179486b911505ee2c042568ab715860d645694ab7a0122adc8b8c425049543468f2835916852d967a690d106aa465488a82f716c92ade3bd84890f6a2adc7578aee96cb113c5b28af7095a12228b2c6392011450e58f8e7f0af1092e2ad824aa1a33d348689195228616c48b85143a30245942ad820b0af90f5e34183d696cb2d045e39143096212224c4cb650bd217ac4c44b6596ca17c44cf519580e2435a8c0c5cf22e3082c2bf50d19e9a01c486890d720ae15dc2d885c722cb217c88a82f715e2195c3bd87b5160212b482c8b06a2872dac1ac8b40a1af0bdc57050d18c6a415e2af855d20ad40ee8fe89d70622254a257c4af0c65408e25684b1096a21fa5cecb9d0bce17ac4ca4b878d0a1a0c5c34f858bde3c3a776c55f03fe15f203dc50f0bf201ec1b38b36895f12bc2598b3e9ca72e4c25b8b269b0f2a6c2558a5e96ff0bb42568a7084233cec1084b1f8c9a157c8fa4ad7963e2b5a595cb2b13d628ac2558a0696572cac86891a89657278c2588a00963f12dc5594a7194e212c452b4a358f2e27de84a89eb110a0bd45604633915e221425588968ad3109c80443518ad2435c58f835083c7078c82b45e1a06e0c1224ec56921ae21f444b849d170515a631985e10ad1279e0c68fe702a118ce5bf8b91094a2c822f0c49b09622caa2b4cb3f09322ec21a8cb83093e2c92074c65f0cb62a8a038c0e90c660d441b0836900e210bc334862720ad01c631983630a1a0d447bf84230ad20da41b080710a5628b451d8a111f2217844fb8e35089a11546a89057003e157c8ee81151dda361a2f0c50d01c2133c22d864720750d4607483510ad314342f0435180e218cc1b18351147a0d841e189e71d3e1434348856923e245224f3ca3d084614ac5168a111f0a28d47c885370eea1edc87b89e70b72394a7c8c40f0822276a7c2cf85096e127c50a4f8593d638be25089de9503250c18889c69293252418889cc8bbf156430085de943b1a143418a1c89cf14dc3b884e693a7197c78747f188b247fc22f46338a1a178431980e9854a03a4162463393a6) (ReplayFast.packedGroup 6 0x3712829c43720a547460248576a39f02ec08851cd868e00928e4c3c30aba0d1c2be51c1974e47045f2515d8036008c8ae51c7815a04028e0cbf5169e2df44c98bd4a1df192c2be4a7194e212dc8e04fb58cae43ba172c2e505b92b4e5698fb4a38b0fd4201862e82cb140c21f81651102140c27a81650049400680091d5171147065288a57095a297a44dc345004921f643e889aa36b0b8c8d4c0bf0ca1389e7138cb11c754696338879885870b0c2bc518d854e0aa40124b21855a2c828c4c47f08ea19425c8c10b029d2c86157802489772e4443d84bb16412e4625a84ad10fd2ade0db8633881614fa257c4af0c662adc5c847c78f8e0b1c1538024a25b2dac1da8bc6932717a44c94b2b8ce210ec157865095732cac17b8ab89ca746248968e5295a72b0c569835915c1429608682dc9f5b46347d690a4a31b21dc58982f913b13eb617b91d09b0f13747d684d295af361c53c4ab995722b0456f84ab15fd2ae656b84b1095a2ae28c4cb4f174e12ac5f2518381d219e27dacb13160e2b0c5708af71f6a3aba721c40d1c8545f608c81529bf322a46d1c515114136866d083270662368a6d0cdf9065236828b8c04706d603cc15187cea2df293417d8862a2d72d342058b7a817302dc05c865095b7195456d51698a0613ca8a1c40b2285459e2588a08a28f196c5db514386b212ac7074bcd979a2b8289dc2f71281445650984a513d1444e56184a515d925ce4b98946a2132acc2528ad49aeb19b42d44c4f9af2313c1c78d74a1ff044424750fb85da293a87cc67905ee45aa87ac65d177943b632f8aaca1cf3f9c0c650e382ce13e286bc07121a7142434850a5a27628f282bc34507012ea62148427175140e617b8a3aa05f1a0c5d0502d8c0243ea80dcae114120ba453d501185ea281a33ec4d10cf94006214842d17053e5e1fe8f969fdb0bcc424499b8d06266a7bcc2f5115d158e33686510ac2158a4f1ca0d094a278a761c2fb10a13ac63a486e892e70bdc4b94e83a4062882738c2ed14c139be86982ed05ee293272fd1151cdd2f3617b8a08975728f458982e9155d2dfe5bf8ad0948b19c475849cda2de28aa4ddc9cd05ee26ea4e6ca4513992dfe8b489fa96cb2a4451046ff84ea1bfa5afcf79079d2d46260867e936326c48fc48a585d6229258fc15903192c3615991f493e3128c8008e4a901f2f4c2728bbc8ecb0384267845a8e031a143418bcc89ef1d942ee41ef876a0f3a03dc40d079d01c67a684f700f6059c281807103de1c0485289f1101d1c0603881ef0e0214a4281869102ce01c41fe904d09f20714323902c89ef01ec0b384f6956f12e45924a81a1d2392a532c3b31d85286e7fb862084b30a2c188901080f701ec12c89ad854a3b024b0c4390ca1257e29b841116f101ee2e8807a90430a2c3d144f7854a39fc738407b80f601c47a684f7145a27f449f8a2313da2824255895e89ef037c0c1c67b0d0219a426a407b80e20ad427b8ab71e9a01ec0b38a8080f701ec18a89ad00f6286c03882b510420c544cb83150d16258418a899c80f7286c03882b5104201ec7a68ba117a2113c5328b4880f701c415a84f71e9a2adc54082b500f62c347bf81830e892c360ac865707ae01c415a84f71e9a286c2f487c30f162adc5868e9520712c3632b85e90f861d7c3e491950e9e2cec1ac917d1d0603345d68ea71151286e03882b509ee2adc7a68b771d2a3d3450d4a81a3122c7a50dc3d720f6113c50d83151321286e5aa8b610cae10a487f47a78ef21e9a4b0c3b5085225844c2407b8e022adc03d8167101e46245d5480fa0f61c0203dd115156e2c3403d41e385d22bda03dca8114360f5c55b88210cae01c403d885f0ef61f0c3cf878b03c640e4407885f08522d4458382e915452d4632b87c30f162d7c1508b5096bf1f0c3c5903116a32ab48178a6e963f2c7c5a841e380e22d7c0ac81e2901f2d845e98bcb133a2bdc2078601101d078e1eb885f0ef61e7c0f18b3b17a62f2c4ce8b7f15ed078e1eb885f0f8a1d9c3bd879f16ca397c80d919516e226445bf8b1c80f72adc7f6807b21c60d7c81b85f900f6078c8ed4fed9502286c55b870107b2438c1aa807b0bf20f5c32b807121ae2e2c82b8feca1af2d9486b8488a1c701ec2fc90570aed435e33590e696cb2e6c5d28b270b6a2d927f6c66b0aee47741aa842521ce4022540cab70e023a543808f7f0a1e286c03880f7089e2a040ac8fed15ee0ba45494fed8cae0f5c3e287671fda10a48ca90fe9fdb29ec1748ae094372adc410870114362c3674a87009437286c32b83d907ae1dec3cf8bf316922fa42da8b0c96ff16d45bf4a1b80e23dfc28780f721ae3fb41748a1aa1af0f5c5d08b7716922f441ac84ab239d42965d5864f110140e65aa8b8b17362e94817c3b51f25406e569919515ed397e5bd919517a52d965b2899697570c8c1834b7f8516393c30e84111e492d96341877b0f3e2e6c5708ba50c02289e145861c93e3059c58f80710e020aac33591dd144e47d421f856f209a006c33e89f1029203ca586c9ad21ea2c347278bf29043195c3808071104246d47a6898917262f7c4d28a9d0d060c5415085d10cf619a43338bb3214a2f6a3cec77d0f39208641086570e0201c44d88f4d13122c045b58bdf134a1a0c3bd8a810f3e2f8c5b282e916be2a725b2c5b11c9e)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0938c2c8377497c8bd8116824f14149338101035249dc058806b23fa06ec09383631061049e61f81270aa106ee07c8f1082bf06a42a8806b23fa0c94296882f026a30fc788809924be30bc0ca81bf0dd21d24209812787920ff461e40b1a4ce040403591fd035249dc0588127026a20ba093c15f0a8230d46208c2d024e20ba0afd02118860fd44848c3b08d630b492f8c2f217a0fcc686890a816306a4933927700d647f481081010a5a02c40ac925f09de15040af927b037630b4621846b24d620ca0ddc02901320c940df86e30d4a42ca0afd25f07ea30ec6888029032e06ea058d02107ea06a4933927700d647f4080883f016230ec1fb90bd1a8e0fcc41a8d4281630c9404c81010a5a499c81081a924ee20fc0ca81bf0dc21b3c03591fd0162057c2a08c351a31057e62183f3187a13840af40b181620c9404c81010a5a499c81081a924ee20fc0ca81bf0dc21b3c03591fd07ee42f41f98ff318660b6c61b811301560572619cd17106a344a058c325013204042969267204206a493b883f032a06fc37086cf1a4630cc0584d19988230b40938467106502c668c80b102ba0fcc61b85411a4a31041c88c449a4b0e4c1ca8d589a3330b41ca8d189a4704049339021035249dc41f806b23fa30d485e8c3307e624ac61bcc37072a310c686c4e1187930de6ae84e11a9930d681085050a82116c21a811298670404296926700a60c9404c8195037e1b7c0318ecb1a1a30dc13c8281186a08c46194d0d864a02640ca81bf0dc61a9401490b2906b138409a8834907f0fd403591fd035230bc68e8393072a348469285411a4620fc16d833a907f41f4686846b106504060d4816d02e205e4938883f1f8e0fd4080926d09de34841c98d1c85b7045c08982d905aa0b6c2b291b4a4f7066c0cb8d16a4f30fcc2794101a4e23f1c81083f503520264933927702da05c40bc83250a5a30ec617925f185a065c2778541188611ac93581c10dc61b7c77a84910202146c055927589be05aa277c5050a9e13bc22d4f099e12015a41fc83f1f8f49c428281a908aa3f1a41fc5050d2249c40d4926724ee40841ed92750bf621e4039883ea4ef13340ab527582e205e49355273871e3442938c1a90a0a1554936c4cd08aa132c25f926724d949be68e8d1f071e30ba936cea503520cec0b8817924d60c8485c526b826a3c4492f8c2ea4d304c4788507d9a1a048c6174f118352343c83e4ecd85b20cda35fc27b1d9a3fa208ec0ad032e04740bc80310d7e0702767c1971e2203fa13ac06704ea094c76752678a0a06a476284cd1f91499613a8290a4c700cc03b526180861f34042525f8176044a73dc0391cf5497615e813102f220aa92dc03901e549662c3906d0dee1e242dd41fd8b1607f41b952579e820dcc47ec00f002a1eba0dbc8fd036e06d441948fd90d606c447e5255a4aa2c0443b81b11209495692a892f035e22c292ac1b7036a20ea391c5f30e45494e2d98592a493156c92451579e0208f2292c52522ae13ca520d25314820bdc4db525385e20bb44e35251821a055229cc5150a7146362d68b21148903568c6802501aa0b122d6c56106fa16b21a5c5f3041247a47338579058e0d2c02380d50049493e44084f4a49b193c324848c8b1f0f1c30d41b98372163a15bc427056d492e3348ec68e631cc433c472385361c8a924c5c70af1491e2e585d120f64916726823ea487071419b510da21a1772920c04923993c760268f1c86b70f1c1ad523f86860dc2724c1a51c9142ee27f90baa47b1d343964f478bea3d1a91dc0a100b11e162f687848f6307643d852398712384a91bc4ff0d2135c616782cd1ae148d6067844885c7193432282e2a46713fc279522d85463b028e3c5d120f5402e8058678a23317dc14c862aa20f17ec84f857ca1e3441c8785117a232445a7f4c27b1fd13bde1688ef6a30304748e351118cd248b2871c50321c51d962868764918717cc8c043c191860f02818c5fb22213e7e2fc8f9e9f9b13fc7e6413b816604ea33ec66b0cf93dae34190309dcf013c77343eb83323daa1f4c3eb0d1e0fa285fc2cd217d48c613c86bb0e1241a2917c58d1ffa3bf410d47b18b1a1ec483551c7832e471a916c4c50cfd48ae023836aa45317cc2e78578a18f13348634bf1899a462a15bc7c90e9e111480482b706aa474c7304b75a4522fc42f68b74a453179c2f48b78a44f043c80252258cde088c08782e2a34b2c848d2522382120b8a910c6470c92031290fc5f306ce460290ec5cf243717cc75f515da06e009406981630876457290cc5f3242f173c88e82971d794856337921384463c32908c55d06c215da906cbbf169e12645d3511d8be6435a523ca472239482e2bf85790aba0daa904c5f306d246028a0d1410315481e16e82290af2480e326864505c147fe2af81ff043e07ca2d0c5a10ca147f60e48f68a3f310a42234ad78cde16b2538ca7115ad3fd60c9818f016a3fd28eac04701e505960b28024a2c30fdc7364cf58abe33d28aec10b0189451e1558a4492c319c44b05109a18a451a6f7d109093612c455a46bf8d7e03426e3ca330b6e27b26e2c5f321a533ee1b78bbe99ef17c42f58acc8f3319b43cc4cf58be64572025c0dd00952ca62f8916084b7109c594425584aa37bc67d82571b8d095612a825304b633da12accf504aa) (ReplayFast.packedGroup 6 0x3a1a69ad2972045040e2ff8f351a6a32d411d8cc11dfa046c950827b0b1a0b4410d86f30dee39cc394909302053bf60308ec5198a3cd401d8cbb25422b46568858d0e4e3b648364d3599a63cd40a08ec5198a08e40308cbb003208ec1198f39198232f469a82cb15a23bf48644f3588c64a6479a8cb4a533119c2358ccd199e08ec1fb8cc12532332a79ac1411e694a8e11d8cc08e3b0d0c91f83730e3a334c2c692a1846632f238ec463080a333c232846b199a32d40a6811300321daa1adc33f252e3d6c01a8cc1015218641ff8cc9082a1c741ad41fd8146016201aced5199a3cfc662833f252e08d465d803503fa3d761178cbc9eb73b546668f3f198a0cfc669861125093b5676a834319920ffc76a834319924a5c66985851eb60dd423292889eb718442c287270f0e3d7276ad2971daa334c2c28feb0c221c9c3c38f5a9dab4a5c76a837108ca4a7e2028cce9dab3bfc3a387271db24a5c2028ccf08ca14bc94d8cc1046a32ec1178cbd0b1642fc0ec8ed519860b2c94ec33506454a6e054861908314a6679f8cc5067e4a0c3d88cd0a52f0e3c1c58383182e49f66668f3f19891ec63d8927c8a330e3c7918f2106ea4a1c664851925114a162c28cc5070e4a147f54eeb824a3baa77dc0671df54a560cd929387ee333a948c0691d0f0fcc664400184361e9477480011d0d1e56141858d0bfe084c1b6803b047233442d5881f0f2a0e1c1c88061198a333479f8145197232d4052819705a21e923cac23919a2184c141858d0f2a4a3e2c68eff0de20dcc00ac01520d54a369418cd10fe63c1611c8c168fe702a4141838f0fe50a3e309858704ee075c006801503be32fc127825106060a3c65b87071dfe3fac6638401199e0684782528b85f60172782c27700a21ebc78281d703be09441278cbe8d6701a43594ef79dee32d293ed27d182d4a1e1a18cc9067e3314003800f04f602a402986bd0e924a1c944c3fd199d4a1e0548615083209ec29786f5199a32e479f8f1d182d4a1693f8726a507185413d858525061e563ca8606a50718542c2838d0e6616ea940ccc10c2a02a41c7927d19a24a04794c7270d523ca47f552818b0a49fe3c385baa4fb09ec054838f0fe632f430a822d197600b402c86a90e120a3c1288253216a32fa3d8c27b0c2a02a41198239197a32ec2c687b120da0e0c1c586f1198a33343838f3f24f70a441988cb8a0ff41fc08b811108f20064666839300c2305a83fd07f182e0514666838b204541fe1c7902387ee332a568c58d067e0dda449c0a30c2a3d2c02e44bb897632441c78e0e89770e0c1c48ca6895f12bc25d9023097a12dc449486790ce41fc17c82f515a141fe4e382fb13f5359e23d84730ca131a683f8c690252359a83fc13920fd49e68588244a4ef2b7c48180cf13ad49ce7208898911f143c1f34867911e212c17b88669a7b3fe469e5269a4d2352c1e58ccaa4d30f341e38cc8a20b09e478e47b981461ee420a50e58a6a0e2c20c4f8d821a134a6b9c04701e910561e38414980f0c4c60390e49ae30c4c87249199ae235ca41bc837123203344714e41a20a46f447444e388523e342714d0f9a1e49a47205271871e0e0c649526f8732386a70ecca9072a3872936c5e9133549ae1aa8488a4cf103c29f417f862a01cc067817e99cf109c24d8444823b339c08e44f7876a17a427b84e2a3570a5c31551a58bfa39928a2c6490c9a169a689c2951a2544f603983d48b5f16c41ca85ae99c7162c650410199c60402879c5f9235542f62fc8576a13f142c1b1909f1f3d428e34185e90ef541f601281692279083e2fd8369041d08062af82011f3d40b618c877a9fe714cc0cd81c09f8f2b047cac2e914bd3d260ec82189e67059c8bd4f118392153a784c31712353b3611d833c9d1f277417b8ab29d0f1a8402b4df99e66016a6c7c3dd1e5d357635780769ab3089c11e4ae3941a0bdc5714d4d923603344734d438222349600f82269a4737e44584d2186fe122a35fc0a90d7d163e300858f1f2534762068fc29a3309341854d17807e0222436c2f710d9344e10385fb04e5343610385fb0af133a6206862099c3142c1b1845898af46940124c498be643ca621c50109e531062da902c987b0134027805318a130de0ce8195189130d6050861924c930ce347818e985f10c41558169228930b6217890b8ce2043424749098cba1454743483f89fa14240b54037806e021241ac041010920ce2178f949063408428284bf105f011c22c46e9a102109c74746c1885a40722a0c10d02a513c62fc857e89df143422f42cd859a0a0410d42db8b16495a11fc223047d06fe32a877a82bf057c0ba816f19d1057e67081791b1d04060808cc6825f08bc766411d999a34840b88d2c820334a40b88d1c81a3049409a813718ad02c600f80ec806306a4018850508aa3f22018c0b102620264933810100d647f40588031088214b4192811d025e06a493b90210a0a070c37186e10d821abc06890a300ee02ac0af844d037e15440898c4724f205aa0dfc5411e2e315462383c909e2314a0afc5050aaa153c2778c35188d04be2968325013202c40188101025e049e78481c2816306a493392772042040428280b102be049c0d48551080200a40df81351e9106fe0ca819724de497c9398d148377354c1c78d48824f499c81081a924ee)) (q (ReplayFast.packedGroup 6 0x7b62c181eb03da359c66681e919a632fc1fd8cc90bb242dc1198c16a16f0e945a4458380460e0210bc5870506085c37b87170b05087600f821d196a0dfc08c421d8b0208741108cbc843b42dc10e91b980d20fec664421d8506013c58c81d71dca1bc4168821ca16f0694831c401199d1ec602780510f6232d23c4c23119a2100c0ee8cc6802708a465d400b997a0764663906b0de61bdc3788ed91ce61ca4009800b199e119423592a8801732f466381d920d61bcc73986f10506046c028803519720fdc6658b1906ea33340a292ab196a3b94168800a86eb2c6465e8cc703b241ac37b8749006a32e487286150c221e22009c2830b1a014401a8cb906ee0dd4007801320c6333c1fb8ccb16320e2c35d92ab1999418e08d80351972066c8538ee5196a02940a28cc1199a08ec1c88cd09bf317fc1b685ab197a160401a8c17072604e47f9906d1bf13fce37b8ee90e521a841b9800700b53dc60a187049ebb08ec11785aa9eb733440ee8cba9dab3b541188cbc9dab16349594b198146029c58c4e61803a01826fcc237197533e605280a1163332e401a8c168b1309ec2c447958252305a3c4d2a319a11bae0948cb48c2f04d465c45bb846608bc6688cc104f6184c052833120c61c2414845898c260a422c1c2830c0d11a62c283951bf20dd2197c08d07ea0fe41f98cc719a633242c2822f182e08a49528cba83f70e542c58f7083bb00b41d381fd0d521e1c0ee8cd30c2216142dd41dd805a0e9c0fe86ab0e921a84366871f07fe10146648ccf1e4248fc232846b08d216242c18463199a32d40ee86f51972050c3c441dd805a0e9c0fe86a70dca1a8c37586a10d9a2fec5fe860f0c2e1e240a18cb90f060c94197829d1cc209440ee81fa8f13044c92f80ab20ca32da3c1c0a3026a3fca363c409046608c41168c17198233e465d802d0806331c1c781fd0d4e1b9428c84051972333c09a819b066214cc0e044158c221854668835b84623302147c22f046633049418cd082830e3494d41038de61bc47398ee50017002c07f40a9859e32d201ac35b02821b1c1478ccd1e7e33140a08cbd020633442c58387067e0dcc77f874707f20ffc6658cc9006a3304054861908291cd61fc8cca851f05040818cd1051e332c76a86c78806331a147c3f90283040c66881411e7e333414783a307222c622dec3f5198d0a3e0818cd102823cfc6668677197a334c2c3828f197641b437b87890b790a3e0a08f3f199a040c6688cbd19a6161c14182351982184c14741418206334465e8cd30b0e0a0c66287350f2a33341ce8141046a3304147c6770b7e1e0c77482cd042e1b1c1478cc28f2b334c39a8cc50206334465e879502820e1c1cc8b19882e331a3cac14d0f7d1cd6662810319a232f42c386110c26332c6608235197641b437b872907ea331c1c3833f1eb91cce33b85bc8283496465d41038282040c663441787ea332a081c10319a60d6c65e8239047632ec20b8cc086b71cd4115822f046632ec6608cd10e66331c3ca83f919960d6c76a927c8f2b334c7ad85850c26332c1fb876b07e6333c6668cc90cee0e44232923f237216fa39ac03b007a32ec662822f046633046688733198e0cfc1ad8ccb07f2334c30992848e670fd4665840319a618441fd8cc90802333c2d8822f198218bc0548733199a3cfc66283e91ff20e6458c47338cee0e8c29784190b831d1c39985c0882f0fe438e8cca82834a841fd83f50802100c66992a3050608e465d81d9042601446648069199e332c0548615028233147fc8795042a1bbc37b86f10e6a1d2477290b70a2e105a0a0ccbb03b2084c76281410f2a32d410a8ed920c53ce62c58587198e3c7e2018cd28f2b0b2c65e82d1196a3ce40a08f1e8d8f02a4665808d042e076465d83f907ea334c3ca8cc6801b002c00686c68fa318543e84199832e066495dccb505b2330a8d4c2d9023202f48d452b99db6016295bc11b0246044465a529988c611ac94c4f65834a06840cd8cb5196e32e47b28519182d4ad609481049dd70b2c16c8eeb19693d761b9858b1eb91d0e3a192af199e08ec95a8cc0a557065c0ca8cb5196e051423c925e8e87029c02980690476330495887430e8e3b940cd8197032a333c65a8cb701764aac8728f17999a051478b52ab8c2a4aca3d8c2d919791d0e77f80a700a601a495887b1199e066c2998ecb0e864aaa95ac401198e1ec61a187b12567101466952af80d20e346688383198a08ec66092b1252e32e40538053033614cc76586df255d4ac613b92a08e3b076413b8053015210141ff8ccf199201a438e8cb9033614cc7658ee50dbe1d0c77f92ab07063314957cec502364ab619881c0a557104c91f8ff908d6119476292a9996a4a9e0a28ccc8e3b01a402992970e3a1c9c77f8ed91dca08540d281a1059632d47b28cb68e3b0d0c38e910586e6162c6684519a52e014c66080a9005a0164350871f1dd2146465e827703b21fcc10a8cd3059610141ff8ccf19921ea491f81a50342118c65a8fe7196d146694b8cc1015200b402c86ab0e921a8438f85190b024a04669840507fe333c6648069247e118c2358465196a33340a18d4324be0b6465b8cc3033e441228cc0a91e4233241ff8cd30c2a146420c52a5805a3dca94cc1191969424e1ff8cc89e6b330c193831e9dfb08cc6688391247e) (ReplayFast.packedGroup 6 0x5465a81a5017e331c2358095196e005c055831f082a3bcc78383eb02360b4c65c8cc3066a058c0e6441580d2424a1f5c31f002a32d40d280bf198e11ac00b80ab08290cae00a8cb5034a02fc663846b002e02ac67c83eb182e00d465c832b082b0494779432b80ce0cac65f41618b1a0582195c095196e02fc6638015196a02ac1818cc305a63924389832a87d733e400a8cb5002e0c760d286c882c33d0447e8376812b0254669831f012a334c00a8cb5033a019405f8cc7009e005c1ff840507f21af46648ccf19961ca41a1846b0b420dc204ac0bf198e025465e858d002a32d40b082d102b5058600a8cb5012a32f416880bf198e005465a819d002e019404a8cbd0b1a1e920adc0bf198e005465a80ab1632332c1fb83f3199e3db46644095817e331c00a8cb50156007c0ad8095163233e46658cc107f20fdc11383f319a6333c1658231199233442c28f6c812b05846698065002a32d40ce8017009e056c04a8e73017e331c055801f044e0b2c2c18e49035b4a4c665416180ca005465a819d002e013c0ad80951ce602fc66380ab003e089c16581ac82b705641f58015196a067403280bf198e013c00b815b02c21b341168c171d9632ec35081291de1056e39a8223063a33040ac815b07d6005465a819d00ca02fc663804f002e160c35d8cd30e12165c668861905220c94191431d82b20fac00a8cb5033a019405f8cc7002e0c7466582290b0608bc65d8cd30f12305a18ec159017e00541fc831c87d702fc00a8cf9063e330418ec23102c1056e20a8cd102b633e41ad415b882a33441ad8cc3014a02fc6638015196a01940ce80ab002e3c1c2338ccd08d6333c773811b009e1aec38a86b50d9e0fac18e815b19720c940b68f36882b330c00a80bf02b216c40b0831f196a06740328cc7009e005c05580951ce602940d6ce49253d058691091450b4e192c06240bf802a32d402781ad017e32f420a8cb7033a005c032851d0d6a1b3c05580a18142058228ecb19082d105606080c305090eee00a82d119690ca61818cb6817f005465a82d1017d06b605f82cb002a32d400f8227033f0b4465e40bf8802333c00a8cb5034a0fd46658b190156005c1fd8cc900d23b9c08d801900c21e52002c00500b102a691d8005800a0852052c0150151028620083fb199e1384664409187fa332200ac015033e330c0488cbd017632dc05f8b19063e332c66983f507ee0fcc6638ccf09f633242c684e1014a305c050809f198232e419a8f71199a0e4c6fc8b34814b32dc58c8ccb07e633241fb8ccf09c20fd466980351972062c0528cc1035a08ec2d541ad806a32e40528cc1197a2c6466583f5198e163449381ad046a228c0058cba802b024465e80bb196e005c00a81a1032a333c65c840508020fdc01a8cd3198e332c60b83278b1a4a5c3494015812232f402880bb196e019400b8019012a1aec77286d31db23bfc1938cd306520fec1f98cc71996163400a83731e460e2c60b92a700c10ca605d8cb700ca005c0488cbd00a20254369832719a63b9477f80ab003233248328ccf08020fdc6638ccb0b1a0d0c7908373182e41fc0848060864f02ac20283ff0da10c7e58c8734833f02ec18d80bd060d02460488223082a331c048810f017632dc05f819f1632332c1f983f7199213ec66784e11e622eb20cfc415198e014c05d8cb701220b64661819f0596019400b831f19961aec38a83bb064e0ca46608cb9045208bc94b8cbb182e00b478e43bb833e005c18e431f817632dc04882cb05b2330c20a8cc7216e014c0cf8065002e1aec04a86bd0e2a1b4c3b687370b06332c0cf801701562fec5fe83f307ee3324667834309c2057429083bb063e147423285d51ae1160e1478c1725020e3c11886990b0a334220ac0bb196e024416c8cc3033e02fc08482cb00ca005c20183fb19a633241fa84011996333c27d8b19082a138440c8bd311521aec07b871517aa0bec18f4091817e02f400f82270122331c142c59f0b4a1942048c0bf017a007c113808f19a6160405d8cb7002e0db43668c170b060a140d08ccf07fa0fdc6648ccb01224a022c1c0ab163202846658cc107e60fdc1188cc9199e33441a1839506e61c843679064850b023c3668c1700a6160403282850b051b36669805306da019401a8f5d046632e46608cd1032a0cc405286bb0e1216222c1c6991da20e540168cd1065f08b465d42858b02019408d81170cda19442ca8cd1072a1a640d08ccf08f2160a048ccc7044e08a42c08f5d046232ec60b92a519a1005e00b80ab0122334c142827f04f6330c65f8cc1216a0c0c1318cb7197608c41178cd1182e0cbc0168ccb074e07740fe8cc70d4210041fd86cd0da3333c8328cc8820f39d40834091802e02ac00f83f9080610141ff8ccb198e333c6648091044e0b2c2d086d1196a11ac7248e759cea48fa368c01f002e02442ce82268b430e3c9578c168b3b0abc05d82d9060d02462018cc707fe33241a18405199e0fe466580170156008400c85810b2e33441c683730e421b3c81b9065011e030c65b408f8b3a168200bccbd0506334c1ff8cc90806331c1a18405199e4964665827d197e09dc66082811986024404780ab0042006481b8303196e41943688eff218232ec0ec8017005a305c11d92af2209496614190b787f2334a2c1c1391999))) (q (q (ReplayFast.packedGroup 6 0x40c088819905b2330c13c879b025e1c2c66387490281040e0f4803519720cc40278cd10c3233e40a28ccd074619dc0818cc70b824392081c04f19a233341d18409006a32e42008ccf0aa6066c2018807100a1afc66940c3809e334430c800d04ee030c65a81e90206331c09b870b0e9241c466683a32535094e23e8112826f33e401a927a820709dc1c6858b25361d1c77f86f11dc5030e13b8cf9009e334401a8cb9032e030c663838d05b5030e01a8cb9032e09dc028804f19a2186467c91b91e31013e01a8cb9018632d40278197026e332c58c823b046608e46608cbd1976049495882d10206432209bd2a3018632d401a8cb9047232ec0cb804f19f24ac41198cbd05a2432437892911dc9030e12984630186332c11c83f91976334c09b8ccd028a11f47628cc7046633145688cbc826f030c665825307ee333c13a8463006a32e409b85310476330414786df0922147a147ccf9255909d601a92951971094e006811304ea332c061c03504a6331c65c87431992030c65c819b251109d61298cc7028a333408d8035197208e41fc8cbb19a60fdc667819b0a62119411d8cc119f20cc40e0800b0dc63bfc77e4253806a32e42008ccf0336105c061d2a303d24ac401a8cb9163210240618cc7066204bc0a284010aa600d465c83310236070436f92b1050e094c76580512541094e0338065100232fc65b81d786060cda097ccb916321024006811308fa120c6668553026e1f843ef8ee0818700d465c8743199200340978cc5007a47340298b190662030c1c58ccd028a08e40898cbb08fe11d413a9003197d030e01a8cb90e8633240f481d7250e030a0f4c0351972003429985351e2e333a0ebc03519720cc43a18cc9001a04bc662803d239a075c1a38053256207a477f86f106e2118c08c82cb0466085465e41e99632003437187471dca07042098807023604dc1e281131e563332097c053256200d465c8b19001a0e0c19f81e9028a08e408981111976118c16583710e4e3bfc76c8ee5066243243ff812f197907a61c1803519721d0c6648b19199a14d409b83310466070465e86e3251e030e1ff8cd2800b331c65e8005197607640f48cd30fe641ac60b86f1006a1c1c65c83311fd1001613b8053163200349468cd307fe10146648ccf00d20d0c2d080c324ae1aec7658ee50b163b643508eff19a20dc494c82cb000a3c12061c00d0336069465c8cb5006a029460b923f0e4e1ca476c86ab00ba001408d80c283d309dc14383ff1992101466785a100d22c6438e8c17005a146478e81e1833632e20edc28719a6101466781d700a62c640f081e9197632fc12986ff033a3d920d6ccc10c3210242d88cf908060fec669862f199206b40f081e919761bec65f41ad87f633240348401199e100c669861919f20034113819d0256305c01a8cb90b760cc465a86bf025e200a095c3a7025506760d281a7257504ae026806904f61f4478e8ff9004e226a02cc401199e2c641148cbb005a100c1fd8cd3199208c466883a70c2201643dc86a10d5633143618749068a10642978ccd0702118c23e847308f632d475981a5044e0b2c95a40a984ee33e400686a50de20174054811b0256030e1658110818333e420c86151e3d02fe77b8c16811b2c6466583f907ea023c6698cc70e4e16141ca8787011a1ccc666408d813e32e458c8ccb011a3dc2052c00d08c6119408981431999025658c8ccb25261bac65a8b1919960fd4663808f072a1c943948e730d56429c001805a811b33e46608b1919960fd4663809f19720cd46618095011a32f204ac3950b163fcc1664091982e023465e8b1919960fe46698587059a1bdc394808f9632332c1fc8cd307ea331c1f9800f06863322046ccf919822c64665808d045208bc1fc83f51976305c1f98cd3198e00b404f8cc9072a161465c8343001e1c9c394876f0d56182402d90cb0bb204e465a8cbf199a07a412782951ee1005e93f86a8802b1be400b8015197d005e1ad806919f2005c72682d90f6232d4765819d0651005e38f80690b02166c2ca8599198e014c1a183771d960dcc23191a9196a3be40cb8ccf1a6a32e200ac5d906b6076c197400f872a3faa006c00d199e003c05f8cc7002a32d40478cbd001a333c00b8091032e32e401a8405182e334c1fb83271995024600a8cb5011e32f4168800d199e4acc0478cbd017e331c00b858d01221e92047c00d199e4acc0478095182e02fc6639281045208c47ad4095817e0a3c6634091801a333c0348090811f00340d6400f9632408a006c095196e030c06080bf198e005465a801f08d6003465e80a50596089c0478cd3001e33e46608229046208bc65d8cd1182e00b40948468801f025465b800f014a0b2c00f800d197a089c06180c1011e0c0c65f806719a6160400a8cb5034a02fc663804f002e1af42c1872919963be474340a5801a32f40078015196a069405f8cc708d6025465b801701560294783806702b70c0c65f40a5817e056c663400f801a32f405f8cc719860294007815b963233e46658cc107f2334c0ad8585039b08c4668400f998602fc66380ab002a32d40528e490d961ca40068cbd034a11ac04a8cb70182005c00f8f07001e0ddc2c082271f56205a006c3bb017e331c0e68cd30b1a005465a81a508d6005c055815b001a3c1a0e6c32b1982) (ReplayFast.packedGroup 6 0xd400982770016305c67c800d0d260e4c6668001002a0b2c00b8cb50232044423c814303c2333a00bc015001e067a00ac001000a332c009800f197a09dc1fc8cd3002e00549178e86802b046c006846301f6005200bc00f197a001466580350016305c009827704363ba435086f70e52000467c8693072633340068057000e4a541bb8cb908c63cb465a81a5252500060078cbd000a332c01a801304ee002c60b8cf9001a005c01384630232044c165811b000100d62c690b6804f00146658013001e32f413b8cf902c242da00bc013001e32f400580be800b0db4009800f000900560898cb4801f005c66583f3199200540078cc6802b005c20b400f802e332c94980171996004c0058c17001a003c1ca839319a20fe46668cd3002a06740cd81a5197232d40a18110802b09ec1a1806919f2002c60b804d001a3b9435d8eff0e2a005477c8377196a4a6416c82cb1e69005613d8cf900d2002c60b804d0d7a1cdc3d487030d4208b465d8ef10236185c13d854b0e0a0c94148860f0c02108c1e283b8801f01a400b8ccb002633e40058c17001e33441fc8cd304f6005478e802d065d00560058c17001a06740d381a5198632d400a81110d42046c02e400f8686004c67c800b182e0fe466985850c263ca400787090f0e1ca42c485bf0d564a2a00bc01319f20a1c0058c17009a009c6688619074e005c0d68cc72506334c0ed840507fe089c6678cc9059606740348035196a0b649188cc2806b11ac083923f00061ca43558034802f002c60b8cd1002633e4006804f198e168c20083fb06fe334c6678cc90446088408c80170255013e2c0800b182e0e9c009861919f24a0c669840507fe333c6648f210e4e3bfc39487090e8e1aac94d86f500ba14b465c811b03aa0c9461a8293197e094485a4027804e331c00982870016305c94086c719a5009e0098cf90016305c026800d0b3608b42008cbb199e00b42018cd303da09ec30a822700a60b2c0ce8ccd07f6332403486c500b63b4200bc1a51969004e0278ccb1982005c013801319a208dc1188cbb197a01443508ee920da3c7a028c00b182e00b458c800d03fa3bc41d2811b02520164666404f99820fd400bccc7004e004c668800b182e08dc1188cbb197a00b400b8cd320da1bdc77487290d4242cc65c803519960fdc1f98ccf19923be47fe80a5196900d61c781fc802f002c60b802d001a0fe42028ccb199e2c647b7838f25320b2c00b4027802633440058c17004e32f411b8cbb009e331c2c6803519a60fe43118ccb04a20142027c4170016305c0098cd1046e32ec0168027197a160458c840107f6100c6678cc919a60a0c0278cc5068a0e0404683a5199a11f418e8cb4811b01a458c800b182e3c740d281a1034e32d465b8cc3090e12041808f58809f10241cd92690f720d040fe86010d421c6c1dc40358026009c65e804f19960c940058c1719a208dc65d802d071e3b540fe8ccf0d421a9c77486e5217e1e0c01a8cc280a30e3c028405b823601661298cb480a70e942978f4b03f901460ec802d1e8a07f2027c3f919a616342de4027839a004e0058c17002616040138cbd045232ec0278cc70b0a334c1fc808e809f002c02c8c16804f3ce400940179e9200b495c4013809e334c00980511979004e029804f19a6002c60b800d002e331c1ca801319960fcc6648343001e1ca43558223045232ec016809300b6025408d811080272c640498012802f00341fa837b1996005c0138025044a087200bc00b182e0fd466583a70c22005c0fe40538016305c0298cbd045232ec0468093198e01661fa8059199502360058c17012a023408d8d4305b2024466140938016305c0168f7319920fcc047c1dd1995014e0278cd300a30a0c0058c1700a2014c66383f508020fec6658ccf199218441d386b3042e06840d381df196e056c6614053872a1a4a028c00b182e003404a808f011a1c9c08d8ed91dba0442027c00b182e0fe46658b19074e100c1ff8405198e33246678f2100d21c9c77f87291db21aac7b9802d197608a465e800b182e00347fd81fb00ba330c16592b7064600d619a8cb8801700d458c8ccb07ea331c0298cc1046a32ec1178cbd009e334401a8b1919960fe4669858720da1bdc394800d07e60fdc6648ccf1ffa3be42318cb50016044a01ac053198208d465d822f197a07640278cd1006a32e4006805101264964141828104fa332c6698cc3197e100c1ff84051e72331c6648ccf071a0d0c29983730e4a1c9c3b68ed904320b2c94c851b09c20ca2028c04f19a2014c660822f197a00d465c805119a60fe420184051996331c667838d0b16066c92b4051809e33440298cc1045e32f40288235197600d465c858720da1bc40618ee50336333c1fb92ab0802332c1ba8ccc8187334465e85870bfe01a440f8cc907f616aa029c0c319960fd466380c31996014c67c804f19a200d465c929107f2334c309827b026e1c0c94a8eca818700d465c80c3197a0cc40818cb5032e04940a0812f198d05060278cd10c3233e401a8cb90282070437186e71dea1c24932879b0b1232fc6618cd31caa0c0c7758cb6828300d465c853320c504be01a8cb9020632d40928197066233e40278cd12506334c0978533253d04be1c681c11d624a6a081c0351972030c65e8331009e334430c800d03d2)) (q (ReplayFast.packedGroup 6 0xed45a784cf1682221c28a81b113e105ee32b83171fe1019e28284ff001200d4033819f02c21254285844b08c6046c26d81a7178e06c420585e907ae114c0bd819d1fe2195c7558a22833b125428284ff0a16112c0b0803500ce00240cf84630236136c0d38453152606741758a22834f046c2f4846307ae0ed421681a70a2a2f6c2ac836f0cc206b42748159039a2a7407e84710eb21d743c685e3048e0c2c14f82a50c86195c51641cd8cd60aac8bd91dd24aa07440838da903830d3c1c041ad8cc20dbc2ac87630eb61dfc2388c4101fa2f8c07b8a9c834f10b436087630ec21d6c3b98ead17b6102c0d8853c833f12540cc819f099e2f545f783b50a2a10b45408eac833f118c4548d23116a10b436090e91d59019e01a800908a213fc282868f092a019c0cc909908162d145ea419997ca133c458406788c6046c84c84da806b00240b084510a1613fc282868f092a2f7c5bb8bd117ea133c2608b4911722ee420581b10a2a10b429e87750eb63ab484c8be880130584225850b0a0a12540048bdf16ee066445c81b1006a1dd43db8b4905e63abc554806717d1066627f8bd10a162ddc2828bdf08a212542618b491772102c32e851512123ae42db8bf323ce2fa2033c2ab049500d624a8633169100260b080090a1613fc1eb80350d1e14142298451225a019c44882f305f2067c537406796c212542618b1d0a562d6c32e8515085a019c48486790f6a1ecc3de87610eae1de4272846d0a7205bc1c18d40806b141427f850b225a194c24a85e9076a00d445484c316762eb4205865d1ae22bdc0cc8ff11e1e06a42dc874517a5066618b8e9b144500d61da84ff08a600d2004c50502c200245a084ff0a1605840048b1d0ca6066459d888709862ccc28a842d1cc60c5c74d89ec83330be422989ed05e63aac530403585f2288c1798eab1525002627f83d708a2114c28585050d1e12540048b6116d606642f3844f16f600d48f3806713fa479433c87b50ec2392c5ad84c322b506662288453092a06620cfceab13f90666285868f00ce0664787865f0cba47945378b5b0ab647c20ccc50b062e0c644fe80351321019e2d885b70aee156c5b840098ca613fc1eb845108a612542f48067081600240bd8ff10f5a1f243e281b10e7e1edc3b388a907a23abc261817117962eb48f3865d224e203a0bdc4ff062e0c6451180351339019e2828067081a2f8c2f491e717b6196c2db817b134a00d451683171e1d05ee32d83191e1d05de347829b234d019e2f4850500ce0f44035807302ee269201ac20d006905de282868f040e442c01a8173960201be17b8a2c80cf194c39f87ad062e0c645168fb11349002627f83d708a21a3c24a840b02e616c48e9840b02e616dc2dc85e90ca601bc1e887390e7e1e2c3bb87ad0bba178c29f831904fe019c0d581b3001101be2f4806300e601bc0bb8ff10f5a3e9c0d58791033217720bbc06302f605dc29f84e70ee6145c3c685dd0bc6066613f80098c0e1e4c38b8f030d7a002412441738bd2194c0b983d1033218e433c8f0f0f7a05ec88d41998bd206647f88171133506660bd81770a7e1dc472b41738bd2194c39e87390e7e1edc3af87770f5a19e429f81730c72395a0b0c9351222142c48b8505125e102c27f892b076a12540cc816112750666229819911d2067610480348333142c48b84ff12560ed4282892f092a102c4c6892509860be441d41618982263449240358d1e00d47de82c682bb291c4e6415b9582297c17489ea828312b4787413782963c2a097cf610af504ae207861a820f0d4c1e141038bea396207dc5f7040a476205dc32122f602ec17040c38bee0a6431840c18af6193416340bf86ca42b2054c56106fa169a01dc0450076054a052c0a51446196c5e5865f1526088c32e8bad0cb2156c2e385ad01522c841058241007a15ea054c65d175a197c5498a4505f222a2052c65f245a2a4a050c6530f4502762fe8272812b14142aa409381963e2a048c021003a03b2047c937019228e2046c08d1a2a04cc62a408d824204a461f405d8a2a2ef202dc6470c9e0b8202cc4bb0736326a02bc5e9076a2d7c360405384fa3bea028c0d118d1013e2178ce0809b130c7d1403586c20da422b87c6804f0c642f89174802f179c2ef40158bf615f2009c50d0fe1003e873814e801b193432282de801717ec1039248800f02741e484e102ba1b5436987370d620edc0038076800b189414e40018016305c00680130002331c0028ccb002a10042018ccf19a6066c0d28cb9196a005c0078f2d199a0e942978892801f00540008cc70802333c0d2800f1969005e00a8001198e100466781a5196a002c60b800d023604e4089847d1999003e0028ccb0002331c0078cbd0026002c60b847d0906333466783a50a5e02a43a380c0802b00046638013001e32f413b800b182e33e4026801523723b9200ac6f10016305c026801319f2003c65e82770002331c1fd8cc900d21ad436787a90e060014665840319a618541488325002a32fc00b8cc306460b2c1818215196e004405040178026003c65e827719f2002c60b804d0002331c1fd8cc90f521c0c0028ccb0806334c30a9068802b00146658001198e004c0078cbd04ee002c60b8cf9009a3ffc3b783fb0806332466985d90c2a1812002c5bd0003003c65e80051996) (ReplayFast.packedGroup 6 0xebc1d685b908222f622c8c59117ee16dc32d83af0b261df439545918bae16d41d7872d0e561d343be85910b26180431c8443173d176e5a18b4d169e175e32d91292362494a1c3c38724dd175670a8e25070638da2e0d235019e0ac2247c671091e364432785bc8b7f394422f45bd92c2315a21ec651087e10f401241a799ae069c66d83cd1b0516ee6ca8d730af916b625e84a5113916a62d185a5841e21cc17c89d4841f0bdc10745a391762c3c17a8a38847b393411e45a185ee28922cfcc3718ba065c623459b86a615422ccc169087e03122cbca57152a0dbc53e4595a2521e3c00b45899c2e37c42ec8e0c8a37146c73542d985b2089a2c1c96912a60bac42144a388c621f459f84a31109108604f809719d50fb6283842107d9158643e889f166212e45d843ed87da42bc1f3453d99c2192c7cf4539855e1ae229ac5e7126514c6207862086f710bc02684c306f6105c1a2845887d7081c14b82e707d6363c139452f8bce17a44fc45258bce28da290ce4124e624740648a088a3f008400e80f48a3b043c062451b8802364228cce811ae5145e2178fd089d313a46a680cb0192281a274c8971072033c42b44e791fe0bdc47144bb9ef228aa047c08f117506fe0df87730caa0d6420584ab039a14fc0bc90468923195432b89c8823b0474241c82d0906239c17d88d8890720b417c82f512051206210863088df1744686446d8cbe29ba234ca4116fd119e5f090d9126d1196324848e88bb0bdc57e42b1a02a0afa14fc9d5041f0bec42a41998a7e3a8c91a40bd87f6122a02bc0bd0231002615880090c9e105c81b845d05660aac0048047007a45f2004c4c30c9a0024324838103d6171c786400988ce130c20b84010806133c26684950236015c3298199001219742328b410c9a0a7c1b6820e88cb119c26684c3099e105c08d80570012197424a81990ca61004201864d053e0db4232820f841e120a232c467099a130c26784170236015c004865d0702100c1fa83fb0c9e0db4744846916d611945f1400980122eca232c5b9081a1192004c64f08da197c543800916420da422f446d8702100c1fa84950c9e0db40048b3308be0d542378469177906665dc83fb07ea0db45ef842d0cba1454236875b0eea2d248f98e8916ed015e5fa819907f60fd45df842d0702100c24a836d0a2a015c240846d0eb61dd4744846912be2c6a02bc64f092200245a78b2108be02fc1aa805716f912463328aae890710b4342851508da1d643b087ab1c96175c2ed8df6890310b487586c080af1454205805688df16e42088730841f093c107903688d31934324862d0b8646142d444678986105c1fd8401030e0e0420183f5099e1334326864906da3a2459d8bd508ce16c42dc85a917a618bc114862c88cf2f5459d864f08ce2d842058bc688cf119432e8bac88cb125439883550012117a225c5b90e611066208840d16b9105e06b80e3004910562f78a268013143400440bb855e02ea209c5d3235509de13b8fee87d717cc8d343bb871a49c21dcc4fd0a4902a633680a8876f04f473d437b898630b21bbc66d0b590dd633a9108830f13fc7c04035830e00d21b9c42f10610dc6740917086cb1954812435b855e46d212cc5ef04b10d4e27e88c0869f0c5c7be434d8bf645b21a3c345069a117a1a1c9bb16c90d062178e9f246605aa19fc04503cd016602c84bb07260e2c1c28c8e80b3016419f839f072e326219fce07074a322a02cc0591c110706322864d03810cbe038832b8bf63d5a194c66916a10c9e2fb8f56863f4694038412b8bda04aa18ec55b080a169a170c6551f150b7e2848fdc85b703840ab42d3899a3a72166c5091d210b2e0638b1e8127195404942c98a123c42162c4d1051d0aa625887c0854b071c8284299863217bc3e44293896634fa148ce8d08e10a3e2e88680850307fc097427d8a0a2fc202cc0591c3509e62fd82950d3509d64e0827514960bdc555427585d20bb4587425385da2a82128ce6f1755092e5f78bf70c022fd2124cae1019e2412108c54d0422153a112c55b23c1087624780b321fd085e02384551d0203ca10ac5cd03f908160b391f483fb17cc2bc41fb89961a020f6c32103d30aac7ce41e18a1a064a0efc123032e3c520eec479022d076e34190e0839b19547dd41ad991e0f2464641a799ae35da0cec01f004643cc5e1417b906e05ec06580cf10a505ee44a80c9140505860c7803f03190456293855307ea122a041c4a506de46bc7574067816a05aa01ac03f0105002627f850b001200d4033819d022a0ed45ea84c11759045601a850b0012019c0ce85e902c2114422984ff0a0a125408a8bbf17ca130c5a7840b02f6073c5f288bf03622d3c0d38be5117e06c46da87450845069e1fd83c307e6008400e8d2b1b4e36ac0b5808300c20e2460e417b97ca22fc0d883d703a22c4c6038d7107e6301208ac0350a160024033819d0bd2058427f83d708a6141424a84cf098222845d98b330362102c08a8eab02f6285a08ac8a1150e04541758a16822b0b141648649055219ec08a8239033f073c687419d96fa13045ad406780120584229850b09fe141424a84630a56019c5b08b7d16d610b42678515112206c40ce8a6f08de1d6c3ba8538833b2dac44881b11d5627f406481cf1a5d019e28284ff006a00240b080671676))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312420284030aa213f441f83d724320f041ee411d809e486438a85910b6209b42f982a3058e082c2e08631045208d41998c4908060d2c8448e8106aa10141ff91e9049e0a1c7d282ab02390d2e33a85b10c8a3d8437384d914690cce33885b10be6013c2e08c4924321644151826d1f4a100c20286fc858f013c2d882c70637107c7e242c78be616c42bc864d009e486438a85910afe3a041aa82a31f4a09b48f48287049e170462483ff080a1c741a59207023b0c6c1a9859b0a9a13cc0d4849507ae0f04329811d0e320ccc38b411d8e9a0b1c3bd893f12920af408e8442869719dc90c84e70696433a273c5b10be615fc740811318921014201920b007a0d541e08fa509ce050c3cb83b904b5139e2d885f30afe15e43268e810b350f761ee825b84b63a3a1eec5b709ce1c84080425b84b624fc17b83dc84b74024244825a8e430e541c68c1d187d1c760278c49243216c42f984050b2215e42018645054609b47d286fda2621b0e33a8fac8c670e541c68c3e8b83107c027459d8ab6484a2c8c5b10be913c642682fb1391107631c865b20122e6a163c74d0ef611244a4411d8c8210a421385c1123d013e2f9804f023a0a8e2d891e9054608247338579058e157406d922a87bb2ac42f48abc858719c4913417b836a18ca08ec71504da1c5c17b8dc6821f16c42bf857906d23d82062d08908a21a42027c715021e16c42f991e9243e05ec01083810cea486402783dd04da074443e80c524be02cc1618209083a3c0408e441d8b62107451a42c38b6217cc8f4921f02f615fc2ce86c2818b16c42f99219009e1c541ee859104da0744062820901e20b0c3df8d0e85870b0c2db885305ee21ba161c86505ee21220bdc5b10e3903162d885f3058617cc2d88579009e19343258715021e13c490c83dd0b2209b443e80f1018a05a429586fd02f616dc84a459186c63f3c670410f87ba17cc2d891e9243e1644087871d804a3d841af90888b23487c2d885f30e3913c62d8857f06be43ca1eec04f0cea3d1c26e425583a60542027c2550b62013c11a841d1f89013e33a921909e20d9c2f9862f0b620d7c02784d304da47a401281090e410d2e17b871684db17cc2d88ebe84ab13c41b3835f0b6217cc8f4802502122c841a58675009e18bc2698715243215e490e86450dce1c8411785f30b6218bc7e2867506a2134c1ee859104da09544d385b70e4b44ec4b6472183a6055238fd11907f2030a278c5f30b6213c42bb864511863d843738229083a18c2317c5b124220d8c2ef85770abe105a027c62f0986013a317c10d0be616c4317851b21120d9c38ed1e90e36123a317c6750be616c4317835f06ce47a4012843b0e36361c20e840518911c6e1fa84030c5118be2f986750b6213c42bb864b0c9a291411491c51b0e1074202862e8e2f2c1c2db8ac28e2b156c2d892148e2721bc17c89d08beb1be42fa83ff07d91c2e18b80cf05c11c2617b91fa8e0f0bdc507470585ee28ca381d25f05b91bfe00c80848dfb0a146ab413b82760b7204ac4cd03960252142cd2305f20a1237dc043032503ae218865081b703ac06d46f98bea465a37bc82f08b50cfe19f845e85b7071c16d46f585560c84892917a88bb117451446eda0b62ba2375d0391621036e06d80248dcf0abc91142b1884e033c15884448dab10e42b146d3881e4122240c5f509010846217850504211b461aa8517897e145a108d021097e0842367c3b31ebd1b3614a915722711aae3558a5085bf072416f82c88d9746fc4a04327864e01c21e6c68f04e50a3609481211889056e146815a878f010c13441ad834e04a40d69091078e0f3461146c788be1b1c23046c98a2a3a822aac0e10a1a071c26681930aaa1bb423046c7885e136a362c4a916290a361468a3f05da2712361cec504811b0679f8f011ed11afe35d919e8d7b0c5c18c8940851b0bdc14646bb819e032c42446b987f613ea35ac6a71e1d1ace35982f905da216a359cfed1369024e25a80928d6317f403f82708d570bb44ee46a9a1f6276a353c6831691158617b8a368947128c2b046a18f4e04aa1aec35d1d6d09de37e82768d37449c2dc8ff70bad06b60d68c208d3317440c1469387123772332c5591881190e62c81351ad10496094812518d5189631b863b2015188e21382e0841b08342fd82c288cb17e472c41c38c9e11920dec1c50679022e0e1808b037918661c48daa8c2f13fc7d944158c02105230ac523209d027603f809c8c2717ac7b546118a0a1532304c5e70c02186a303c8eb05da236a302c8d1062e25422f1c3bb195648e470f43bba11e0eec64f45df8bf20d8c28590a08bbb0c5c2e045db8c8a15ea230c50d08c1175e2f68dd68b27189c881459184e642d20b7c16f02ea05c4695416f800205bc67643af85da2972142ca111459084e0398000801308cc11582131d8a0024726905708020fec113801f03d606741a0830a80133b1401e8345046608ac1d7837f044239440048284875f0dac2fc8f26842700f4030803d043e0d141118025055e415c11785bd0aae10ec11991c507ea1004861835506da08ac1098055233620cc24a814b0992131c7aa8fa11f6a417c2ed859117da0ebc396872f0e9a1eec2c984110bae2e645018b95170e16e42f387ad057237422ebd0ab1792110c31c91268b272f048558b8c875f) (ReplayFast.packedGroup 6 0x10341ea47a38822182235fc5e9159d1aee35d86bf11b51e6e2f585e912b11e562e782e68efb464c3be47939ca2093483945d78c02175a3c7c26f04e639348ab478980e20f021f5c5cf07d50b6e26682da8f0f0b548794719805a42ca209c5f708250b562ae871880af0b5402b47838d063e0a2dbc6712319020e2db8082824f027c09341a18bce4432003c1a1000d1a5e32b86968eff17c459e46658cc21992153c5c7054d1df686f88e08eef103472747758b8e26f23b7c4bd0edd0c7618e84928ee312c425e88988edf129443542f185e245ba3b6c76d1666126c593476d894a12c45c240939e1e18e432f886314f6024c47d475da2963c3a3a3c207052a0912007c00f0a1e1d1a3a4c0e10a1a0632007c1c5001d1d1e0e2808522811d0e199857a81e702d4079426784ce021239ec0cf19cd1ce647b82ed11c91cde5d484428e6b055c059815481f701e407d47338cbe46b2089c65b02251cae214901c8dcf0bb451946cf82d247d22ccc16916190ace15985988cef1c1c572462f853616ce12290b1048513c635b8192869b08a42d542f185e20bcc43b4253803a0202104c683155104763418934818326b406041138cba197c53f40c18182044c08e84f082b7148c108411d82b6044e060872b0b6e16e4060804f04a648642d980c104120d3417685f30a0a04742d892110b6e013c8f48e5102260be442e434d8b6e0824060825b05da16c42f992110b6e013c32988f3152a2a7c4b1920923d21a0c2f587c505f200943a0885d01ae18bc533840b00e641241e88355076a185c545420981820d3410484f189e21b9a2e0c10b0a350d36060804f0b7216dc1048253145d082610480c1009e16c414b8207248a0d322d9c5b107d717dc1f542098cee16cc06082090dce056e02786750b62486c0ad42098b6613c488e85b30d66013c2d882ed14a21a9c52d895711d617ac06781cd04121b3a2d9c0c1009e16dc2d984b10b82280a2d9c0c10b661cae37385b7009e26fc2d882f1243627422d9c5b70b72030402782530b66371439585b30b6e030418d91208e5716cc2db80c1009e0bb4395431b8b620a6c18d472b91e6258c06782f70be6292434890290a0e03c45338727810e084a2d9c5b70182013c12d85b30b830bb453945b38be60bb4038865311e62a5454f8963019e1a0c2f58f8b037e10a43488a670a022a2a278c0c105da013c52c85b314b9096e27885c0841307d41aa82e681830824060825b0e4e096c0278a608e431c844bf85e913051c862f585f1162d1aae3538911205a2612153c55b0df9096e10480c104b616e402786ab155903060608ea51d820d8415380da8d570bb451d45af8b5e42346458399193118a620b804c84b718b42f985b104b5182e73e91da84b7182c3144209801626b412d8209009e1aaa104c9ad04b608242dc804f14ee0bb4502425b935a096c390825b0412013c33a85b904e91c8e07880008d971a0c0df425b8cee013c12d86cb04b6082402785b90e45096e12d89ed009e39c2367c6a70ca61a3438782ed11d6033c8db870a8913131c16f425b841216e41ee804f04b6156c2d8872b0d9e28ec17c82ed154a259c43081c50bd6122454781cd018e41e2395c2090b720f740fa855b009e16c43678a3b0e560bb43208aa512ce23dc2f5870a8d9f0d541ac90bd0c0b29ac17689f884b7013c302825b0d971b2c18a89ec8d671af4462831511b5096e30289ed0b6226f41aa8f270bca122410485f90c0a096c353804f039a0bb435980c714aa071435b906e84b70d54353804f0ca612243e490090d96181c3a78427246a277c4f089db04b627a4013840f07663d7c8a846058b6226f479385f90bca082402785b907ba181436787238e4628ea398d0ab143d1c8e18a88aa8d9f16c40278f270bf226f41aa8a3b0bca122417682f910c22a3c0e28167209918162dc83550d9e10d6302843506322392367c5b9009e194c24490090c82109c391872b13f2239450981bf0d9e28a2395c2ed0bba23da391c5b90e46194c24490090e56109c50986cf92a227e44728a1f0d9e009a395c2bd03991c8e2dc8653039a0af44a889f911ca21c48a8462b8c76110a104c62d04121c8c315472985ee24fa315c04f1cdd18a631582290c511c9e17689ec8c5318a41fa85aa85630c5c15847238c161c8a390c04f0cea056a38ec03703251c661af90bc8a5f14bc51b47178ab63c322c8c59117ce17a45b7471588760b0a37ec36321791b9e37385b322a5030610480c0886b0ad418a860482cb414c2af8164867f10d4199401385a6004a027c04f0b7216cc38a8b42809f013c38a833e8dcf28bc2db89e88c630a5477745c1929a0c6403888e28b23179c2f68b6c89e30c5418b80711199139e3418be887bb1a0c5f9435393f228dc1da8a1e86970d14247433f969a16dc5f64333841607fc01242c79ca2044a151c1cb1f9103062d8857b018215742af80da84db21a42784113882e431a027c1132432013c2f985b10b8218a41368505080a42a208ec01906d20474087425b9282276c82488da823b16c490885770c96191419f4113a43217cc2d883eb009e486438a85c118920ccc20182c70b6217cc3188235045216441058089054609b41a5908906aa3a0428c811d05ba19dc2d885f31892044c7d2840306a6050c3cb83b90d4e48641e0825a86a7)) (q (ReplayFast.packedGroup 6 0x26b4060827b09ce11b433c44e791ba1ed442f86bd022509ee4d680c10ca609ec8c186790eea18dc32f88d106aa23ec369896a84f7194c3da827b09ce04743bd44e791aa0c54474427b8f6a09ec225c7b70ca61a1a13dc6530ef6097610482ed219d056e18b894a817328dc47088db0f46238a018c0c1135a00c487683dd086a026e42f8f0e81070bb45354039904644f41da8409151e025445240318a0a217c1788325135a030401c855b0b8e1dd41aa903f06d200c48a6914b0f6a1eec3db873b0e5e1a740418431249e026c05c81138ca61dec3418b7681731dd41b4836106aa171c06086b50d3610342ff844b06da16ac11081690049020e8a687bb0d3a1cbc3da873b0f6e452c192808301371acc04d86bd122d026e329869b081a0f5431083b104ba00a413d8687013500c681084bf0cda02e468580ed0062072c6df408387ae1d7201cc2f110be0c944d680c101d2460c3da87bb0f1a1e0434e86d102b600e430388ed0b1e241201cc67505e203044d6832510be1b440ad8673086203a4282808302260d547e68617099a1f44313816901da00e435a80c123061eec34e840d12061882041c15b16ee1aa40418a6705da27d2041c601010627bc1768a628227460c3dd872f02261a0c27386a71c862ee2368d1830f761a743c087b50f1a03a41eb8f0f0c0e23b448286d10b1f24242c783151192233433288ce8b1f28dc2c788e292130c6418b8a370b1e2532476c6bd11bb23b446e46bd86320c5c4a146078d7a181a482c6790f761a7439787b50e761a6c20683b10c420f54014827b04ba026c18b8a370c122532481c2871ab11e963a6873b0ca61dec31d86a70886265c48e87a516a923465b98a2c91732d042068b6a910719d48bc91488d0f1a1c14c831712a916b64f184b71c5d12a62d68b2f0952220a2ecc8b911a242042ec48ff8d4e2fe4604838f1819126e6f782f7093517662ec8b5691fb110c3b848d18bde112484088c9019e251a462cb9717020dbc591462b8c561dea2ecc8b90be217623b8cae1174a265c5aa8777164d0596829855d02c9113e2278f0e896b1dc459384b5110d23064ba85eb15f510f67b0843c91772b2c56c8abb15de264c57c426789863ea2020c04104cd22e645c8b530be2265245cc5ef0bda261a350c60103621a8224bca79150a125c54d48af9ca2431a3f8c7f1131e17b44d746a18d42499a456c4cb1d510c462f78310910b3a5c81a487599f62d3a438d1d7088d214e208840d1225208683b8dec8fe317c42f78b788e07214c43843078e060c1a189c60914ca453a0ddc1bb188907c6442831312f5019e3f881f100ce47d2189c885062506be43a81af120518666318da507361862188c311104122ae2e7920a9147133c7df41dda39e077485d43ef87e60fba44cc5870b0a375244ac037029a064a449c05904720e12437cba521fa2e822eac86f17b50e1e70e83a719623272189c31311a50e161c391ef070a384c1c58e0a870f17541c38e0f071a38221c2c397070a387a41bc8370d2508f67b3823c9117089c12046b988ee1ae2439ce4510e513ee27a84fb0d1e0fcc8dd488586320c4448141af836206bc57f488189aa421426e44e3971e138c5e2413b846e08b409d833690fb103c7e1486f979614545db486997ca2f5428a8bbe8f331044535448d9dbe1232057cf9700420f0a003cc45195630a46308c31194a02bc00343a59b760e3c6d843a38f2e39dc1cec3a510d20ea41ce83a3191d05c64378c5882bf0404618838902be000443e81711a351b563cc86d5004921fe9348d3d1a7521f669383891a510e9643483a5073e0e5c65543a599260e9470948799e9a108a434c86910f20e641cd8cae90f3329c1d08e3690e72d2c58d840f167d21c64418879081e21fa437cd89073635ea429c86f115a1034445483785a2313c429883690c31164347857c906f42746284135824a04d443044a3906e128a437c40b0822223241bc87d106d21ae28583ee90c3218463c858518fd04d609281350252358c2c58d6090d3385470783a7192121862c38ce28c8709fc04c8ee0824b049432146938d262182089c1131e1d20fe5468f0e8bb342044cc45898bb216241c4883e84c7098c73e486198f631dc1c18c788d271a4c1cd838f1bb51a4e3498dde90bb3c945a6485b844e090a2f1cca7025a31522d7c5af0bc5214e1cd83891af917666528c870bb232ca426cf3f067920fe7158e190bb237ca41bc8370972127c44f4837915e129c5d8483386c6108a02ec05d17c520c61ac81ee905f102c5bc405d80ba2f4a416cf6116424152100d09f06c6142c2fc8b37008216fc10080809033196c32e8ae481071974041463f8a463d7c21b863e804f0d540134817a1363c3a3efce9f0fbd203e84f8f9f01ae038c7b048058b8e42f2256c4ad0a7d200e1ac86a685e326b473740df9cde037c178480188221eec34e860885532b7455f8acf05522bca31fc3fb0c7d1ffe56290ab15911fce2fd90748937126c25884a513fd126e4ef849b13b91be62f5895081f717cc2e780fb2415020e2ac808287db17cc2e783ed07fe1be23f8c06706151f7e28481c701c213344f347d18862220485d47c79112129443c47c1881627e2073c0e701b23d823dcc00b040e17ec3c747b3a07a09ba3d2c0730f491ec62f585e712f11eae2f4896e8f4b) (ReplayFast.packedGroup 6 0x26b41e080c103d20b9402d885f04f618dc32d91e5168624c45cd81bf17b509ee42f867902263c3c3da87a507b9016e0f4805b0be633d445585cf0f2a00f412082d904f50b9633a8ab884f7024c4d685190be622ac01e81d3029d07a604989ad0782009c06081e910be0b94338810d04f60f5c227885f0ca61eb434e877109621c945a48b4d16861054561444f87ae19d4787865b0e0a2b4a0f4c093135a009c0f4849b0f2a26b428c80270126016c0f483750be633d41e080c11156173c01e82411f4a0b640a9814f0a92150c8bf84f307ae113a0f4c3532451016e04989ad004e030402d81e905cb126c250837510be0f04089c6790f6a3c3c0898803205d016e3ca8093135a009c060835500b607a4250405b80b626b428c8093004e19d42f988ab007a09160e982e480b73a045e189ad0a320d54049802701820914250810d098e016c1e843b9821a131c0a942459d022f0c04989ad004e03042f992290c961934322855d06a615947aa838106ea00f41229207049e107c73683b90286166a1dcc3c107721e5c1eb872109363c3a254d147098e08cc2a044a189360dd433c87bb0d3a1ed43a683c111fa18ec2ec8f0e81cf192c07384ee889703d40ab42098bce17b45bb409384120a5409784950126107616f80708127082414a8027096a024c22540b986d202861b0882c812704bc04984b50942009a049c4b504120a1c0978495004e26b406086530a0a3f7c049829b0ac61aa442f841d07ae02e425480a11f86103442e44b5825e12d409786751ca604bc1048495004e26b43b681cb06a6075c9288519047615ea250d00701bf037c25084b71665037e06f8b40825f082414a812e8ac719bc2e3859c825f04bc86680268a2f07248d942dd83921424825412f84120a5416e812f004e112e155832113160c1c3229054860f0aac1908fe5216a0c1a16ec9ad004e08240978fdf01820b74143885f0ca60c844c586590cf21ed43dd869d0896044c78786ab19d20f72225c7bb0d3a217c21a86b30896214c310409587ee0252097c209052a04ba006c57d0afe08c400642e582ae3e340a742dd85360822097c209004e26b406082ab06423f9412790b5003e008c67a8bc3025e217c11d82dd131646cc33890c303520b9479681cb084623fc02c86b30ca63c3c32e90f51766443c599423f8b8e08fa273c6d5004a193c1be8492883b10bc7d186f7083911b68108373085e12fc20ec2c301d90f560a58894825f006c00f8bc3025d0f4e20e8f0e87a304340a9890b007a226a1a9c10d098e146a13dc4fd0c2908268b1802683af072c263810d02a1037e2528bb281731f1c25e86c4804f009c06f80b90bf6009c0058295037a1e3a0adc279052a1ee40e281d70e9102e605c8071004d02e601389ad01721f7c44140b9818226b4013827b01be434c1a9820905be12540e4850901be217c329815b152625ac4e18a6f062a20fc3e187c514f61d7c3a980b886a7037c16f84951dde0a1c42f865f05e60bb41a987df10aa21244258679081a286a1a9c2ed0cbe037c16f8495039214240ad86790f6a1d343b08352875f183c1ea89a90db10e5e1aa877486a728dc5048a23017227f2165ca1f13f2281405c8a3684f7486401342698a1a0054073910682b701c40e4850902ce30cc0b082691ddd04ae3988a04817346541659018814b02944a885f113f102962f685ef1285024e27386b2804f0bc401385fb227209e400582950479020e5029019143d009e178921d004d00c60418317062a231a013c031004e024c73884b1231d024e0188027135a00e2041c9450632237a01cd16713d900c642f8027135a03040188039086a024c42f83af01060bb45528a7715321b2c47b4093946e281447289f914521b2c4f440398072029405c8f0f05da18e453d870b11f500c642f89ad018209ec42f8027135a030401c8031014a02e40498f0f01d2452c263863e81730bb410440a5a19e43547874039807201ee18b831511a900e686a8679089623a2018c3d7004e030478780e90cbe02943ba926b14f5009e178921d006201ec01380b9135a0bb401c40b9953212dc52e4039945212dc4f44027935a01ec018849505e21aa4302843510be009c38086530f5a0bb439f8aa511ee259c52e8a8f007201cc1da839707a1009e3808653222a23944a88353004e145a03dc03110be0bc44d6846d07a626b4018849501820bc442f846d02b6194c03d84ff08623edc7e686f7018e0d843e8815902d240dc05c82ed0412294c554877b0ac61e7c30386010c1204ac45c40b98ca6433c51b85ad0ef61a343d685630f3e1b743c8858f01723e4c30483c902f911b624a86870d5211b44fe82ed14dd1aa621883b88d0f1acc7ef84e7897a139c18b83151051139e41e8319105511b61eb84e705da2984252840d0ca60bb43d6873f150e23ec236896a89cf0f5c32987ad0e7e27b4252840d142e2554474846d8a2e0d5489e43d387a647ac25b90fa87a7478c4f9415b8d6612dc0ad88cb062a23820adc31902b501ee4d6846d0d0626b432987ad0e7e1e4427383b51f26181c3ba83550f0a01ec1e9898100e62432303c58f05da2a5425b8a588b1f279425b8a2489cf139c1768a89096e2952273ca19096e2782236ca3705da2a5c25b8a5a8063217c4d680c1006209ee21a83dd21da3c3a018c03110be))) (q (q (ReplayFast.packedGroup 6 0x15641a545d98f6225dc2f78b088baf0d7c1b38b208a6333bc900451da4aa14fa1f7c3ef08450d1e04883468977234c0648842896b4674338830689530b642118d4e8943135475444618a5621a421182d90946136c71a43318662443a21dca15113e0bd4575443591662c1417a8a30883312ec57f4407916e28da1ebc84312a60bd44bd43d3912e404456f43af866206ba0b2c9ad098e0b7c0b2432f89320cba1b5cf09140d0d96213870a86bb28f41878b1285f70bec3d1434b884e472c3114349884e1c2c49d432f884e19841b2432d861e0cb4515853113f50bf630482fb8f3a199216dc6f30e220bf216cc87317c220bc5a54081810221aa156c87517dd05ee51589d713f605ec4734205855a0812169c2f713f90b2e28281c701c21c7416d42c38876147215dc6710e2a44dc80241e983d21dea154d0f921ed0a7e8958a3683c30bdc4808ae90e7a2b72050c0a103c109ae03f850f1fc609ac0c742818a1e0f948fb426b816a4752134c26b1fe908fe18b88f4841f37fc2c68dd884130a841584021804205aa102c21f148907868aa89ce80f701ec474831912a9075e28f838082cb072c26381d724a21c5402f80f480273a7c009416180360a020a8c43306b904ae2f687ca822701c421a40138eca004a07dc4c72315016e258869e801b00340058042808f12c41ac84a88087009c049800d002b18b414e823e801b024c01389ad0cea016c00680152432010c43384150b4a09a432d909501d61804023869a81d728dc17b80fa8087016c006802703c20cba00ac05b012626b40608675002a219c20a865b243242542d280430bb219e434d87bb0c021e0434e80eb01f5010e02d800d0086039c8f8802681f7483c51b40a185ee3b0a021c02700b6003400a8093135a486406090950086011e30380a10bb1010e84a8355082a196c33a88670cf21eec39787810d3a011c075860500860822075c2f705f6083c089804b8cca28da023c4150cb60da41b08b2101d602840b2878903d23c3a021ce43227d0056006805b1d3e024c4d680fb0aaa1642006c00d012626b4102800d00b6024c01389ad0936011c172400d8086024c4d680c10cea194c006826d10ce10543ca865b096a19e43da874d212a0d642508449057628dc14f86010d350036021805b004e03ec90c800d084617ec30687f3239200542ae855f0c9a17ec2bf804b0a560704203404b80962912006c1c70a12003400a40fb80b601c402d8027008e26b4049827b0182024c4d6852f00d7397c2b24047838e043426381148087024c4d68043040a010c02d8093004e26b424d804705c9010e021835500b6024c4d680c10cea01ac1368867082a425407d865b0cf21ed43dd874d0d3a112425a84a9057628dc2eb829e80d7024c0a8805b008648644d684b50bf60d5406087f303d20f4c15487b502c21cec3a6878d050e0cb4095827304de1ffc16c806b048e005c1d742a98cf241648f28bcb17d22d0c5ed8993173505863da87bb0e9a1a74095861d0c4221bc42e90ab083105465e18e8100b60d540498027135a03042849219038e011c0b0836b239a0d2413d86790f761a7439787b50ec21d3425a90e3059615940a8886f0c3a0cb430a87fe82a3420422490ab0576282a021c9ad0126016c01380c1008601c2023c1c71786131c086925102a200f41a5922a80870aac023849b0ce21f3c7aa922b00863da40e3820587ae09b2023c67517860aac10281e90a5e0aa402380431ed2071c7d642a98556194c7aa86590cf21ed472f877a809745741198079009504ae09582f7055102861b4842f097e0b0c05041e1838e038416984cd08c20da40f086b7115e087c3c9400d8abe157431b800d01a600920b0c0dd0df500362fd807902c209c41398303001918de0c6819302c601e47b042cb85520bdc165462b8bde17b44b74209939608244e2461595aa2b647218ab2882b1c24389405b8126016c20a4607935a425425e84b710da21422ecc4a5097a1dbc17b884e81d719d443380a50bda44fa02dc05b0126009c4d680eb0bb212d44d680c1200e09ec2c8858e8c0b113c5748ae5158e175c55a45d9812626b4013805b08da176488982f713da129450b45d9812603ac01389ad096a016c236859b84f603042c7d0f10acb3c3c341912b219d03ae4d6809300b6009c803858f0b22030407581e921e215922c8ce4705ee16b2075c675004e016c803858f01d61914914458f80b614147bf456584f63c3c1f5852f8e5214ba075c2ab01d5150e8778fd081d710c461780eb0c4e10f42ae83690a833f3430b841709b514be67b87ab12ed11b6803846c841327544e38e4313a1044e44e88410eee222202dc9ad0126016c25a820904f6030424d8112889f2b9c51b4113a1e23c3c089902e80b70fac02d420980b6024c01389ad01820fac104852f04da113c172452f935a024c02d83eb01820824258852f00b6024c01389ad089e4252297c9ad05c912d629782f7096a1afc58444b58bda179c5664209a1e208245e681138952044c32d90d08413194c297859105ee41643da82091612428c56744a98ca612843da86790c6e4592250c74d0c55113e2fd8353002a15e428c84a8849309244ec405b80b6024c20ac9ad0d850f5e258909485b322ec581427b8cba196c383881883d3287417b8af0837f1c14583405b8126) (ReplayFast.packedGroup 6 0x82c0ff816509360aa43da87bb0e9a1a740f480a505ee18ac0f041e98782194c3bd87710d4e189402382d30491059628284cd058e39441b084588263037c0a08015009e004c2b1827b0262126c15487b50e9a0df40b285ef03c228ea0b2c3c10ac9044e08985e70ac104c6266815082131194009409b855e0b0a00ac0df026204242e3809b0029042608485cf0be647a40988013238e037c90c846d0bea0594263817f86a61c540bf41098026471c06f813102820814263810d06a6042438a8fb5162626cc0f4817f038e04520f4d1c7098e2bd4347824b17ee096420485270a9905fe084810d098e16ec1dc805f004a123c1a2857d047215da098c17f048a05fc0988013238e037c90c83ed147a2efc2e785f320762e9c4d58af5169e43147da8499056d05fe2b1813101be471c5fb91c717de05fc8e38fb516262d3c2da8af504960c420bfd1c71365059643383d7090603c427487268283037c30a4131802614147bf8013115a28f42b180df002622b481d8131099a054416580870fe2195c5898bf712762fbc5a789b3055a2df42da828b081a01cc68e8c0307ea2ffa098c013115a037c7d641098a0a0dea06fc01301be145c23681650969037e0098307039646ca02ec4e90097092c3068d5a8027012c0098b408097004c4f6805d243a012c009912e80bb0174025804f00261a9c2b18b4d168627b44c2865b05f20c542f788870282401c593405d8096004c02e408380e201ea037c6790f761a74189405d809e1a9c2b1837501be2d344f689850bde0c54787404b8026471c5a74013802605fc04180a1009e012c1ad900705ca2f6c4d8865b0aca01bc460404b8106471c025817f002611742f985cf1362013c2c882450c0e2b8c02e84d31c4a18741b785a111810176041817f0b22013c15487b50026012c22e85f30b9e47a44d880a10ca64824908805d004a105c4c48109056607a2041d21d0026012c5f14013802605fc25b804f010604c490c8255037e0df432d858f0bd60a7a09dc5f30b9e47a490f82d5004904c6041817f00961baa089c5d90ac20bdc37c4083a43a020a04dc20b0445020e009817f009628ec17c81ed1179004e009817f096e013c8e382450b9e17cc90c83750c0e48741e0808309a630547128f0f01360dbc0df409b889e17ac4b94083a38e004c122921d02fe013c25b83750cf21ef43bc85cf0be647a490c920924220094041809b185e219c205851c813705fc8e380130b9e020c90c8245243a0f0402784b706ea19e43da86530a5e07a2041c05d09b6054202ec5df0abe1bf2009c56302fe012c375804b02fe12dc8e3805d00262fb40898a3b096e194c5de8ba507b21812009c04f21ea004c1ee811301350176025817f009e12dc87a86790f7a1de43da874d238e14ac02e8b2d01062dec2fc813109a614dc204813b1c460fec82b838107d2223c129413b918a0e0c39b41318bf2142c1b1880f1dda082c2ef85bf064204ea041c4b721ea19e43de877900ba2cb43da874d09b60d240a88e85117a0be40988082869327e417c888c84ab479c2e1862d0092088e111837716424894199417f82fe16da122c66f0b8616720edc5590f0505fe8e38a3d03b6471c12a817f0872486490e81af243248742f985cf23d219c4155905f23ea05a421e805f1186146412241af895e13740d7417fa38e012c5fb9219243a26cc1a885310cae2bd424f89ab0f8a0d2436d8b8312462bac5ac81b502fd0d261a48ba6893f0aac2f985cf23d2487c16a86cf004910e6025833fa38e2fda12ad1c703b6012c5fb85cf0be6482490891e9004a48746178fac802710c42fc815106c6136c776861700261504071833e83b7471c0ed8a3c835f0f4c0e8848309d203c486e81af1a59076e02591c703b640ec30a85ad092a12ac24f860f2432173c2f991e904aa0d44086851b0e2a48a484485bb066610e41e842558be6173c8f492092422009420b810904a916b65e7865717ee48642e785f323d22c4c4d98bd5127606d45948b7d0bbe2e9c21485ad0e150e1e1c38e268bbf0b5420b85de8c2b471c7d6460f9746401c5dd41dba38e012c0ed45ad8bd62fd20edd21d17ed05ce407800c8097076c30a8173145a012c17c81ed1161012e2b1860f141a28942d68eaf0f761e04025460f8c1e186c4d085ef133d186e4d283150c3518761ba861d1e1d186e2b1804f0c3618763418bde8c370dd406f8f0e8c2b076c2dbd1c717c90d6e2e380150446082c2db433f877e020217dc5b505f5076e19f835b03b515862b085d886b70d6c2f7837d92fa0bdc4aa435b896e013c20886150cde171c2ad9061002a088c56b85ff03fe082c1ad861b004a1e841be87b70551185602784b71cbe06fc32d85648a7f303c809433188220cc47e141db867e158c8e3903b03b6195c51e41db97de16d458989b30516076c5fa433f8ac6471c19f853f0bde255229fca3d0a7e28ca19fc60f067e18741ec82f90a7e07b445a453f896e013c2088eaf0f761ef434e87790c4214fc14381a90c29187630791c7168e471c57a865713662fbc18a85b50822183c1259012867f1044307833f009e12dc1ba86790f761ef434e87790a7e06a41ec804f0c420a1c30ac321066d0cfe8e38bef0b6a2efc17d8bf482a3054429e833f19c1182632a865713b9181e0e090570aed181633083dd17e6)) (q (ReplayFast.packedGroup 6 0x31aa080c10109da3dfa080c1010c960ff427d41018be648dc7e040ef91f225a48e18a6c81db064c0c780b524b503ae43f8121034d037e4d68fac8177004c17840b9852a1ee2050c3fb07ea415c1f3409d8eda483204dc16b23e9024e6958c67023e359203fcc31006a0e3c080407d9cc20e0203cc347070101ae44388b506de228202ecf49012e35743774013935a004a027cb2502be246a025c513025500d60b78d9302de339468f4015846a053a009c093002600d40278015009617ec263810d038e146c0848d0c809f005401a80130bf6012c263820502fd012e0258015006a40ac7d6404b80d6004a01ac013006a081c00691a50026005401a8207001a012c375803500260054103800d0096002c027805d200e0b940df865b035d017605085a5212a105407584b710023aba025cd1300fa19c405d8f610556414c37a404383523f4a01ac013002a00d40218ea7200e012c02e85fb20ea470202ec00b040e081475382d90846445c5ba90071f6a04342fd8af50c1a092c589893b0ef6374c3b98fcb0a2210dc02e857d0afe146c2d88495202635c45f0405d9d0214646aa83d1057a12540bd89ea80974694753800b040e401c7da80350bf6445c0258be117b22cfc5ee86010b6a1a0c2f385590ef61e0c3cf82470f65012e753800b040e00d488b8205021a17ec025857d0afe15741719203046209cc137807d048e0c0c012809b0c1a092c0e98fcb17ee0f7c06f85e700ba14d458581b51b79012e7538035222e08140058207200e3ed42eb835f06ce3e740128b2b0aae1c5424a83550bf62bd4125869107c609c412383030136031c025813117ed01762f383f0809707343c18b9e8087004c00a8035008617ec00582070ce2108c8e385a3083227dc02e886705b216d42f6804b1f6a0f4c25784dd2286373460683711a9e0af44eb885706622adc3d3832c8097168c20385590c0206841da92371d05010e0098015006a471c81984af09ba010c0ea807e806b07b40258295040e09e49238d130bf6108c16c86cd043e00d403c832b09ba1c5415d8f6105ae16f201ac207052a09e49238035095e13a426e80f11a9d00d668982950ce202ec19080b90dea0cdc01a8616809707b4689807d040e0a5404e8279248e002c07684af09d203bc26e804a81db344c03e8207052a02743388faf017603b2084d251047608e4119826f148a0bfc852407f8a1e01fc2fe826b07de410a00ac0150127004c02dd21907d5005600a8013040e024c006880f00b63f6c24d800b04f6013c084844f0dda19dc2f38595048e1ac42c741098026081c005801500b63f6c049800d101e126c13d86eb040e0034283880f009e3f6c2fd800b0cf21ed43a68bcd037e42041aa806f053d024e00a805b0cfa024c5fb4017848e005a049c01500b619f45df801500b619f4084920d002a016c084811300263f6c33e85fb0016081c2be855717ea179c0494113802a016c33e81130263179c5fa4113802a016c33e80131fb604241aa8ba715ea0d742b44109802a004c02d85fb040e13342a1836906c20594590824d23fd037e5f78a3d17ea092c32b81da81273ed45d38a3d218a2bd41ae834a80b7471c009800b040e0054089835100b6037c5dd8b81176a284c027800d0dda416404987b512421d3491a83550261037e06f804f00b6471c08983510026002c5d98375176e2ccc5dc88010cf1037e02d91c7177d016e8e3811309a60d44009800b040e016c006842305b2037c5bc8ba317c22fac5a5914306de415c70d40df840e0034084405b8282037c0898013002a016c1aa81310dd5016e0278ba500b62d320a0c33f01bf004c00a8113238e0d440a0804f0cba19e43da874d0016037c213844306aa04c48d281af8b1e179c14f4141a38e004c084c00b02122fba098c5fb040e15f42ae86451dda344c049832100fa41f437a4113a38e004c1038015101e00345df8013002a471c103880f001a2fdc0098207002a203c00691c700162fbc8e380150026081c407800d02132d3c5f282fb17e9037e5c98b9b17420bec59340a58d0a1b22049c2950642490a00ac013040e005400691c7001601ac4fb805d087616a443385b5081a0bf4203406b86423dda00ac0151cb6004a02ec415086900ee28a84f6802b004c103803b001a471c005801500ba27dc21d85a3083210d417d840680bb081c0068f3308c100ee8e38013002a01fc6898fac802b00ec0098207001a002c00a81d10846471c26d8867094627dc2d19117086a0b642f685b5181636dc60683af1a3900ee00a8013001600ec26d84a3090627dc0a88043014209ec2d2912704da10443da87bd0e9a1de425681b7036a06c439e8846808703c40e8841909d206bc696877d13ad00ee33585d1206219fc1b184d4802b004c00a803b0942135c078849d040e024c27484a8807700540098295040e09e46898093248e136c2308f2f1f99005600a84a1093a004c26b85fd001600ec74c80f1050a14ac2908d568077127407884d700b900560098295040e09e40a8924709b5004e08480130282010c08684c7002a003401d8205091e1c541bc83328087004c03580df028200542e785f3048a48648f483ed0086082c0b2852f0936166a035c0df002a044c06f80150026050405285550936158c027827b00d5029606f8141002a013c0098131001a) (ReplayFast.packedGroup 6 0x4c1fb89ad0392030c3368211005f00bc00d820b111503b6284869109b219cc0ba834d0ee900ce054850901be19ec33380130d02152c0fd80c3083e26b42d9829d04d21a44445824104ca00ca061c0a90a123c047858ec5135a47f406f868103f6030c07640a982ee19ec3338013015216cc33d86670c8a1a04888850900fa04dc360818502e102a60bb80a91f3205ea0c2c5af02ff1efc2bd417b8a123dfc7ec829c82ef037c1668e5d0802149c26c8f571b8a048431881750b5e3c0409b91fc82eb07242848455089a47f40c682810d6d02a628480130d0207ec191867b01521a4472e81c9135a10040bb8f7f02e905de78080ec82eb048400985af1e9a15d45e1888a82e33dfc090416d802609d2097c67b0d02191433486fd09a9049e491836f121d04261688276820b19ec322846e81ff379471f858d1c3d03ce6f3858b1c4103be10180f481c341142a940dd85823652069c4dd0a1a1b1a061c54b10f222047bd864709dd02c616a83330f0d02a6333866d09b1028e35d887b120e03244ee409b8026222a04cc499210d022e009825080ef004c4d6825080bf26b402f40758026290a02fc54d00be004c0bb82f080bf3efc02f854d09fa142430891990aa606a403a88e7144227ec50389eb08520d6403b9041040e254a03bd19913f6184450389eb06b2153427e8a2108521a1428488e71f6a154c27481cb222e28dc2f483b524da1f140ba917280eb15343088077169e466403a835916f901d602f854d09fa142430891990aa602640458b8912522ce406780750eaa1124223887109661094453919b03962a4204cd11706d605ac18b81cb018620e448780f109d215cc149408b8c22017c2a685092332154c04584e9039649dc03b80cf05d2004c47c408b8a1201d43aa91f900ef004c0bb8a4280eb07d40d486dd0e1e0afc00982a1040e03ba02fc54d09fa142434786112332173c173857919ea0fac740864d0135017622a91d4807705c401d8c4d0b0e316a01dc3a7074235e2019c1eb23b500be04280f3032500b6216803a8053006c058401180660422001c295083a071420283f700261004014823b046208dc001811b052a06840088dab1b6631946ce8d991ac6028c14182d11ea10046014823b038a0a5400981a1092a05ec14d83f7080210140018619046208dc0b6802f071e35946de8d9b1b3e0b44008802d0b1a0f14287805d24c233b2017c0290476071424a817b05360fdc20084050006186411b8c6d1e9a0042014c02f038a05ec1fb8003080236b4014803380660e541c68c66806736ac1d38c64805f07140bd83f7000610046d88dbb074a0e2c63580291b7d000e14a841d000600a614a805f047608d401485f9052a017c11d82351cca00a61ea868f0a1a482a001c401000500462e8856f249204bc1254003852a004c001817f0a4e01c2001c405038a05ec1fb83fd023605b414a8325029e022c0cb801103be000c0168029005e3c4c168803300ea0e9c03b81af0452378a03bc2370462370203accff1c0e06249304033871e0e540198229046e3792019c38f036a08c46e14011864a046c0e283fd02f60a6c1fb900d002610140a7808b032e038406e80d3187a055414a8011195a32646518069006631cc03a8c7b046216bc0ce888b004a172c05484d30a5a1424869926118660c0c6128643190901d60cb81d9050616343d78ed30132069c62f4033993232b40098229046e31ec65585ab0b160b441418aa1043616e416d4011864a046c0e283fd02f60fdc202814f0116065c61e816d014e3b5c37186df1dea1bc40198075071a004403b8229046231d2008c2d1020a03fc1b78011043101de637823718f901d66508c9718e21ea4141822918f100ce192816d023607141fe817b07ee10140a7808b032e3b5c36f80a7187a0a540198ca1192e1ea4141827f18f242d46404033864a05b408d81c507fa05ec1fb900d080a053c04581971dae1b8435786e31dea1b7c0538155092a038406e80c7187a0e340c2803300ea01da019c003006603fc61482d1024d06161c68383052a02140c4818500d23b2c34883e50776325411882830d2506163e68c8c80ef05ec28981c5023605b414d818f0a12140c0c28077081a102c1e484e2830b306c6148e79024f08c460f407582da3b5c36f80a7030a01d46118c29185608c43d48283183d01d676b86e10d5e029c03b80750792095c1818c82811705b40938c5b18a631546288069014e0e3462c82370462312c62681d9050641ac2c687af0dde1bcc2cf86af0dca06140458c190816498a093c16d013e07541c781bf005a1c6478a81270d46065420586af1abe01dc0c28cd883ab362c6be83951b1208dc1188d6d1ade1c640ec8edb20d506fe1c783a71ad608dc6c041b59e2a0e540168dd0835f3b5c37186a5074e1c646e541a7830a30920d0c47902ff04647a18019001d05ee14d812082df137c295416b8a6233bc4734141801609e46898295040e056c11e4121802604c47388b4f0ba204c4090888700260bac5304131935a27b2095c5091fe904864d689ed0cf619146868261169a2c9c4d682610c1219ec3348b331d2a109c0098a611686261415085ef062a3dac5a4411f8026047c17b8f94823f004c51f82ed1581044e7df85d30e8a0534317410d8ba61c7a080c5f31e3604041e14109874a)))) (q (q (q (ReplayFast.packedGroup 6 0x81c923409b8bee104c14b8eba812f004c0ae405f8cae0c542f787c480af26b40b6404f819224b200ec5f31f36173c00e40498842027c04b8cf108d6335201ed0170146420a00ec0230026007426384cd020617cc01e86450af215dc81482f109a2081c4d589ad207640045e78355092a031201ec01d098e040c2f984cd1f4a012401e805f0aee3a044d68579243236540a79123040e2f0c127865100ae0c22024c5f321a600f402f80490136013a024d029003a040c32684cd00923d542ad84c70382157c2ae85570176007406384cd0206131c2688495007a2fbc80080cb056a047c2d7840900ea0ad45e784450ea21d2c39f86970026016c1a18469154e1e6c41840cb803a134406a801d007a17cc2a385ae809f007426681030be60124905864d1eaa156c26381c1020e157c2ae85571f4a134401e805f0196009429c82f1179e2fbc06880d52266057c02789331252245409383b506b2381206ac0d513d503467e3913302be013c48a88f912460d64150832e819717cc2ad855f0aba3e9401285390c5d012602488c28137448c0a740498ab601242af803d0135007606880cb003a017c2a78505007a040c07382e72456055a073c0d100be00f4022815681b347442bc40d18196017c2a78509020614142f9920b007a1cd40ab89ad1b2900f6065810300be17cc06885cf01b215e4173864d0c8a00f47aa8505099a153a06cc5f30b9e034e11a8ebc81a3173c3df8ec505cd032e2f985cf22c1017e2e7805f0a923dfa02fc5f300be1514736405f883e017a062d009174d02e62ae857c815f004c234408d8be21f22043c911056227b203cc01f0b3100fe4d68a3c8077009c011803b05d622c201dc023135a28b2013c0270026008c54e40358026220c5574027935a00d433d8645004e3b140bf4027802602e401a80270d02008c0c183290cf6191401d803f0242032c74a8117011a085c22985770b5e17ec0388078807f19ec322802303061a042f980c48077008c00984230be6422408b8f57042e3b140cf4035810e486c01380b9020a021c01180130846048425c80cb007e02bc01a803b1dbe353a01dc1331d8a329a01ac013239e008c26e821708a205041b486b70322004c8e7803b039e00d2057c023002602bc0688f01073a16bc23e84da81a303447078d05079638b2068c0230026136c23e85af1dbe004c8e780d3007639a401a40af87f60e1426d84dd08ea11fc0ee80ae807f04840118423004e041401f8f011d8a3c2c07583fb070a136c26e842f0c2e117c075868f1e360f0a01fc0230846009c0828747011a031c01f821701a203f201fc1210046108c0138013073a16bc26d84dd08ee11ec1fd81ad1a2e00fc76480d901ce04940b084e701d9041600989b705f229b207ec0131b6e353c79d81471b0a04a42f140cb88161e6205cc0270046004c7a68f3d0a1603c409784dd14e200ec0d880cb017103b60608bef0b6a2aaa05cc1cf1a59021e013801301da0bd44d689c2805f1bf41b180e6804f004c4314023804600bc41d8023004e11944484027804e021c06f80b1802602e2043c105004f008c4228087004e008c45f4087805e0f1404389ad00e607ec07885210001028e1ac8b32804f26b433a80132172008e07e8061003202c40119111135a009c06f8f0b204200bc78080a30076004c0b180731a26160a07ec0270046444406f89ad005e1d1c23280130b0600ec043816300e6028c07e9021025a04e476f8c1882c7004c8f689fa81fb004c0519021097e3b7c613812919bd028e2748722804f008c88880df135a00bc01d801305f20bcc4da84bd004e1d1c49e8465010e26dc03980c1135a008c0178c291a1604cc25f8722804f01843df80190162009a011c9ad0046028c07e82eb147903f6051802300262aba061c1f5072d028e4d682f90026452201dc03b05d60bcc4d688e68077004c47c82f9135a235a011c0c3005e004c0fd8e950cf626b432280f101fa00ec47588f311e223bc46b836f019a008c6a485b511ee18bc7628634807703f40098a8700263a5407e8aa30026030c74a89ad005e07ec07880fd0146032c340816306de008c6a485b51559008e009905700fa0fd41c084030046045c113808d007604a414683991871058e38f802f135a03c4009829b0c5e1204780807d02c625644ae895b12c60d641b7884d1a71032e06580c91371058e14d8481000201cc5318a6706de0c6c6a440a3805e26b407880130242028c38f8957053618bc2408f010426293a07ec02f03f6030c4d680f11d2a004c17580fd0242028c46d829b0e3e18bc24089411e02084c4ed40fd85d626b450b81fb135a0bac50482eb135a3a5407e836f146503f621380fd005e26b434084950cf6196417584710eb21d3481a88e8818700bc06f868103f619ec33384950cb226b4061801301da0bd44e140ed80262932061c2eb05de23644e289c913962744213903501fa0dbc14840a98152004c4e182ef13b102a600982eb05ea2932019c9ad10b100be284801301520fe41fb841b07ea030c0198f9905be07244d6863105ba473c0b1830101da19ec0b8864b0d22169c017864b02ea10cc3a14171892613647ab817501ce1942076c0330152106c31882dd00260fe44d681c905be3bbc06183f50a1205c407681fb1d2a00ba0b8c509006618c4054841b05ba) (ReplayFast.packedGroup 6 0x72c10581770aee3a0428c8121098e05d4024412185e2072c006833d046a04820bbc2f1001a08dc8134175846a409a01cc9ad010e12c48c78038808f29ec53789c312d60c540234125824a21620b9c5b5010d059601f88be827710340434135a3021ab484541318726021a091c39f010d047e1cd8086820f0e3c0434103874e021a080c395010d03fe21186571826047c5164087810e04c200bc00b04f2005c5f740f38b9e0832075c1bb0c66060a06cc4b102c9028e20780ea813701c40b5404f809e28b2031c0f301fd012639a844a8007000c0de401d806a028a002c0050b9a17cc8b040058b9a00743408005099205da002c0051f0e17340bd867b0c8a18d432386810092001407b829b135a00740ba810109f613548b48fe703a614640a740498b9a08d4081400582f60a6c07b83230be617348f4817b135a026c0bf8005114619ec324864501b2085431a823500c6053c0be8e6521b60122031c0f71fce17cc2e6867b0c9247a404d8049849e0c32002c17f0be603dc2e485cd0e3604ec8f4817b044e1a0414d809b003a1354904806100c600140b98117020e348c4588c9d1afe36bc6f090671eae06dc02481a2820f041c09a85d4820f32746bf81231b5d018e00e85f30b9a1a0426a920900c21c6c4d6810700c60e1a083c035020d060e6a28c3b074e35220bfc17b053617cc04d801d21ae074a0b9ce011bfa05cc2ea413b82f6026c09d829b003a44740e9413b827605ec14d80f7064505f604d911d0a3104ee0bf817d027605ec2e6867b0c8a026c00e89ad01ee1a0431a8215046a05fc26a911d0a32053c7f3910082ff173434085c9135a133c01a806a82fb173433d86450c6a191c740817d077a310a0bec5cd0cf619142f991e90136093c06c8f7f0a1e00820bdc5cd0be63af20bbc4c10305026e2e7809a82eb04040c340f381e6161c2c28dde82c706940b14069945a253451785ef0182433c12d80130e6601a478741739132083a0b8c3610171034e2f980d30af1059625b8b92807700ec34a416380763bca0b0cd0f029e22fa028c1d100a104be27e852301f5048608c814e823f04847c887c080673a9c019410d899e0a3a082c4cb051d02a659d80a9020a04345ea85d11d4e047c7f08bad17a62f1c2e58bcb05f62f4208fd1a1175a26b451188a301ee3dec5c58a930c8a0a8491481f5056224ac4a781e28227081c0b9410d935a288c0098fb8820b26b401a88a8815302a445484bd0972129c5ea8bc720562eb2054c49501520a3c5ea40a9892a12c425b84a517162f1c5d6810506e607fc0b240a3804e044c45f409993f6239c039895280bb0f946198193016a0172032c5e714d100ee03280130ffa0bb401d4069896e0482032c9ad0ff5018e01a8d22807b00d442c403b807626b404c803b104e26b405187fb00d20a3c4d684c509a212540318e5b007a0432031c06500c61f8c3ea80a90fdd00f612f8f9b007a1f4c8ac87dc807b019403180cd1f1e00f43f487550dba0d3a086c06500c61f943eb880b015322141a740a38076209c14784d1099626b40514069851e26b426584d100d2028e01a87d880d30a3c24a84d1098a26b4034803f0fa6026612f90d280d30c6403486d70e9e02640678445084e00d43ed409990b240d43fc406980ca018c1a791bd02f900ee01d881d104e26b4147849500ca02640518069006a1f6426087db020e10b428a84e50ec61d6c756811e80d31fec03480651eea1d8c3a7828f092a3a4c7c78a01019e1f4c18f80a88147026401a87dc8133206c14784cf04be3a9c08d849500ca01a4031810d0ed21b7404c812f10223a4c1a780a31cca1f9a097c28f099e204c28a842d1d4e0a3c267810d0ec61d6c24a806500d23a4c1aa9099103e3ab44044099821a1d8c3ad87f90fea1fdc28a8099023f172c40f410d80ca01a47ba8e4b102100ee0328063104e0a3c4d6803f007628b43f08ea7099e20544038b9304be1a4483a85010fd620341a78e9712e100ee01f89ad021a00ec83a87ec821b097c34892370a021fec409828f092a019403180cf069e1b5c3a784491fae028e0518ea70153047c3eb40a38146202a01fc9ad006900ee4d6825e806b00d417582f3007e04bc054803b0a5a046c0868071039e1d12097c03b006a0bac179803f0b963b1c334812f0242058451b412f806a0bac097416194660bec50b403b823600ec01a82eb05e6174401f403582c2046c01a416182361744013415b9d3e3ad406f801302b5024e410809280431784010830882bb009481b8d1882af149451d413996ea46945a341278976254a078c12701e21004217848c824f049c0784133a39e3b7c08886ff031504be4d68a3a825b0f6c21141299e1e004c8a54127885e0872092c2e9004d023618a808c823f0d64083411385da00ca083c9ad010e2162082c53d0019040e7a7821481bb004c44140b7816e037207ec01f02c103b6060883e80cf193403340eb8be244f2073c5e903dd035623986b881a30a1c2f6887c8197081c8d2800c810f021c0098a60810f0a8417481210be6007415a85cf019611040688f7b1f7e060c3228669092a15e459981f51586253c04340d185da2d3a065c1210b9e032c90d811e819704842e782eb05d217cc0658ebf10c9032e09085cb0026228c0898ab2818b172408940bb8b9e1c7a04fc29504f2)) (q (ReplayFast.packedGroup 6 0x4694341809702da02bc00583b503123e4c2ac860100861e2c01680750072056c576418d83423f2a09cc5e5242e04e20abc3b500450336066807302ad04ce6a38d4103b23542042c085012a04cc16289ad0a4104ce04289ad0266058604180cf019504ce04a80d4810b031c8fe86310a1207240f085510592434c04283e1098a03ec01b801302660582042c013018e47f428481c903c2154431890d307c2021400d8835006e06347f381610b9607b62e8888a83c3000c0a1c01d00f50256082809503c103260648142812b041404a807a8193032409441eb83d6041c0ea8c6a83d731940818db083d3067c03340eda09203b20f3c079033e116a0f1c0dd0a2a02da0f0c27d00f5021e1d6808683bf0eac04341dd8762021a0ecc383010d07561c6808683a70e2404341d18722021a0dfc399010d06f61d0808683770d5c04341b78752021a0dac36f010d06c626f83c2815313d405441af89f202a20d6c3bf0151069e29480a8834b148c054416982d202a20b3c1670151068e21f80a88343140c054419f89fe02a20cbc4fd0151065621b80a8800f027c003408d8cae0232092c03502490646608853e81df0114077418f802648120b2c411010d026632b80991801026e04d816481873374061401780160622003c007002d013e003804e8133001c04c4127800e049a0b0c00702c1062e00388be8273001c09c4189800e2fba0c3c007055905ae003816a830b001c0f84183800e0b620bfc0070fe105f60038466811f001c047417b800e092a0bbc007207505d60038af482cb001c4d5415f800e20920abc00714d90546003898e8287001c4fd413f800e2de2097c00716d104a600389148243001c4964113800e26ba076c007134503ae0038bf681d3001c5be40dd800e2f9206cc007155d03560038ba6819b001c4b440cb800e24ea061c00712a5030600388f88137001c05d8b748047001c5fa400f800e0a6c5d3800f135a020c14a8089062a092c57a8b47004602c2044c0071365008e003829b174e003c12585ff0b8e02244d680830cae2bd414a8b470f92008c3a7809d0ab6171c0978d75015208a41cb91f88113001c14d8ba7135a020c32b824b0bfe2bd414a8b4701361f24386874f0b8e156c830800f016202243ba8355088e109c05b837f22bd02de0038bbe8113001c0fa8229057e35d4044400f800e0a6c12585ff20c2156c2e389ad01060a5406380cf019a24ec45f81c5016e082c11a82291aea003a05bc5c71e4e1dd434785f909e102c632b87c90e9e1c340e680c3223d022615084968107001c51e407f823245dc185407b800e059203cc431015101be5d080651749001e009800680d3185c054406789e602a202cd0bb0151007600e828e80930d6404340478932021a021c993010d00e632b830f0f8500ae2618f528043102c043401d89a21744011401580b2021a008c10b090e079a006c5010151001e003921d05e1001e06089ad010e09740038011002a0084006801d0072055c787865f005500e6176802b0bce2ab2015cf0f0c7203a453d90090ab60d54402401d84ba0bc451b8a8d01da0bb433c8a75152e2a943de84110bde1de4256804312c900364d68015010e0304003801104ba0bc4153800d01d200ac00e8a368057001c15380e905e200342858363135a008400a85f9018200ac1768a3b00de01a2015c007054e03a4178800d135a005404380c10022097440b402188ca001a00ec2ed12ca3e145524015800e12540a8803880231194008849502a20362008c2f10106002c0658279048e00540088a3b062e1ce200aca3705da08fa008c5950dce2a8a006c1130161001e17889ad0cea00341038007003a01c403d89ad0cea0bc40068007003a081c211885f04ba030404380150021007628286910ae23f7c00e4015896e2342008c9d31e1e04a407490ed01ba29bc2e384c3081a38da003c00d05e2008480789ad001a082c10381ff05e2005403880110042217c21180870182037404480d9064a00d433a804909a6053c5c8847d00560cec00383010b8e15cc0af80e9023a01ec787402b9ec24622008d0db016e47d2003c087021611fc23c847d027e16bc00880eb070e3d54920819b0602001c03f802a804300341038015135a108c043807101ba0084178820b0cea011c3488263066a08dc11a8e8b0a22178418283a309d6134c0a18379212d011e1788087135a03040068207002a01c406e84230042082c04480d903fe19d434883390a2239f403c8d9500ce04842698143086e011c42d855b0cda035418e40478cea0054269800d040e021c21189ad10be03042b3822d0ae6035441b804681ab03541808d66824307fc105808722fa0e8c2b9889302130de4012406784720422010c00d0416081c038808905e2021c06c80c1135a19d434785750ad615c403380211cfa0484084c22b029a39a46858dfb1bd237d40848d8c8243003404381ff041619d41d185af10b60dfc2694021810e098c19a823500420e8c2d784d307f63d8a033c087067a08d402485af09a611f46b380b7029d0056006820705e203044d68675010e005434785750ae200740e590271cfa08d403383f907e60fd42c49187146d019e0438551080216ba00ac00d040e0bc486989ad01ba048432681cb0d2239fc27e833d00ce448c00a412185e226b400690d301ba) (ReplayFast.packedGroup 6 0xe02780770086050c8138003054a008c143800f0812195c02680150c3e01943cf404f862a02ba026c077243a03aa01dc015016e020c04e8364802b008c2f580150076013402d80c2809b03cc044403b804617ac00a80bb0111005601185eb0076044c02686890d16002c00a404d8076015a025d081247a00e201dc5e7004500e60da817303bd00b60c181732025005e3e28779018e005c3e28741018e01e40cf81e708be12541aa8183208e0f3c0bc83b30242012c0334017881e499c0528016805706bc1fe80a8802f01e40cf91de802b02ec07580230bce056c12382788013002400a8071091201ea00ac01100020ad403a8009002e02bc18a865700e21a3c00a80230d0617e409c87c5007e1d9c0c584c7038e153c289872b01d100560ca81a502ce02a2004c009243a01da004c0eb0026004415a808b0002004401581750112002432b82b502d617bc3e4870d01aa036417584290542062c15f81f5002a06243098022801305d40088657056a05ac04485ef0f921c34015800100120354065815f01b2037401a82a103160afc0fa81f903ee00540c481731ca605947f881cd05c2404c56d819b036606ec2158603007500ae0088001056a058406a401580be1d0415a816b019602c49248775092a1a3c2fc8355054603a405180dc802326b40414009832e069407d807a8003005401c802d09860134133868f06d200042bc85c11ec1000600a802d04ce0d84261801100020ff405e40019d6a00547d790210056108c0c18039005a099c026819f06c2002474f8001040e40fc68480111b1226b40b58c0f0236118c7188023015a05fc34283b5025204fc0978151026a3f0c144806d02c63a82008c10b0665002600a802d04ce3a7c7d78207207e3ad4015817f06c2130c8108183084626b4199816b0132042c0048d21031205cc0754009802a00b413383551d6a40847d7802b030602e2000c015005a099c1b083691d6a3a7c261803920423ebc01581830846004c2178d53009e353c0e88d45001234cc02880111a2a081c7b3800105a203340604051802a00b4026868f098600e42bc85c1021d013e61f8d4f036e354a022cc3f1aa604046a240399d6a005401c804d00f500e675a8015007215cc0224039833e143434785b11d6a00548108faf0056060c2118171135a014401c804f012e023c1338d13004606c41da887f1a0201cc0934097802a3ebc75a80e8811f013c2d8805100723ad400a89ad0d1e00ac7d79021011e28ec04b91390225025e0c1842300e6000415e8cf2811f0d5475a8015135a067c34290211f5e00ac0c185ed011e28b432b831701da3f0c14383cc811f3ad400a89ad033e1a1428690211f5e00ac0c18423011e020c1e68657062e0342047c68502d6026404b404f9d6a143406540398a1a3ad406580151f5e143475a89ad0d1e05c40cf802b204202cc7d48267092a062c92480230362062401c808f009e1a840644039802a067c75a90211f5e00ac0c184230072352a059c0150a1a3ebc797409782ae1e12028c9ad1d6a022a015c5cf002a3ad4015804584ce01ea015ceb50056130c03d402b802a17cc90883691d6a01ec015856d01a6054c2f9921106d23ad403d802b021617cc9088332805707f42af85c10049005675a807b002a00ac1b080d706660114028802d0986146c914405180a2203c016405180a23ad406f8eb500a2039404540519d6a00fc0c584c3008a014492684010385014675a8045007e062c26180b30306108c217805102aa089406d8405080205ec04b40db81ae130c75a842f208a02f420181e9068205ec7198d9709c238f2028ceb5008a00fc0c584c30a3600540598183084600ac1b0835501ae038c4d6805100263d9c012814102d605fc04c80b90916348400481f3048e056a05cceb5034e1a143e280230e82039c07440b383960452028ceb51d3e01ea022c013008a3a7c76f404580263b7c07180b31ec200540098edf00560d84071813d098601140598eb5085e014481b8593044a1214243834122fe0fcc1ff817b01c2060c04bce21195a04c471c40519d6a008c00a80131dbe00ac1b080e3027a130c02280b3085e0144313815d090a121c81f80590362025c07480cb076a01cc6818c23026233f204bceb50111014601583610c510116009880f1dbd00b675a807a802b004c217868f0a1a115c229801510c202e4322855f082e036c0784015802a02cc22b868f008a00b47b08576805b005428680131e76067c34284570a16141475a85b1040e345c4d6816b076e173c2e382370306108c0bf8189067a0264091817d005a18040114015802a114c28d84570d1e44d200ac50d033e1a3c22b84530a3615f40b685050a1605dc211905d0aee014411c8237002a0cf40e780d70211014675a801308a6146c0bb850b02fe143468b819f0d1e115c2be85050846060c2bb8685030a01440728099012e08e43e281550ef206a429d8513249a182a028c18b047201420bbc4570c6905b600f927503c9048e0bb84230132369c63381231fe2025a0adc18902b6008a076c0ed025d005e00b90d682b705ec0ed40af802e0222021c01700e100b63428183202605b200bc1391f12016c0118083002e06347ec802c802f0cac00b4039876a03a200bc63100b6469400b858102f6183421181831faa12bc26e8e38805b))) (q (q (ReplayFast.packedGroup 6 0x6ac0d980528037004c011802b029e006c4454027800607d40098023005600b200bc00303ea004c011802b002e009c016c03b029e006c0f640278006002406781f50052007401589ad0002001c33d86450af200bc2fc812d0a32345200bc0030ba200f2008c0031d4e004c000801d004600ac004828f092a00d45c9892f0ba23b1c32c802700760044224874b0eae00b40a780f9008617740fa80168087000c009801d0046002414784950c820a8453e859708e100b6001828f092a00d4000801d17263a9c2e8802700760044224874b0eae004c763865900560c94497811b004600244d6851f00360e0444581eb03ea03bc05385dd015619041508a7d0b2e3b3c2384011804600ac4d6800106aa06fc08f801103ae3112013c0030ba200740008b9300523a9c0098023005626b401680430a3e006c1c0888b03ea01341aa8049002a108c5b18b6702e6009a026c003005600744978001172600d40148ea70026008c004828f092a11242ee875105421cbc53e8a9500722a62021c14f007b000c0098fd30cf619247538fe700fd00b600180291d4e0a3c0a580030ba2000c02a801d00460a3c24a80430ea200b43978baf17ae00f40da8355010d010e001801d00022e4c01a828f092a11241aa803c805b000c00e803500460a3c24a87510e5e2f6c0b98d5303ba00b4211403b80060074766867b0c8a00ec0b2813b0086403c2bc40438bf22daa01dc0031d4e0a3c0a581451d9a00a400e8be3000600f41aa867b0c8a004c0158009051e1254000802100762a0c4908b8116ae010615085f92346177201ed00f005d00ee0018021007619ec32c864500260004011828f092a0d5482b803d118a2d4c53b8d110bf20b442bc822b1a6100f601e81b517d900f637485331a5100ee19e803502ca0a6c01bc02b001200045d280cf127100d6042802b001200045c980cf125d007e00180010012195c14784951fe22e4a00dc9ad0002006c00f80f48067198c3008559036a06e2015c0030056072400081c50d3100ae19e802b1e9a0104019829500e100ce00189ad00020b14095402b867a0a540018f4d051e00ac01b81371ed201c2017c0030bb619ea015c0030002172c2e891c7002f222c0ce80fc8013005c00480298052000a004c02b0006172c4d68017058a28b40008009141100ae4d6800100560124504402b935a27f401189ad00022824015802d86aa00560018ec70ba20052015c9ad000a00740048a2c803b00740014009800600241478495135a285c51d8a3302ca012a014c0f70189005e4d6803c8013000c4d68035006500060008009002e00b41b1903e8003000c1478017099e04140008ec5002600a44194001935a00d400b8363005e0002014c0030b96174c317400180060a3c26780090002005c2e5905708aa04143a28703107601ac6a28cff02f236aa00bc0030ba200bc19e8003005e19ec32385cb00120a3c4d684cf020a000414d80291e02018403e82351e1602fc034803502de108c3818017026636e4683925d1b9d00a6001829b005e19ec323907b051e133c0828001022e00a403490ad1a1e05bc2118703005500a6001867b0c9241ec01685cb00120a3c4d684cf012200a444583331cfa02d4185402f8006002414784cf020a073a016c00300120a3c2678105039e3f4a015c093002e00b2008c011020606fc0ea8c8a8023004464981d9193d009e70f81d31955004608f81071c1500260018105063e000c082802b00123f4c03840098006009c2868011000e19ec323845f051e26b426781050002051c004816f006a005c381802d9c2238ec0de8ca88057000c2868011000e19ec323845f1d2a41ec14784cf1e1618ba013c003020a0c9c0018007020a00bc21140118a1a1a44001850d00020a3c267856f20f6045c22a89ad020a3a5482b8ec50c5e04b4016802b067208a4001828f135a133c01a802710b200ec00881010206351415e8dc8802300441678e03020e37fa015d279253a00aa01dc003051e133c01389ad006a00040358c51059e3222016c003051e15bc2678ec50aea0902015c19300ba0f1a011c5cb0005005e6d188b0802b191485e40119b02041c6c4400f8b8a000a005c28f000500160028002800f1744001c07700060254003400980f2067c0c0805907fa06ba003c0070016003a003c043243a26b4001800102d6001c323801502fe004401181750f8a1d0405b80dd01d603a404480cb0efe01cc1d983b5033e06bc00b8159001100464d68010802b000c153800e800f003c001855b0b8e001c10581ff002a484472890370ca100560078003054e010c00381ff041607d44d6816b00261a3c2ba81750006020c074808901b216fc04682a1018e4642003c00f0b8e000c153921d002a26b4021816b24921dd4347842303060d541b483610e2e40fc0118175013208843e280e90e82039c03c8006802b000c153817e8023195c041400fa43a01ec008809b001e05ec30680030312010c0118683135a03fc009814102d600b40754011801e05ec30680030002010c2858363101e17e41008eed040e082c05080d7004a02040d681e302de061c714400f812a000a004c319203d001e01281690055000e0088007062e000a003c077001205d432b804d002a001a004c003056a035400481750075000e00180ca800f1eb43c880070045) (ReplayFast.packedGroup 5 0x1c01385790c8a0052013c01d000a00462fc8010802f001c00b802d004d00be00d85b2802f26b40198007001626b400b402d805a005200bc02f024900460088423002e0022010c01102ca28ec55682e9004100ce54382e9142d000e08c8003022100c628a801080073a9c001400180020c8a017c4c9000500b633480028057199c001402780022bb200fc0011491006e000829c8013000c00f801b021a002200fc0030b96000c4d68005003e009c1748a3b003628cc0b98ea70ba2285c02381b50096387c1aa8049038242f44fe40278006172c00185d10056011c231802700262a8c0da804b02e6387c1aa8049038242f4537402b80262a1c014d24b0005009e00980051559007e00180050042174400f402180022c4200fc0030002006c011800b09922bb42678ae1084e26b4248849500262c1c52689d9036a012c0b982a11c3e0d5402481c1217a2ddc60880328037000c00089ad007e17440928876802f05948b540158cf6000a008c9ad0002063c5164009800226b4009901a8003000c000801d0d32000400a8029174a000c04f8009003a000400a8b93004e0c5c00881a9005205945ce902f003d00560018029002600ac004828f092a17447638645002a0d5400b801b12722ab40208b7a8037000c7538023002a415c1aa85d1051e00440a4801d003600d45ed8bb302e606d46a4401b800600440d48ea700120a3c24a81650332006a00bc0031d4e008c00a905706aa17441478011029205340148013003a002400083c508462f0c44581f5002e04ec0268045019e006a00bc003005200741e28423051e00440a4814d17c600dc0108044802b000c7638649013e17441478011029a004c01180fd049e216c19a83048023000c00b801100920d547538003002600ac004828f092a174400a802f122e2d6c53781f504110046001801706aa00447e9802900020074011802b135a00c40168165173a2e6c0b985d1002a108c4378190805b000401c4017805a000400b803980522e92016c0030002005c7538b85000600440b2801700023f4c4d6802b006200a401180090cae0a3c24a8b9b007201bc3964027800200ac48e4017800600440148ea70056005c49c801b805605944928003004600ac1478495009624c200bc003002e3f4c01480130012195c1478495246a17743a7863d05422ab414c896a802f000c2e88003002e07d40158009051e125433d864505720af42bc85e5023a073200bc017000600241478495246a1d4439780cf03ea00447e98029003a008c00080f9004e001c33d8645003601540a5808706da15e4017833d025a0674306824f045e34ac0318d371a66)) (q (ReplayFast.packedGroup 2 0x4692811880070004005814500c2006400140018046005c003801d0002118c00280110c0d0006016800b004e082c3b5822b046a07fc00b8007000a00740108009084600041fb83f307f20b54012800d006224646f58da1003d003600681a300cd008600e8005135a0082016c027040e001c002802e804f) (ReplayFast.packedGroup 1 0x26001401480070002000c1218241040e006a000c001001e000401580148003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28328 : (runProg 6 (evenMask 217) (s28328,get4 s28328 0) p28328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h63 h64 h79 h84 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z897 114),Z5375,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6081,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z2826,Z7781,Z2826,Z2826⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4845 u100 100) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),(R Z5477 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,Z6822,Z2230,Z2230⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z515,Z4988,Z515,Z515⟩,⟨(R u93 Z1485 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2382 126),Z7022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨Z679,(R Z5251 u100 100),Z679,Z679⟩,⟨(R (R Z1815 u67 67) u100 100),Z5758,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2613,Z7276,Z2613,Z2613⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4711 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5395,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2070,Z6723,Z2070,Z2070⟩,⟨(R Z2904 u64 64),Z7826,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4875 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5500,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6868,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u28 Z549 28),Z5026,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u93 Z1580 93),(R Z5665 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2427 u39 39) u63 63),Z7064,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),Z5295,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨Z2657,Z7441,Z2657,Z2657⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5432,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7852,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4921,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5596 u100 100),Z1322,Z1322⟩,⟨Z2271,Z6890,Z2271,Z2271⟩,Z3415⟩,⟨⟨Z577,(R Z5196 u100 100),Z577,Z577⟩,⟨(R u1 Z1666 1),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z7149,Z2485,Z2485⟩,Z3677⟩,⟨⟨Z783,Z5324,Z783,Z783⟩,⟨(R u103 Z1908 103),Z5818,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R (R Z2692 u20 20) u50 50),Z7494,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4810,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1101,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1101,Z1101⟩,⟨(R Z2188 u122 122),Z6777,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨Z479,Z4945,Z479,Z479⟩,⟨(R Z1390 u92 92),(R (R Z5616 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2310,Z6924,Z2310,Z2310⟩,Z3470⟩,⟨⟨(R Z625 u29 29),Z5215,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u114 Z1746 114),(R (R Z5731 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 Z2547 121),Z7189,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R u65 Z840 65),(R Z5355 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,Z5850,Z1966,Z1966⟩,⟨Z2743,Z7615,Z2743,Z2743⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4511 u63 63) u100 100) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5381 u63 63) u127 127),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z2030,Z6639,Z2030,Z2030⟩,⟨(R (R Z2851 u39 39) u63 63),Z7799,(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4850,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1186,Z5481,Z1186,Z1186⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,(R u62 Z3188 62)⟩,⟨⟨Z522,(R Z4993 u100 100),Z522,Z522⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5647 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7029,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨Z696,Z5261,Z696,Z696⟩,⟨Z1822,Z5766,Z1822,Z1822⟩,⟨Z2621,Z7285,Z2621,Z2621⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4734,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5400,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2089 57),Z6729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2925 u128 128),Z7831,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4882 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z6875,Z2252,Z2252⟩,Z3357⟩,⟨⟨(R u28 Z554 28),Z5034,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1612 28),(R Z5672 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u103 Z2438 103),Z7075,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3651⟩,⟨⟨Z758,(R Z5307 u117 117),Z758,Z758⟩,⟨Z1838,Z5793,Z1838,Z1838⟩,⟨Z2661,Z7468,Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4787 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),Z5438,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2162 u46 46),Z6749,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨Z452,Z4928,Z452,Z452⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5600,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2278,Z6895,Z2278,Z2278⟩,Z3428⟩,⟨⟨Z585,Z5200,Z585,Z585⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,Z7156,Z2493,Z2493⟩,Z3696⟩,⟨⟨Z800,Z5342,Z800,Z800⟩,⟨Z1928,Z5830,Z1928,Z1928⟩,⟨Z2697,Z7547,Z2697,Z2697⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4828,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z5460 u117 117),Z1118,Z1118⟩,⟨Z2200,Z6789,Z2200,Z2200⟩,(R u121 Z3047 121)⟩,⟨⟨Z485,(R (R Z4951 u63 63) u127 127),Z485,Z485⟩,⟨(R u28 Z1395 28),Z5622,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2320 u46 46),Z6938,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3475⟩,⟨⟨(R u93 Z644 93),Z5220,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u114 Z1758 114),Z5736,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2592 114),Z7200,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3741⟩,⟨⟨(R u65 Z849 65),(R Z5360 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1972,Z1972⟩,⟨(R u62 Z2780 62),Z7628,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4555,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z910 114),(R Z5386 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2047,Z6683,Z2047,Z2047⟩,⟨Z2884,Z7809,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4858 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u20 20),Z5486,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2240,Z6859,Z2240,Z2240⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u62 Z1515 62),(R (R Z5651 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2396,Z7046,Z2396,Z2396⟩,Z3585⟩,⟨⟨(R Z703 u94 94),(R (R Z5267 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1826,Z5772,Z1826,Z1826⟩,⟨Z2636,Z7300,Z2636,Z2636⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4740,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),Z5410,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2115 121),Z6733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2930 u128 128),Z7835,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4888 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5587 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2256,Z6881,Z2256,Z2256⟩,Z3376⟩,⟨⟨(R u28 Z558 28),(R (R Z5050 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1623 28),(R Z5678 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2461,Z7100,Z2461,Z2461⟩,Z3658⟩,⟨⟨Z771,(R (R Z5311 u63 63) u127 127),Z771,Z771⟩,⟨Z1844,Z5800,Z1844,Z1844⟩,⟨Z2666,Z7472,Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5444 u100 100),Z1076,Z1076⟩,⟨Z2173,Z6757,Z2173,Z2173⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z462,Z4934,Z462,Z462⟩,⟨(R u28 Z1349 28),Z5606,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2287,Z6899,Z2287,Z2287⟩,Z3445⟩,⟨⟨(R Z595 u92 92),Z5205,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1703 65),(R Z5713 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u128 128),Z7164,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3712⟩,⟨⟨(R Z807 u79 79),Z5347,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1948 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7559,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z3881⟩⟩,⟨⟨⟨Z266,(R Z4834 u117 117),Z266,Z266⟩,⟨(R Z1127 u94 94),Z5466,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2213,Z6799,Z2213,Z2213⟩,(R u121 Z3060 121)⟩,⟨⟨Z489,Z4957,Z489,Z489⟩,⟨(R u28 Z1401 28),(R Z5628 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2336,Z6943,Z2336,Z2336⟩,Z3501⟩,⟨⟨Z654,Z5237,Z654,Z654⟩,⟨(R Z1787 u39 39),(R (R Z5746 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u114 Z2599 114),Z7224,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),Z5365,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,(R Z5869 u117 117),Z1976,Z1976⟩,⟨(R u62 Z2792 62),Z7665,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4645 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z5390,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2055 u39 39),Z6714,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2897,Z7821,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4867 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5491,Z1223,Z1223⟩,⟨Z2244,Z6864,Z2244,Z2244⟩,Z3322⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5016,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1520 62),(R Z5660 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,Z7051,Z2408,Z2408⟩,Z3615⟩,⟨⟨(R u7 Z713 7),Z5282,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1830,Z5781,Z1830,Z1830⟩,⟨Z2648,Z7404,Z2648,Z2648⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),Z5415,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2123 121),Z6740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z7845,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),(R Z5591 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2260,Z6886,Z2260,Z2260⟩,Z3386⟩,⟨⟨(R u28 Z566 28),(R (R Z5055 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5685 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7145,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z779,Z5317,Z779,Z779⟩,⟨(R Z1894 u39 39),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2683,Z7480,Z2683,Z2683⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4798 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1084,(R Z5449 u100 100),Z1084,Z1084⟩,⟨(R Z2183 u122 122),Z6762,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3018⟩,⟨⟨Z473,Z4939,Z473,Z473⟩,⟨Z1384,Z5612,Z1384,Z1384⟩,⟨(R Z2292 u100 100),Z6910,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3455⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨Z1723,Z5723,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z7168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3718⟩,⟨⟨(R u1 Z814 1),(R (R Z5351 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨Z2735,Z7603,Z2735,Z2735⟩,Z4011⟩⟩,⟨⟨⟨Z290,(R Z4838 u100 100),Z290,Z290⟩,⟨(R u7 Z1137 7),Z5471,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2222,Z6811,Z2222,Z2222⟩,(R Z3092 u64 64)⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨(R u28 Z1410 28),Z5633,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2346 u125 125),Z6987,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩,⟨⟨Z663,Z5244,Z663,Z663⟩,⟨(R u103 Z1802 103),Z5750,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7267,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3762⟩,⟨⟨Z881,Z5370,Z881,Z881⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6015,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7702,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4457,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z899 114),Z5377,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6083,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z2832,Z7789,Z2832,Z2832⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4846 u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),Z5478,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6823,Z2233,Z2233⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z517,Z4989,Z517,Z517⟩,⟨(R u93 Z1487 93),(R Z5643 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z7023,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨Z682,(R (R Z5254 u100 100) u117 117),Z682,Z682⟩,⟨Z1819,Z5759,Z1819,Z1819⟩,⟨Z2616,Z7278,Z2616,Z2616⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R (R Z5396 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6725,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2911,Z7827,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z341 7),Z4878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z6869,Z2249,Z2249⟩,Z3352⟩,⟨⟨Z551,Z5027,Z551,Z551⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5669 u100 100),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2428,Z7065,Z2428,Z2428⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1835,Z5786,Z1835,Z1835⟩,⟨Z2658,Z7458,Z2658,Z2658⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5433,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2157 u46 46),Z6745,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5597 u63 63) u100 100) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2272,Z6892,Z2272,Z2272⟩,Z3422⟩,⟨⟨Z579,Z5197,Z579,Z579⟩,⟨(R u1 Z1672 1),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z7152,Z2487,Z2487⟩,Z3689⟩,⟨⟨Z784,(R (R Z5326 u63 63) u127 127),Z784,Z784⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5819 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u114 Z2693 114),Z7496,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4812 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5455,Z1103,Z1103⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,(R u57 Z3033 57)⟩,⟨⟨Z481,Z4947,Z481,Z481⟩,⟨(R Z1391 u92 92),Z5618,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u46 46),Z6925,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3471⟩,⟨⟨(R u93 Z631 93),Z5217,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u114 Z1755 114),Z5733,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 Z2548 121),Z7195,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R u65 Z843 65),(R Z5356 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,(R (R Z5851 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2744,Z7616,Z2744,Z2744⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5382,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z2041,Z6673,Z2041,Z2041⟩,⟨(R u103 Z2857 103),Z7801,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u7 Z304 7),Z4852,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5483,Z1197,Z1197⟩,⟨Z2237,Z6856,Z2237,Z2237⟩,(R u62 Z3192 62)⟩,⟨⟨Z523,(R Z4994 u100 100),Z523,Z523⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5648 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3551⟩,⟨⟨(R Z699 u94 94),(R Z5264 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1823,(R (R Z5767 u63 63) u127 127),Z1823,Z1823⟩,⟨Z2623,Z7286,Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5401,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2093 57),Z6730,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2926 u128 128),Z7832,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z387,(R Z4885 u117 117),Z387,Z387⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5506,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2253,Z6876,Z2253,Z2253⟩,Z3359⟩,⟨⟨Z555,(R (R Z5035 u63 63) u127 127),Z555,Z555⟩,⟨Z1614,(R Z5673 u100 100),Z1614,Z1614⟩,⟨(R (R Z2450 u79 79) u127 127),Z7077,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3652⟩,⟨⟨Z762,(R Z5308 u117 117),Z762,Z762⟩,⟨Z1839,Z5794,Z1839,Z1839⟩,⟨Z2662,Z7469,Z2662,Z2662⟩,Z3835⟩⟩,⟨⟨⟨Z87,Z4788,Z87,Z87⟩,⟨Z1046,Z5440,Z1046,Z1046⟩,⟨Z2163,Z6750,Z2163,Z2163⟩,(R u121 Z2961 121)⟩,⟨⟨Z453,Z4930,Z453,Z453⟩,⟨Z1341,Z5603,Z1341,Z1341⟩,⟨Z2280,Z6896,Z2280,Z2280⟩,Z3430⟩,⟨⟨Z587,Z5201,Z587,Z587⟩,⟨(R u65 Z1695 65),(R Z5705 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z7158,Z2498,Z2498⟩,Z3707⟩,⟨⟨Z803,Z5343,Z803,Z803⟩,⟨Z1931,(R (R Z5831 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u84 Z2701 84),Z7550,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3877⟩⟩,⟨⟨⟨Z247,Z4829,Z247,Z247⟩,⟨Z1121,Z5461,Z1121,Z1121⟩,⟨Z2207,Z6791,Z2207,Z2207⟩,(R u121 Z3048 121)⟩,⟨⟨Z486,(R Z4954 u100 100),Z486,Z486⟩,⟨(R u28 Z1397 28),Z5623,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2325,Z6939,Z2325,Z2325⟩,Z3489⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5221 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1760 u100 100),(R (R Z5737 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u114 Z2593 114),Z7208,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3750⟩,⟨⟨(R u65 Z851 65),(R Z5361 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨(R u62 Z2781 62),Z7630,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4587 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5387,Z917,Z917⟩,⟨(R Z2052 u39 39),Z6685,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2885,Z7810,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z314 7),Z4861,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1208 u20 20),(R (R Z5487 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,Z3318⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5005,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u62 Z1516 62),(R (R Z5652 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z7047,Z2401,Z2401⟩,Z3609⟩,⟨⟨(R Z704 u94 94),(R Z5273 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1827,(R (R Z5773 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2637,Z7302,Z2637,Z2637⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2117 121),Z6735,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),Z7836,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4896,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5588 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2257,Z6883,Z2257,Z2257⟩,Z3382⟩,⟨⟨(R u28 Z560 28),(R Z5052 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1630 u64 64),(R (R (R Z5679 u63 63) u100 100) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2463,Z7102,Z2463,Z2463⟩,Z3661⟩,⟨⟨Z773,(R (R Z5312 u63 63) u127 127),Z773,Z773⟩,⟨Z1871,(R (R Z5801 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2671,Z7473,Z2671,Z2671⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5445 u100 100),Z1077,Z1077⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z467,Z4935,Z467,Z467⟩,⟨Z1358,(R (R Z5607 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2289 u100 100),Z6900,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3446⟩,⟨⟨(R Z596 u92 92),Z5206,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1704 65),Z5714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u128 128),Z7165,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3713⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5348 u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1949 u46 46),(R (R Z5836 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u84 Z2710 84),Z7560,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3975⟩⟩,⟨⟨⟨Z267,Z4835,Z267,Z267⟩,⟨(R Z1128 u94 94),Z5468,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2217,Z6801,Z2217,Z2217⟩,(R Z3069 u127 127)⟩,⟨⟨Z490,Z4961,Z490,Z490⟩,⟨(R u28 Z1404 28),Z5629,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2342 u125 125),Z6954,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨Z655,Z5238,Z655,Z655⟩,⟨(R Z1788 u39 39),(R Z5747 u117 117),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u114 Z2602 114),Z7262,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3759⟩,⟨⟨Z859,Z5366,Z859,Z859⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7671,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4647 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5392,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 Z2058 103),Z6715,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2899 u64 64),Z7823,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4869,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5492,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2245,Z6865,Z2245,Z2245⟩,Z3326⟩,⟨⟨Z546,Z5019,Z546,Z546⟩,⟨Z1553,(R Z5661 u100 100),Z1553,Z1553⟩,⟨(R Z2423 u39 39),Z7060,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R (R Z5284 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R (R Z5782 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2649,Z7406,Z2649,Z2649⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),(R (R Z5416 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2125 121),Z6741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z7846,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4901,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),(R Z5593 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2261,Z6887,Z2261,Z2261⟩,Z3388⟩,⟨⟨Z573,(R (R Z5056 u63 63) u127 127),Z573,Z573⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7146,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3672⟩,⟨⟨Z780,Z5319,Z780,Z780⟩,⟨(R Z1897 u39 39),Z5814,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7481,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,Z3862⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4801 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R (R Z5450 u100 100) u117 117),Z1088,Z1088⟩,⟨(R Z2185 u122 122),Z6763,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z476,(R Z4940 u100 100),Z476,Z476⟩,⟨Z1386,(R Z5613 u117 117),Z1386,Z1386⟩,⟨(R Z2293 u100 100),Z6911,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3456⟩,⟨⟨(R Z620 u29 29),Z5212,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1735 u50 50),(R (R Z5724 u63 63) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7169,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3719⟩,⟨⟨(R u1 Z817 1),(R Z5352 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,(R (R Z5846 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2738,Z7605,Z2738,Z2738⟩,Z4015⟩⟩,⟨⟨⟨Z291,(R Z4839 u100 100),Z291,Z291⟩,⟨(R u7 Z1139 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,Z6813,Z2223,Z2223⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z500,(R (R Z4965 u63 63) u127 127),Z500,Z500⟩,⟨(R u28 Z1413 28),(R Z5634 u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2347 u125 125),Z6988,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩,⟨⟨Z666,Z5245,Z666,Z666⟩,⟨(R u103 Z1803 103),(R (R Z5751 u63 63) u127 127),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7270,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3763⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5371,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6029,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7728,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4485 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),Z5379,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6325,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z2849 u39 39) u63 63),Z7797,(R (R Z2849 u39 39) u63 63),(R (R Z2849 u39 39) u63 63)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4847 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),Z5479,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2234,Z6824,Z2234,Z2234⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z518,(R (R Z4990 u63 63) u127 127),Z518,Z518⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5645,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z7027,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨Z683,(R (R (R Z5257 u63 63) u100 100) u127 127),Z683,Z683⟩,⟨Z1820,(R (R Z5760 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2619,Z7283,Z2619,Z2619⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4729 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z958,Z5398,Z958,Z958⟩,⟨Z2083,Z6726,Z2083,Z2083⟩,⟨Z2914,Z7828,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),Z4880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5503 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2250,Z6872,Z2250,Z2250⟩,Z3353⟩,⟨⟨(R u28 Z552 28),(R (R Z5028 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1606,(R Z5670 u100 100),Z1606,Z1606⟩,⟨(R u103 Z2429 103),Z7066,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R (R Z5297 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R (R Z5787 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2659,Z7461,Z2659,Z2659⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4783 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5435,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2159 u46 46),Z6746,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨Z436,(R Z4925 u100 100),Z436,Z436⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5598,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2274,Z6893,Z2274,Z2274⟩,Z3425⟩,⟨⟨Z581,Z5198,Z581,Z581⟩,⟨(R u65 Z1689 65),(R (R Z5702 u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z7153,Z2489,Z2489⟩,Z3690⟩,⟨⟨Z796,(R Z5340 u100 100),Z796,Z796⟩,⟨Z1924,Z5820,Z1924,Z1924⟩,⟨(R u114 Z2694 114),Z7508,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4826 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5457,Z1106,Z1106⟩,⟨Z2194,Z6786,Z2194,Z2194⟩,(R u57 Z3034 57)⟩,⟨⟨Z482,Z4949,Z482,Z482⟩,⟨(R Z1392 u92 92),Z5620,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u46 46),Z6927,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3472⟩,⟨⟨Z632,(R Z5218 u117 117),Z632,Z632⟩,⟨Z1756,(R Z5734 u117 117),Z1756,Z1756⟩,⟨(R u114 Z2589 114),Z7197,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3738⟩,⟨⟨(R u65 Z845 65),(R Z5358 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,(R (R Z5852 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2772,Z7625,Z2772,Z2772⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4527,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z908 114),Z5383,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2042,Z6675,Z2042,Z2042⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7806,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4856,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z5484 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2238,Z6857,Z2238,Z2238⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z529,(R Z4995 u100 100),Z529,Z529⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2393 126),Z7037,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3566⟩,⟨⟨(R Z701 u94 94),Z5265,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1824,Z5769,Z1824,Z1824⟩,⟨Z2632,Z7288,Z2632,Z2632⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z7833,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6877,Z2254,Z2254⟩,Z3372⟩,⟨⟨(R u28 Z556 28),Z5040,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1617 28),(R (R Z5676 u100 100) u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3653⟩,⟨⟨Z769,(R (R (R Z5309 u63 63) u117 117) u127 127),Z769,Z769⟩,⟨Z1840,(R (R Z5795 u63 63) u127 127),Z1840,Z1840⟩,⟨Z2663,Z7470,Z2663,Z2663⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2164,Z6751,Z2164,Z2164⟩,(R u121 Z2962 121)⟩,⟨⟨Z456,Z4932,Z456,Z456⟩,⟨(R u28 Z1346 28),(R Z5604 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2281,Z6897,Z2281,Z2281⟩,Z3441⟩,⟨⟨Z590,Z5203,Z590,Z590⟩,⟨(R u65 Z1700 65),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),Z7161,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3708⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5344,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1937,(R Z5832 u117 117),Z1937,Z1937⟩,⟨(R u114 Z2703 114),Z7557,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3878⟩⟩,⟨⟨⟨Z261,Z4831,Z261,Z261⟩,⟨(R Z1123 u94 94),Z5462,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6792,Z2210,Z2210⟩,(R u121 Z3058 121)⟩,⟨⟨Z487,Z4955,Z487,Z487⟩,⟨(R u28 Z1398 28),(R (R Z5624 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2330,Z6941,Z2330,Z2330⟩,Z3498⟩,⟨⟨Z652,(R Z5235 u100 100),Z652,Z652⟩,⟨Z1765,(R Z5743 u117 117),Z1765,Z1765⟩,⟨(R u114 Z2596 114),Z7210,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3754⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1974,(R (R Z5867 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u62 Z2786 62),Z7631,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5388,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2053 u39 39),Z6695,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2888,Z7813,Z2888,Z2888⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4863,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u84 Z1219 84),Z5489,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,Z6862,Z2242,Z2242⟩,Z3319⟩,⟨⟨(R Z543 u67 67),Z5010,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u62 Z1518 62),(R Z5654 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2402,Z7048,Z2402,Z2402⟩,Z3611⟩,⟨⟨(R u7 Z707 7),Z5274,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,(R Z5779 u117 117),Z1828,Z1828⟩,⟨Z2643,Z7303,Z2643,Z2643⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4743,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R Z5412 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2119 121),Z6737,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z7843,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4897 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5589 u100 100),Z1288,Z1288⟩,⟨Z2258,Z6884,Z2258,Z2258⟩,Z3384⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1640,(R Z5682 u100 100),Z1640,Z1640⟩,⟨Z2472,Z7106,Z2472,Z2472⟩,Z3663⟩,⟨⟨Z774,(R Z5315 u100 100),Z774,Z774⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,⟨Z2672,Z7474,Z2672,Z2672⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4796,Z141,Z141⟩,⟨Z1079,(R Z5446 u100 100),Z1079,Z1079⟩,⟨Z2177,Z6759,Z2177,Z2177⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z469,(R (R Z4936 u63 63) u127 127),Z469,Z469⟩,⟨Z1379,Z5608,Z1379,Z1379⟩,⟨(R Z2290 u100 100),Z6902,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3449⟩,⟨⟨(R Z597 u92 92),(R (R Z5207 u63 63) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1712,(R (R Z5716 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z7166,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3715⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5349,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R Z1950 u46 46),(R (R Z5837 u63 63) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2722,Z7598,Z2722,Z2722⟩,Z3983⟩⟩,⟨⟨⟨Z268,Z4836,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5469 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2219,Z6804,Z2219,Z2219⟩,Z3071⟩,⟨⟨Z491,(R Z4962 u117 117),Z491,Z491⟩,⟨(R u28 Z1406 28),Z5630,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2344 u125 125),Z6955,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R Z1790 u39 39),(R Z5748 u117 117),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u114 Z2605 114),Z7265,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3760⟩,⟨⟨Z864,Z5368,Z864,Z864⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 Z2812 126),Z7683,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4671 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5393 u117 117),Z943,Z943⟩,⟨(R u103 Z2059 103),Z6716,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2900 u64 64),Z7824,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5493 u63 63) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2246,Z6866,Z2246,Z2246⟩,Z3335⟩,⟨⟨Z547,(R (R Z5020 u63 63) u127 127),Z547,Z547⟩,⟨(R Z1574 u29 29),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2425 u39 39) u63 63),Z7061,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R (R Z5291 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1832,(R Z5783 u117 117),Z1832,Z1832⟩,⟨Z2652,Z7416,Z2652,Z2652⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4768,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5417 u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2126 121),Z6742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2944 57),Z7847,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4902 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R (R Z5594 u100 100) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2262,Z6888,Z2262,Z2262⟩,Z3390⟩,⟨⟨Z574,Z5193,Z574,Z574⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5689 u100 100) u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z7147,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3674⟩,⟨⟨Z781,Z5320,Z781,Z781⟩,⟨(R u103 Z1899 103),(R (R Z5815 u63 63) u127 127),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R Z2690 u20 20) u50 50),Z7482,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,Z3863⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4808,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1090,(R Z5451 u100 100),Z1090,Z1090⟩,⟨(R Z2186 u122 122),Z6764,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨Z477,Z4941,Z477,Z477⟩,⟨(R Z1388 u92 92),Z5614,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2294 u100 100),Z6912,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3458⟩,⟨⟨Z621,Z5213,Z621,Z621⟩,⟨Z1743,Z5725,Z1743,Z1743⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7170,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3722⟩,⟨⟨(R u1 Z819 1),(R Z5353 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1963,(R Z5848 u117 117),Z1963,Z1963⟩,⟨Z2740,Z7607,Z2740,Z2740⟩,Z4019⟩⟩,⟨⟨⟨Z292,(R Z4840 u100 100),Z292,Z292⟩,⟨(R u7 Z1141 7),Z5474,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2224,Z6816,Z2224,Z2224⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z503,Z4982,Z503,Z503⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5635,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2377 126),Z7016,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨(R Z677 u46 46),(R (R Z5246 u63 63) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1805,(R (R Z5752 u63 63) u127 127),Z1805,Z1805⟩,⟨(R (R u114 Z2611 114) u122 122),Z7273,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3784⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5372 u63 63) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6031,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u126 Z2818 126),Z7779,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4487 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5380,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u103 Z2024 103),Z6329,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2850 u39 39) u63 63),Z7798,(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4848 u63 63) u100 100) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1182,(R (R Z5480 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2235,Z6827,Z2235,Z2235⟩,(R u62 Z3183 62)⟩,⟨⟨Z519,(R Z4992 u100 100),Z519,Z519⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5646 u63 63) u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z7028,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨Z689,Z5258,Z689,Z689⟩,⟨Z1821,(R Z5764 u117 117),Z1821,Z1821⟩,⟨Z2620,Z7284,Z2620,Z2620⟩,Z3799⟩⟩,⟨⟨⟨Z35,(R (R Z4731 u63 63) u127 127),Z35,Z35⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5399 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z6727,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2916,Z7830,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z343 7),Z4881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5504 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2251,Z6874,Z2251,Z2251⟩,Z3355⟩,⟨⟨Z553,Z5031,Z553,Z553⟩,⟨(R u28 Z1611 28),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u103 Z2432 103),Z7074,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5306 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,(R (R Z5788 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2660,Z7463,Z2660,Z2660⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5436,Z1023,Z1023⟩,⟨(R Z2161 u46 46),Z6748,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),Z5599,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2275,Z6894,Z2275,Z2275⟩,Z3427⟩,⟨⟨Z583,Z5199,Z583,Z583⟩,⟨(R u65 Z1692 65),(R (R Z5703 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z7155,Z2491,Z2491⟩,Z3691⟩,⟨⟨Z797,Z5341,Z797,Z797⟩,⟨Z1925,(R (R Z5822 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7518,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4827,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z2198,Z6788,Z2198,Z2198⟩,(R u121 Z3046 121)⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨Z1393,(R Z5621 u117 117),Z1393,Z1393⟩,⟨(R Z2319 u46 46),Z6928,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3473⟩,⟨⟨(R u93 Z635 93),Z5219,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u114 Z1757 114),Z5735,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2590 114),Z7198,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3739⟩,⟨⟨(R u65 Z847 65),(R (R Z5359 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1971,(R Z5863 u117 117),Z1971,Z1971⟩,⟨(R u62 Z2774 62),Z7626,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4551 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z909 114),Z5385,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2044,Z6681,Z2044,Z2044⟩,⟨Z2878,Z7808,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z309 7),Z4857,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),Z5485,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2239,Z6858,Z2239,Z2239⟩,(R u126 Z3207 126)⟩,⟨⟨Z535,(R Z5000 u100 100),Z535,Z535⟩,⟨(R u62 Z1513 62),Z5650,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2394 126),Z7038,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩,⟨⟨(R Z702 u94 94),Z5266,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨Z2634,Z7299,Z2634,Z2634⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5409,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2112 121),Z6732,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2929 u128 128),Z7834,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4887,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z6879,Z2255,Z2255⟩,Z3373⟩,⟨⟨Z557,(R (R Z5041 u63 63) u127 127),Z557,Z557⟩,⟨(R u28 Z1618 28),(R Z5677 u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2459,Z7079,Z2459,Z2459⟩,Z3656⟩,⟨⟨Z770,Z5310,Z770,Z770⟩,⟨Z1842,Z5799,Z1842,Z1842⟩,⟨Z2664,Z7471,Z2664,Z2664⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4790,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5443 u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2171,Z6756,Z2171,Z2171⟩,(R u121 Z2963 121)⟩,⟨⟨Z459,(R Z4933 u117 117),Z459,Z459⟩,⟨(R u28 Z1347 28),Z5605,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2284,Z6898,Z2284,Z2284⟩,Z3443⟩,⟨⟨(R Z593 u92 92),(R Z5204 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1701 65),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u128 128),Z7163,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3710⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5345,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R Z1945 u46 46),(R Z5833 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7558,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z3879⟩⟩,⟨⟨⟨Z262,Z4833,Z262,Z262⟩,⟨(R Z1124 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6793,Z2212,Z2212⟩,(R u121 Z3059 121)⟩,⟨⟨Z488,Z4956,Z488,Z488⟩,⟨(R u28 Z1400 28),Z5627,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,Z3500⟩,⟨⟨Z653,Z5236,Z653,Z653⟩,⟨Z1773,Z5744,Z1773,Z1773⟩,⟨(R u114 Z2598 114),Z7222,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3756⟩,⟨⟨(R u65 Z854 65),Z5364,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,(R (R Z5868 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u62 Z2787 62),Z7639,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4619 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5389 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2054 u39 39),Z6713,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2890,Z7817,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z335 7),Z4866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R Z5490 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2243,Z6863,Z2243,Z2243⟩,Z3321⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5011 u63 63) u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u62 Z1519 62),(R (R Z5659 u100 100) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2405,Z7050,Z2405,Z2405⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R (R Z5276 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,Z5780,Z1829,Z1829⟩,⟨Z2646,Z7391,Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 Z2121 121),Z6739,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2938 57),Z7844,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4899 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),(R Z5590 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2259,Z6885,Z2259,Z2259⟩,Z3385⟩,⟨⟨(R u28 Z565 28),Z5054,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5684 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7113,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z777,Z5316,Z777,Z777⟩,⟨(R Z1893 u39 39),(R (R Z5810 u63 63) u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2674,Z7479,Z2674,Z2674⟩,Z3860⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4797,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R Z5447 u100 100),Z1082,Z1082⟩,⟨Z2180,Z6760,Z2180,Z2180⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z470,Z4937,Z470,Z470⟩,⟨Z1381,Z5610,Z1381,Z1381⟩,⟨Z2291,Z6909,Z2291,Z2291⟩,Z3454⟩,⟨⟨(R Z598 u92 92),(R Z5210 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1714,Z5722,Z1714,Z1714⟩,⟨Z2507,Z7167,Z2507,Z2507⟩,Z3716⟩,⟨⟨Z811,Z5350,Z811,Z811⟩,⟨Z1955,Z5844,Z1955,Z1955⟩,⟨Z2731,Z7602,Z2731,Z2731⟩,Z4007⟩⟩,⟨⟨⟨Z269,(R (R Z4837 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1135 7),Z5470,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2220,Z6810,Z2220,Z2220⟩,(R u28 Z3091 28)⟩,⟨⟨Z492,Z4963,Z492,Z492⟩,⟨(R u28 Z1407 28),(R (R Z5631 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2345 u125 125),Z6978,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩,⟨⟨Z660,(R Z5243 u117 117),Z660,Z660⟩,⟨(R Z1791 u39 39),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7266,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3761⟩,⟨⟨Z869,(R Z5369 u117 117),Z869,Z869⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z5872 u63 63) u127 127),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z2813 126),Z7686,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4707 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z5394,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u103 Z2064 103),Z6718,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2902 u64 64),Z7825,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5499 u117 117),Z1235,Z1235⟩,⟨Z2247,Z6867,Z2247,Z2247⟩,Z3337⟩,⟨⟨Z548,Z5021,Z548,Z548⟩,⟨(R Z1578 u63 63),(R Z5663 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2426 u39 39) u63 63),Z7063,(R (R Z2426 u39 39) u63 63),(R (R Z2426 u39 39) u63 63)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5294 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,(R Z5784 u117 117),Z1833,Z1833⟩,⟨Z2655,Z7418,Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4772 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5431 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z2128 121),Z6743,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z7848,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4903 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5595 u100 100),Z1313,Z1313⟩,⟨Z2269,Z6889,Z2269,Z2269⟩,Z3413⟩,⟨⟨Z576,Z5195,Z576,Z576⟩,⟨(R u1 Z1663 1),(R Z5691 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7148,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3675⟩,⟨⟨Z782,Z5322,Z782,Z782⟩,⟨Z1902,(R (R Z5816 u63 63) u127 127),Z1902,Z1902⟩,⟨(R Z2691 u20 20),Z7484,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4809 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1100,(R Z5452 u100 100),Z1100,Z1100⟩,⟨(R Z2187 u122 122),Z6774,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨Z478,Z4942,Z478,Z478⟩,⟨(R Z1389 u92 92),Z5615,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6913,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R Z623 u29 29),Z5214,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u114 Z1744 114),Z5730,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7181,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3733⟩,⟨⟨(R u1 Z823 1),(R Z5354 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1965,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1965,Z1965⟩,⟨Z2741,Z7613,Z2741,Z2741⟩,Z4021⟩⟩,⟨⟨⟨Z293,(R Z4842 u100 100),Z293,Z293⟩,⟨(R u7 Z1145 7),Z5476,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2225,Z6817,Z2225,Z2225⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z514,Z4986,Z514,Z514⟩,⟨(R u93 Z1484 93),Z5636,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2380 126),Z7017,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩,⟨⟨(R Z678 u46 46),(R Z5247 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u103 Z1808 103),Z5754,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7275,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3787⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5373,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6075,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2825,Z7780,Z2825,Z2825⟩,(R Z4423 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28328 ok28328)
