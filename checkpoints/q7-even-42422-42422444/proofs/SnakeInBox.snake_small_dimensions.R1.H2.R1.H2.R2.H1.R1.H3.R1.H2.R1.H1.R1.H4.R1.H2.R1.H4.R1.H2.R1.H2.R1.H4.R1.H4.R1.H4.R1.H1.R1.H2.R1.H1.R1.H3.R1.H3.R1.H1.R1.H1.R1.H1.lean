import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819738704393715736) (lf 118760812396566) (lf 90117)) (node (lf 88521223381137) (lf 1035911485232824344) (lf 88521223381137) (lf 88521223381137)) (node (lf 118211393151171) (lf 1035926877187407924) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 917604) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 94567329038380) (lf 1071984265401319456) (lf 112711552966797)) (node (lf 129205167038635) (lf 10469572636) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 954863183272247350) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 13691314252) (lf 8781559999676346351658) (lf 1220629)) (node (lf 3959873587) (lf 7527109343968265453608) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 116555749425224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195179) (lf 1044957168468213768) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 756688308335345688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 819749698234925100) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 981901275053113428) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 1044923084412551188) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 10201653272) (lf 118757590876186) (lf 1597587)) (node (lf 55528894275589) (lf 8486258964412544385052) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 954862084565925940) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171696) (lf 738667312957390860) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187975) (lf 12080701492) (lf 1044949473765752868) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 954848890963263516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412361) (lf 12214632502) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326217) (lf 7305631303900850290696) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626131) (lf 119856096378970) (lf 8191291214212866113584) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 918826690477129768) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564376788) (lf 126451354222664) (lf 14564376788) (lf 14564376788)) (node (lf 3211577) (lf 1044916486805815308) (lf 3211577) (lf 3211577))) (node (node (lf 18143888236557) (lf 7822239225953552613400) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819243169) (lf 11543314476) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 116556286525524) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457381) (lf 7674755343157132083220) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 10469212167) (lf 972891879056736282) (lf 1630343)) (node (lf 1384489) (lf 7527082315773431414812) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 1035926877858742324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 100064887078966) (lf 891820483057057830) (lf 2214731789)) (node (lf 7449485359) (lf 10469769244) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 112162668904506) (lf 6107603027) (lf 6107603027)) (node (lf 3293461) (lf 118756382916616) (lf 3293461) (lf 3293461))) (node (node (lf 84023517438318590189256710) (lf 1106020) (lf 8781587032269226901566) (lf 84023517438318590189256710)) (node (lf 16510279858) (lf 92365688406056) (lf 16510279858) (lf 16510279858)) (node (lf 120410617757850) (lf 981896875395989580) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457347) (lf 7674566187574735667212) (lf 3457347) (lf 3457347))) (node (node (lf 86321998758028) (lf 1053925882802536472) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1035922479141093420) (lf 15235342531) (lf 15235342531)) (node (lf 1108013067185963206) (lf 117655798153302) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3359091) (lf 127554086502422) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 92368037347368) (lf 7453340377673756033056) (lf 221195)) (node (lf 96768365985928) (lf 819740900531290140) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912724033677) (lf 102266795671606) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781943) (lf 972858892499451912) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 102263910498362) (lf 122060286967846) (lf 11879587985)) (node (lf 62125695672337) (lf 7895981175048344272936) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 126456320278586) (lf 1744981) (lf 1744981)) (node (lf 3522847) (lf 7453367386077380771848) (lf 3522847) (lf 3522847))) (node (node (lf 119307817394325) (lf 702645109585575960) (lf 1044949476047454278) (lf 119307817394325)) (node (lf 1531963) (lf 11275272232) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 13691027532) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391821) (lf 972888579582279692) (lf 3391821) (lf 3391821))) (node (node (lf 14966595743) (lf 963853889852588056) (lf 14966595743) (lf 14966595743)) (node (lf 13691822274) (lf 7896026217641687826484) (lf 13691822274) (lf 13691822274)) (node (lf 131407411962027) (lf 8053882976) (lf 131407411962027) (lf 131407411962027)) (node (lf 3416479) (lf 909823886718533654) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 954846693215076376) (lf 1071971067906097174) (lf 548871)) (node (lf 725166411895472272) (lf 128653061865496) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 963883583311200390) (lf 7822338320538517733428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929871) (lf 15436021862) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7453250307880231714852) (lf 7527046286980976582794)) (node (lf 1053944578930204810) (lf 918820092602056732) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040730831) (lf 116560447045686) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 7010456377123196321800) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 116557293158484) (lf 127557845729322) (lf 46732801122323)) (node (lf 12550840499) (lf 837761897721184296) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 117655797940296) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457325) (lf 5903624713299868942348) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 7822194189957278826520) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 7822257251347178405932) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 1053958868151566420) (lf 6778806307) (lf 6778806307)) (node (lf 3490139) (lf 118757188222996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 774704906874748956) (lf 1044928582373425178) (lf 2483101701)) (node (lf 11544101029) (lf 6641602571436743295004) (lf 11544101029) (lf 11544101029)) (node (lf 99740291233317385855918090) (lf 963869284357554228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 765696606900404250) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 100064618414134) (lf 1071984265669754916) (lf 1302667)) (node (lf 97318390292621) (lf 963856090218020892) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 12214730806) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260685) (lf 8191075019440519381000) (lf 3260685) (lf 3260685))) (node (node (lf 117108525703317) (lf 14630871130) (lf 1044957171152568368) (lf 117108525703317)) (node (lf 99517749035156) (lf 954855486690852904) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564376728) (lf 15704342600) (lf 14564376728) (lf 14564376728)) (node (lf 3391803) (lf 792710503452557324) (lf 3391803) (lf 3391803))) (node (node (lf 18143888187405) (lf 819738702581776408) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752126112) (lf 918828890037256236) (lf 12752126112) (lf 12752126112)) (node (lf 13208400242012121219142) (lf 981902374564741206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408231) (lf 999917874464931860) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79790579942186610048679940) (lf 810740300963545128) (lf 127557845598234) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 810733701276532764) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 128654940913716) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 7231754255613330292744) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 100064618741814) (lf 909835981346619430) (lf 3288473609)) (node (lf 4228243495) (lf 10469802012) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 117660227125306) (lf 6107586627) (lf 6107586627)) (node (lf 3277079) (lf 1044928581165465608) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 15436144742) (lf 1044943978355015748) (lf 18143619768341)) (node (lf 3691421721) (lf 11275075624) (lf 3691421721) (lf 3691421721)) (node (lf 6241869901) (lf 981896877006602316) (lf 6241869901) (lf 6241869901)) (node (lf 3227975) (lf 8191093036038052151308) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 94565517000748) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638249640) (lf 1035947767908532314) (lf 15638249640) (lf 15638249640)) (node (lf 3539315) (lf 855774093314916374) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1269899) (lf 92367030124555) (lf 1044942876427452448) (lf 1269899)) (node (lf 127555161366664) (lf 837755299040804892) (lf 127555161366664) (lf 127555161366664)) (node (lf 112713499443340) (lf 12214403126) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007723) (lf 738665108095549448) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 116557292929096) (lf 7453277332776530870314) (lf 1204243)) (node (lf 11216124826914660876304) (lf 7527082322370501181480) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726246480931749908) (lf 12483166266) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3277089) (lf 972886380290555912) (lf 3277089) (lf 3277089))) (node (node (lf 972865490711117960) (lf 702645111196188696) (lf 1071984267951456326) (lf 972865490711117960)) (node (lf 94905178115550791936065562) (lf 810742498443296812) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099679) (lf 126457528238156) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539277) (lf 1071984264059142156) (lf 3539277) (lf 3539277))) (node (node (lf 999903581619609754) (lf 981868288362102808) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 56629748359235) (lf 100067638165556) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857656139946) (lf 128650377511008) (lf 130857656139946) (lf 130857656139946)) (node (lf 3539325) (lf 118760006991894) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 83571944226840) (lf 720660605325017114) (lf 286739)) (node (lf 1351717) (lf 6715371533333206204444) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 918833286741590068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407344877774) (lf 983152) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 385041) (lf 98965106786356) (lf 7674638258362913259556) (lf 385041)) (node (lf 33538393350187) (lf 918820093944234012) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 117659958689846) (lf 14966972615) (lf 14966972615)) (node (lf 3326211) (lf 972862191034384392) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 14228217940) (lf 7453340386469849055280) (lf 46732801187861)) (node (lf 12550824083) (lf 92365688209448) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 14630469704) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337))) (node (node (lf 120409073868947) (lf 774702706844860440) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179319744348190) (lf 837764096207568940) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007363) (lf 116555749556308) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 7453340371076686266388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 85770967253020) (lf 7453340374375221149722) (lf 4630618117)) (node (lf 56628003282983) (lf 7822194192156302082076) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509478091) (lf 119858847760436) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007667) (lf 909820591069544490) (lf 1007667) (lf 1007667))) (node (node (lf 1433735) (lf 954863185889493046) (lf 909823886718533670) (lf 1433735)) (node (lf 96768634470564) (lf 8634058096983858167836) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027440332) (lf 102262098165818) (lf 14027440332) (lf 14027440332)) (node (lf 3244303) (lf 7453223270889304653832) (lf 3244303) (lf 3244303))) (node (node (lf 954848893111279762) (lf 128652189450340) (lf 7453376422963449479230) (lf 954848893111279762)) (node (lf 4228309031) (lf 954855488033030184) (lf 4228309031) (lf 4228309031)) (node (lf 104576584825608357357961290) (lf 8043735291414593568844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522875) (lf 127552744243212) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 837753100285984792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 954857687056285740) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 117655798022230) (lf 135805726957799) (lf 135805726957799)) (node (lf 3441003) (lf 1071984264596013076) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605869320014209030) (lf 92368037019688) (lf 972867690203217952) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 810733702350274588) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 837769591081353270) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 972854494452875272) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 12214919222) (lf 936859778536783910) (lf 5436219409)) (node (lf 12819243183) (lf 1053928082228723740) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 119859250413626) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 1044931879700398088) (lf 3162395) (lf 3162395))) (node (node (lf 2214797335) (lf 9060679792) (lf 1044949475913236548) (lf 2214797335)) (node (lf 8120623129) (lf 11275108392) (lf 8120623129) (lf 8120623129)) (node (lf 6510321693) (lf 1053954470105055308) (lf 6510321693) (lf 6510321693)) (node (lf 3408201) (lf 7453250294686092181516) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 918817894920978456) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 126455380754476) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908904) (lf 119854821310554) (lf 1908904) (lf 1908904)) (node (lf 3424633) (lf 108856349081622) (lf 3424633) (lf 3424633)))) (node (node (node (lf 42334217805837) (lf 819749699241558060) (lf 1044943975939096608) (lf 42334217805837)) (node (lf 32438613270563) (lf 837755300651417628) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 918834385984782390) (lf 5436465223) (lf 5436465223)) (node (lf 1007709) (lf 882780298318888968) (lf 1007709) (lf 1007709))) (node (node (lf 3422740499) (lf 128651921014856) (lf 7453340383171314171946) (lf 3422740499)) (node (lf 11879686313) (lf 98967321215016) (lf 11879686313) (lf 11879686313)) (node (lf 118761551708356) (lf 112156629106760) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162407) (lf 1044946173351772168) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711117960) (lf 85772107743256) (lf 1071984268219891786) (lf 972865490711117960)) (node (lf 105015911211163) (lf 819749695013699628) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177917086) (lf 112158240014412) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424597) (lf 936830091722407956) (lf 3424597) (lf 3424597))) (node (node (lf 10625473221738958618640) (lf 1053925882802733080) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 47834057990211) (lf 837768493448773684) (lf 47834057990211) (lf 47834057990211)) (node (lf 7584194667) (lf 917600) (lf 7584194667) (lf 7584194667)) (node (lf 702645113813434392) (lf 936856480001851414) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1204359) (lf 83571944325144) (lf 7453223280784909303834) (lf 1204359)) (node (lf 55528357437477) (lf 7895963154052764991516) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 909801899774525448) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 98965107179572) (lf 8191210142822503530532) (lf 647199)) (node (lf 33538124898317) (lf 954848889621086236) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 12214599734) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 6051252706886319079432) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840616371656237060) (lf 117657073287254) (lf 7674755358550294872112) (lf 83418980840616371656237060)) (node (lf 4094074917) (lf 7822338313941447966760) (lf 4094074917) (lf 4094074917)) (node (lf 1108004270019068102) (lf 7517012040) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 8043618171440365453450) (lf 810731503863889944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 94564711465004) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 1035944470581657684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 8191246166121964421146) (lf 188423)) (node (lf 88859811084653856798556166) (lf 774704905868115996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 1053941275965554740) (lf 120410416439491) (lf 120410416439491)) (node (lf 111830139851395718072385586) (lf 127556637384774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695919) (lf 981884783653765174) (lf 909831583300042790) (lf 1695919)) (node (lf 1433647) (lf 1035913683048071196) (lf 1433647) (lf 1433647)) (node (lf 14027440272) (lf 918836585276473402) (lf 14027440272) (lf 14027440272)) (node (lf 3178773) (lf 882780298319020040) (lf 3178773) (lf 3178773))) (node (node (lf 30238650343447) (lf 9060679780) (lf 8781541996272953114686) (lf 30238650343447)) (node (lf 34638307581975) (lf 963862686750916648) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 954875279242330188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 972862191302819852) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 954846689523990552) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 117659287601196) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1035945569556414550) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408241) (lf 909815090625380374) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92368641532038) (lf 92368037249064) (lf 118757993529376) (lf 92368641532038)) (node (lf 97318121808009) (lf 819740898920677404) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 837769592691966006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798679) (lf 5903624711100845686792) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 981886982677020730) (lf 1071967769371164710) (lf 14026940557)) (node (lf 16040583343) (lf 10469900316) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 102262098395194) (lf 14430134419) (lf 14430134419)) (node (lf 3293467) (lf 7674701293364533772296) (lf 3293467) (lf 3293467))) (node (node (lf 1677893641) (lf 1138808) (lf 8191264204709729747014) (lf 1677893641)) (node (lf 8120508441) (lf 1053934679298490408) (lf 8120508441) (lf 8120508441)) (node (lf 1826911) (lf 1035940071327170636) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 7674638245168773726220) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 8634031073187070640152) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 11543642156) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830516477995) (lf 1053962167626055770) (lf 58830516477995) (lf 58830516477995)) (node (lf 3187075) (lf 15569567766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000834017453136398098442) (lf 954857688062918700) (lf 1044949473497317408) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 981870486714122268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 918834387595395126) (lf 6375989323) (lf 6375989323)) (node (lf 892989) (lf 118756382785544) (lf 892989) (lf 892989))) (node (node (lf 14161191059) (lf 589831) (lf 7674755355251759988778) (lf 14161191059)) (node (lf 797232803100295312) (lf 819747497869492264) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 112158239719496) (lf 118761551593620) (lf 118761551593620)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 7822176175558769311768) (lf 1071984268622544976) (lf 50031738724379)) (node (lf 104466155389082) (lf 819749696624312364) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457348688) (lf 963886876543598676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359063) (lf 972862191839690772) (lf 3359063) (lf 3359063))) (node (node (lf 10625756950164750401552) (lf 1053925882802765848) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 837768494790950964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 128650377511012) (lf 7584194661) (lf 7584194661)) (node (lf 774702707851493400) (lf 118760543928342) (lf 774702707851493400) (lf 774702707851493400)))))) (node (node (node (node (node (lf 155653) (lf 837753102634795032) (lf 127556905418774) (lf 155653)) (node (lf 10805813401) (lf 126454038577176) (lf 10805813401) (lf 10805813401)) (node (lf 127007486173379) (lf 98963563282484) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 983140) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907479523466) (lf 94567060668460) (lf 855774093314932772) (lf 774704907479523466)) (node (lf 129205167055019) (lf 7822338307344378200092) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 8486457137089800208438) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 6051225685288554807304) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 981901276328181844) (lf 8191291210914331230250) (lf 29138736029715)) (node (lf 3691405347) (lf 7822257249148155150376) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 116556286296136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244331) (lf 1071984263790706696) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769747) (lf 92369177608216) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 6913040483) (lf 119860995244116) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 6272631656766815633428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106662426919046) (lf 10200743947) (lf 127553683898394) (lf 106662426919046)) (node (lf 88253503491431971867082756) (lf 756690506821730332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 954862085102796852) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792527724592) (lf 936825696562053132) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1302673) (lf 12080021515) (lf 999917875538673700) (lf 1302673)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 126456051843126) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178765) (lf 7453205256490795139080) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 119855828107354) (lf 1044949474571059248) (lf 117108525670547)) (node (lf 99517816152213) (lf 918826691014000680) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374647448) (lf 126451891093576) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227961) (lf 8781316788803793485836) (lf 3227961) (lf 3227961))) (node (node (lf 33537319477275) (lf 819738701508034584) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564849) (lf 918828888695078956) (lf 1564849) (lf 1564849)) (node (lf 13134604257418382180388) (lf 14227996756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506533) (lf 972891878654083092) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1044949473094664218) (lf 1122313)) (node (lf 26940786663461) (lf 7822230220953321111580) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1035926878395613236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859763) (lf 630578716099051528) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 909834881834975270) (lf 3288473613)) (node (lf 3154468903) (lf 1053928081826021404) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 8486457139288823463994) (lf 5704933443) (lf 5704933443)) (node (lf 3162391) (lf 127552475938824) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 819211) (lf 127557845893182) (lf 84023517546408279848181766)) (node (lf 16510337207) (lf 1053934678895755304) (lf 16510337207) (lf 16510337207)) (node (lf 999919527894007962) (lf 981896875664425036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178821) (lf 1044923083875680268) (lf 3178821) (lf 3178821))) (node (node (lf 87971467526284) (lf 83570400493592) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235375299) (lf 94566053838892) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365787996358) (lf 14362214486) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3391859) (lf 90162503909398) (lf 3391859) (lf 3391859)))) (node (node (node (lf 352267) (lf 92368305782824) (lf 1044939577892519968) (lf 352267)) (node (lf 127555161366692) (lf 100066027552796) (lf 127555161366692) (lf 127555161366692)) (node (lf 114362968260804) (lf 963870381587365942) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577650871) (lf 1044916486537379848) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 12483354682) (lf 15571025958) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 774711502401011752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1053944575440011322) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 7674728314962298044424) (lf 3178785) (lf 3178785))) (node (node (lf 119307280490633) (lf 7526974227183351070744) (lf 999917877820375110) (lf 119307280490633)) (node (lf 34638576050203) (lf 6862999537914772619308) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 8634112166567665778764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440973) (lf 1044949472155140108) (lf 3440973) (lf 3440973))) (node (node (lf 12819095707) (lf 8634040080386325397528) (lf 12819095707) (lf 12819095707)) (node (lf 14228693186) (lf 8043600170231632674868) (lf 14228693186) (lf 14228693186)) (node (lf 131407411765419) (lf 819296) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441021) (lf 891817184522125334) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 963853892201398296) (lf 122060286967830) (lf 155659)) (node (lf 2617548835) (lf 83570937692184) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7896125296833490157620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 128650914431082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828892453707914) (lf 819754097288069172) (lf 7674611236765148987428) (lf 918828892453707914)) (node (lf 1053944579064422538) (lf 8486421093999130017820) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893198023) (lf 8043744286519220420662) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 7305604282303086018568) (lf 3285391) (lf 3285391))) (node (node (lf 29139004497941) (lf 116557293224020) (lf 1044957170749915178) (lf 29139004497941)) (node (lf 12148170899) (lf 102265856147496) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 14362001480) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522861) (lf 6051198665889813790732) (lf 3522861) (lf 3522861))) (node (node (lf 120407060603027) (lf 774702705502683160) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 8043618180232095678508) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 116555749523540) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 7453250299084138692628) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 819740903148535836) (lf 7453277323980437848090) (lf 4630585349)) (node (lf 12080971941) (lf 6862963500321660567580) (lf 12080971941) (lf 12080971941)) (node (lf 99740291233317385788735498) (lf 117659824472116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 909811794976522266) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 100064886849590) (lf 909820588183601190) (lf 1433739)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 12214796342) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293453) (lf 1044923083607244808) (lf 3293453) (lf 3293453))) (node (node (lf 117110136316053) (lf 9329115232) (lf 1071984266475061296) (lf 117110136316053)) (node (lf 12148048020) (lf 8486457129393218813992) (lf 12148048020) (lf 12148048020)) (node (lf 14564360344) (lf 8053981256) (lf 14564360344) (lf 14564360344)) (node (lf 3440955) (lf 882782497342144524) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477269) (lf 819738703118647320) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 119861129461846) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 127557845549076) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 819747500218302504) (lf 1044957169676173338) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 810733701544968220) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 98964100481076) (lf 44535388921925) (lf 44535388921925)) (node (lf 958565) (lf 7305541231908302716936) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 100064887177270) (lf 936857579513495590) (lf 5435957257)) (node (lf 7449468967) (lf 1035913683719208988) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 981886980059775034) (lf 6107586579) (lf 6107586579)) (node (lf 3293463) (lf 7453277314084833198088) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 128652189499498) (lf 7674755369545411149892) (lf 13745439023113)) (node (lf 8120623157) (lf 1053934678895788072) (lf 8120623157) (lf 8120623157)) (node (lf 6241869853) (lf 119860458373196) (lf 6241869853) (lf 6241869853)) (node (lf 3260743) (lf 909804095509151756) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 918817893310365720) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 94566053871660) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638249640) (lf 1053962166686449754) (lf 15638249640) (lf 15638249640)) (node (lf 3252619) (lf 891802890870751254) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400971) (lf 92368305848360) (lf 7453376406470775062560) (lf 1400971)) (node (lf 1044931881915941000) (lf 837755299309240348) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114362968211596) (lf 7822338321638029361206) (lf 114362968211596) (lf 114362968211596)) (node (lf 1007707) (lf 74769341005832) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 117656804573256) (lf 7674638261661448142890) (lf 1543675923)) (node (lf 97318524526761) (lf 8486313014205142695976) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509764628) (lf 12483231802) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293473) (lf 1044943974328483848) (lf 3293473) (lf 3293473))) (node (node (lf 118757994471572) (lf 702645111464624152) (lf 8191291228506517274698) (lf 118757994471572)) (node (lf 94905178124557991190806554) (lf 810742498980167724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610177982670) (lf 1053954470507790412) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244369) (lf 720657306387398676) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 8634058094784834912280) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 7896044232040197341236) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857655943338) (lf 128650914381920) (lf 130857655943338) (lf 130857655943338)) (node (lf 3383707) (lf 127556100014102) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 83572212662296) (lf 7453205266386399789082) (lf 548883)) (node (lf 55528357404707) (lf 756690504137375772) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 8486421107193269551156) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407344877742) (lf 74775045259272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 385035) (lf 954862086109429812) (lf 972874287541518372) (lf 385035)) (node (lf 26941055131661) (lf 112160655638556) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 981884782378696758) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 117656804687958) (lf 7453376415266868084784) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 92366493515816) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 126450683084872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 94568200896536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 837764096744439852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 116556286427220) (lf 15772442819) (lf 15772442819)) (node (lf 3408225) (lf 1044939577087213588) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 7453367395972985421850) (lf 2483200005)) (node (lf 56628540153895) (lf 774704904525938716) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1035926877187604532) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 909820591472197674) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 963870384875814966) (lf 936845484885409830) (lf 1695879)) (node (lf 96768634470540) (lf 981870488727535644) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 102262635036730) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 7674584199774221926408) (lf 3260687) (lf 3260687))) (node (node (lf 954862087250813074) (lf 9060614244) (lf 7674737351848366751806) (lf 954862087250813074)) (node (lf 4228309015) (lf 116559507521576) (lf 4228309015) (lf 4228309015)) (node (lf 104576584825608357357961242) (lf 954875277631717452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162431) (lf 693631310979350540) (lf 3162431) (lf 3162431))) (node (node (lf 88521223397525) (lf 8633913979596758794264) (lf 88521223397525) (lf 88521223397525)) (node (lf 97322144410151951708749891) (lf 116559775957036) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 14362083414) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 720660604922314774) (lf 3457387) (lf 3457387)))) (node (node (node (lf 92919001391241) (lf 918826692289069096) (lf 8191093047033168429088) (lf 92919001391241)) (node (lf 2751766537) (lf 810733702887145500) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 7527109351664846848054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147495) (lf 1044912088490803208) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 12214951990) (lf 118760812396582) (lf 9731940489)) (node (lf 16040468655) (lf 1053928082765594652) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 102261293056058) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 7231979435594699227144) (lf 3195163) (lf 3195163))) (node (node (lf 1677910025) (lf 9329115248) (lf 127557845942340) (lf 1677910025)) (node (lf 3557105689) (lf 1035920280788975656) (lf 3557105689) (lf 3557105689)) (node (lf 6241820749) (lf 112157703012428) (lf 6241820749) (lf 6241820749)) (node (lf 3424585) (lf 7674611223571009454092) (lf 3424585) (lf 3424585))) (node (node (lf 6375596059) (lf 112160387203096) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1053936878858616876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 14630551642) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 111055640772630) (lf 3449251) (lf 3449251)))) (node (node (node (lf 80999653353768227677749252) (lf 837764097751072812) (lf 7674755349754201849888) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 102265050841116) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8486421108292781178934) (lf 6376005711) (lf 6376005711)) (node (lf 1007677) (lf 891787497707847688) (lf 1007677) (lf 1007677))) (node (node (lf 5570256915) (lf 9060614216) (lf 1044942877098541098) (lf 5570256915)) (node (lf 97318390276241) (lf 6863008542915004121128) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708308) (lf 1035940071326974024) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211559) (lf 972891877848776712) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 999917878491463760) (lf 1269787)) (node (lf 102816351084699) (lf 7527091331768779194412) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609909481630) (lf 13691125836) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473749) (lf 118757188091924) (lf 3473749) (lf 3473749))) (node (node (lf 87046200935750735069642768) (lf 83570400690200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630151012419) (lf 8486340042399976734772) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315742821) (lf 983136) (lf 7315742821) (lf 7315742821)) (node (lf 702645114081869848) (lf 127556502716438) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1597575) (lf 83571944390680) (lf 972867689800564762) (lf 1597575)) (node (lf 55528894308389) (lf 8043537106642709839900) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142154308) (lf 8043735278220454035508) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1076488969238724782) (lf 118756383563784) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 98964099989515) (lf 1044939578160955428) (lf 647215)) (node (lf 59926403964941) (lf 8486457122796149047324) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 1035927976699265078) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227913) (lf 720650709720367112) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657363) (lf 14362001415) (lf 1044946176036126768) (lf 86321931657363)) (node (lf 4094074901) (lf 918826689403387944) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568621101254) (lf 8053882952) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3506485) (lf 7674512144379207122956) (lf 3506485) (lf 3506485))) (node (node (lf 8043618172539877081226) (lf 98966247473176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 1053936877918814252) (lf 12819292335) (lf 12819292335)) (node (lf 13134604257418382426180) (lf 126458065109076) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375461) (lf 7674737328758622568468) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 85770967580700) (lf 7674755346455666966554) (lf 319495)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509461699) (lf 98963563511860) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 999913474740699216) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 100064618610742) (lf 936853181466918950) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 1053928081825988636) (lf 3288719403) (lf 3288719403)) (node (lf 14027423888) (lf 8486421110491804434490) (lf 14027423888) (lf 14027423888)) (node (lf 3195157) (lf 891787497707978760) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 8053882891) (lf 972891881472655422) (lf 47832447000599)) (node (lf 12752183474) (lf 117659019165736) (lf 12752183474) (lf 12752183474)) (node (lf 122060489244874) (lf 116561923440716) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309887) (lf 720652908743622668) (lf 3309887) (lf 3309887))) (node (node (lf 720662262378037388) (lf 83569326751768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 981879284820557868) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 126458199326806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441009) (lf 936836688792256534) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92369178402950) (lf 92368305684520) (lf 127554086551584) (lf 92369178402950)) (node (lf 128104984289445) (lf 7527091322972686172188) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 837769592960401462) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 102263641899066) (lf 118761215098918) (lf 10805715081)) (node (lf 1450033) (lf 10469965852) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 102262635266106) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 972881982243979272) (lf 3326235) (lf 3326235))) (node (node (lf 2214797321) (lf 6198808653873847435288) (lf 1044946177512521798) (lf 2214797321)) (node (lf 1405152774043533336) (lf 128654135607336) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690034775) (lf 1053954470105088076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 972874285930905612) (lf 3244363) (lf 3244363))) (node (node (lf 86441664369572614550798358) (lf 954846691403137048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926090784102505085681668) (lf 11543707692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609034) (lf 128657491050586) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3219847) (lf 792726996127137814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 963864887317676076) (lf 999917875270238240) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 85768350007324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 112162400469046) (lf 7449731147) (lf 7449731147)) (node (lf 761917) (lf 999873890375352328) (lf 761917) (lf 761917))) (node (node (lf 12013756563) (lf 1105992) (lf 972888581595545642) (lf 12013756563)) (node (lf 1466419) (lf 819747498674798632) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 13690830920) (lf 1761367) (lf 1761367)) (node (lf 3326247) (lf 999917873659625480) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 756688306993168408) (lf 127558248759390) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 819749696892747820) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457348640) (lf 117661971955796) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408215) (lf 720657306790133780) (lf 3408215) (lf 3408215))) (node (node (lf 88521357631641) (lf 83570400722968) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217821732469624815622) (lf 102266661453876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 128650914381924) (lf 7584194637) (lf 7584194637)) (node (lf 810731504870522904) (lf 127556636950550) (lf 810731504870522904) (lf 810731504870522904)))))) (node (node (node (node (node (lf 286725) (lf 83571943997464) (lf 118761215098902) (lf 286725)) (node (lf 10805813393) (lf 1053925883205468184) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 98964100153396) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 126451891175526) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379338) (lf 94567329103916) (lf 909817289648685092) (lf 918820095555379338)) (node (lf 837765199746654346) (lf 8043699236229295472668) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448519) (lf 8634031089679745056822) (lf 14027448519) (lf 14027448519)) (node (lf 3219847) (lf 693629111956094984) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465171) (lf 116557561495636) (lf 1044949474168406058) (lf 29139004465171)) (node (lf 3691405331) (lf 837761896110571560) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672278) (lf 14227767368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260715) (lf 666609712141336588) (lf 3260715) (lf 3260715))) (node (node (lf 102815008792731) (lf 6715389545532692463640) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 837764093523214380) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 116554944217172) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 1044925283435839508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 10201686040) (lf 7453250302382673575962) (lf 872488965)) (node (lf 99517413531813) (lf 756690507358601244) (lf 99517413531813) (lf 99517413531813)) (node (lf 99739700883462732043010058) (lf 116560312827956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 127552745070604) (lf 974965) (lf 974965))) (node (node (lf 1433745) (lf 12080734260) (lf 127557845680164) (lf 1433745)) (node (lf 90673421238059478307602444) (lf 963856088875843612) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192783) (lf 128655075131446) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195149) (lf 7674566185375712411656) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 119856096542810) (lf 999917876343980080) (lf 117110136283283)) (node (lf 12148162724) (lf 112161460944936) (lf 12148162724) (lf 12148162724)) (node (lf 119311374647448) (lf 15435874376) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277113) (lf 738667307118805004) (lf 3277113) (lf 3277113))) (node (node (lf 15944730714125) (lf 819738701776470040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 8633995055385167888428) (lf 1564833) (lf 1564833)) (node (lf 1892455) (lf 14228062292) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 8191291198819703324692) (lf 3539301) (lf 3539301)))) (node (node (node (lf 40133852209157) (lf 10469212171) (lf 8781587012478017601562) (lf 40133852209157)) (node (lf 2751782949) (lf 7896017197248293535772) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478226456714) (lf 126455917625396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1728691) (lf 5682227753418909384712) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1035927979182309430) (lf 936856480001851430) (lf 5435957261)) (node (lf 4228243499) (lf 85769423978524) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 954865383637680186) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 7453250292487068925960) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 1138788) (lf 1071984267414585406) (lf 84023517546408279781031942)) (node (lf 135252682399922) (lf 92366493712424) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510321755) (lf 8486484170782192386124) (lf 6510321755) (lf 6510321755)) (node (lf 3162439) (lf 7674584201973245181964) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 83570937364504) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 11543511084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 14362280022) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424627) (lf 765702099425329174) (lf 3424627) (lf 3424627)))) (node (node (node (lf 614411) (lf 92367030124551) (lf 7305793446681575456800) (lf 614411)) (node (lf 1044931881915941000) (lf 837755297430192156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 936861435992506508) (lf 100062269603894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135805122822326) (lf 693629111150755848) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14027202705) (lf 12483387450) (lf 127558247759910) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 774711502937882664) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308438262509879364) (lf 128655343566906) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211553) (lf 972885280778911752) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394313) (lf 7822122132363240767512) (lf 127557845958726) (lf 119307817394313)) (node (lf 94905178124558541550665770) (lf 7527082324569524437036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913153249393488019486) (lf 1035940071998275660) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457357) (lf 999917873928060940) (lf 3457357) (lf 3457357))) (node (node (lf 14966579355) (lf 963853891194765336) (lf 14966579355) (lf 14966579355)) (node (lf 14228750533) (lf 819754094670823476) (lf 14228750533) (lf 14228750533)) (node (lf 129207851638955) (lf 126451891093600) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473789) (lf 909831583300042774) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 981868290979348504) (lf 15571025942) (lf 286731)) (node (lf 2885984291) (lf 10201464856) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 8043699249423435006004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411994831) (lf 15704391786) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139275) (lf 819754097556504628) (lf 972870989006585892) (lf 139275)) (node (lf 1417261) (lf 8633995046589074866204) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 963870382258569270) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 7453178234893030866952) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 116557561659476) (lf 8781650071668893925418) (lf 46731190542357)) (node (lf 12550856883) (lf 918826688061177896) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 119854284357704) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178801) (lf 666609713215078412) (lf 3178801) (lf 3178801))) (node (node (lf 120409073885339) (lf 8633850929201975492632) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 837764095402262572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 116556286394452) (lf 6913024067) (lf 6913024067)) (node (lf 3318163) (lf 972870987932844052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 7674638252865355120666) (lf 1409392645)) (node (lf 12081004709) (lf 774704902646890524) (lf 12081004709) (lf 12081004709)) (node (lf 113813212455107) (lf 981883681256456244) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 909811795379175450) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 954863182198259719) (lf 936842186350477350) (lf 1695883)) (node (lf 97318390243469) (lf 981870487116922908) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 918836583665827898) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162383) (lf 738665108229881864) (lf 3162383) (lf 3162383))) (node (node (lf 117110136348821) (lf 1106016) (lf 7305793463174249873470) (lf 117110136348821)) (node (lf 1499191) (lf 8634031081983163662376) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 917576) (lf 1794139) (lf 1794139)) (node (lf 3473723) (lf 909804095509020684) (lf 3473723) (lf 3473723))) (node (node (lf 51129505521677) (lf 100065759117336) (lf 51129505521677) (lf 51129505521677)) (node (lf 4765294659) (lf 954857685714108460) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 117654455844950) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359083) (lf 1071975468502990868) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 819747500486737960) (lf 1071984264998666266) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 8486313007608072929308) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 12080513076) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 7453115184498247565320) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 100064618807350) (lf 118760543928358) (lf 3288604689)) (node (lf 7449600047) (lf 1035913684256079900) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8634058113476532584506) (lf 14430150867) (lf 14430150867)) (node (lf 3326231) (lf 7674638242969750470664) (lf 3326231) (lf 3326231))) (node (node (lf 1677910037) (lf 128652189565034) (lf 1044946177378304068) (lf 1677910037)) (node (lf 3691323417) (lf 92366493745192) (lf 3691323417) (lf 3691323417)) (node (lf 6510321749) (lf 112156897706060) (lf 6510321749) (lf 6510321749)) (node (lf 3293511) (lf 127552744374284) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 918817893578801176) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 11543543852) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638249640) (lf 119854821277786) (lf 15638249640) (lf 15638249640)) (node (lf 3375481) (lf 909817289648668694) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1663115) (lf 11275395112) (lf 7674737335355692335136) (lf 1663115)) (node (lf 1400875) (lf 8633913981795782049820) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7896125297933001785398) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 765686706262425608) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 119855827861576) (lf 972874287944171562) (lf 1812111379)) (node (lf 11879702701) (lf 810740299420041256) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 954875276826345544) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227941) (lf 7674755336560062316552) (lf 3227941) (lf 3227941))) (node (node (lf 118757524668552) (lf 702645112269930520) (lf 1044949476315889738) (lf 118757524668552)) (node (lf 105015911276715) (lf 98967589650476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1004422578034032798) (lf 1053954471044661324) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375445) (lf 891794094777614356) (lf 3375445) (lf 3375445))) (node (node (lf 53328528793629) (lf 981868289704280088) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630151028807) (lf 8043618184630142189620) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207784521898) (lf 15704342624) (lf 129207784521898) (lf 129207784521898)) (node (lf 9060286475) (lf 891820483057057814) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 548899) (lf 1035911486239457304) (lf 8191075029336124031002) (lf 548899)) (node (lf 55528894275619) (lf 7527028272577902870556) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 918833287546896436) (lf 40136939708425) (lf 40136939708425)) (node (lf 1076488969238724782) (lf 720650715424620552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385031) (lf 98965375451188) (lf 1044931881579446308) (lf 385031)) (node (lf 33538124898341) (lf 8043735265026314502172) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845519) (lf 119858981978166) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 1044919785072312328) (lf 3482023) (lf 3482023))) (node (node (lf 83418980732527781374738436) (lf 117656804786262) (lf 972886382974910512) (lf 83418980732527781374738436)) (node (lf 3557187621) (lf 92367030386728) (lf 3557187621) (lf 3557187621)) (node (lf 999917878962176198) (lf 8053850184) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 8043591147639215128600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 102266124582956) (lf 12819325111) (lf 12819325111)) (node (lf 128658297348290) (lf 14227898452) (lf 128658297348290) (lf 128658297348290)) (node (lf 3440993) (lf 7305793440084505690132) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 7453376403172240179226) (lf 4630683653)) (node (lf 56628540203047) (lf 8633850931400998748188) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 98964100350004) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 936853184352747582) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 963870385144250422) (lf 118759067353126) (lf 1433759)) (node (lf 95119165653132) (lf 119857237147676) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912791199888) (lf 12482838586) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293455) (lf 1044925282630533128) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519248530) (lf 9329049700) (lf 972886383914434622) (lf 954862087519248530)) (node (lf 3691307031) (lf 963862685945610280) (lf 3691307031) (lf 3691307031)) (node (lf 104576584816600607743361050) (lf 8486457149184428113996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211583) (lf 7453178237092054122508) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397517) (lf 102264782405656) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 963864884968865836) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 117655798054998) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 909811792090447894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756688309946753158) (lf 954855489039663144) (lf 1044925284241145888) (lf 756688309946753158)) (node (lf 3288670217) (lf 98966515908636) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114947084) (lf 7822257256844736544822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147479) (lf 666607513118081032) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 102263641669690) (lf 999910174259494950) (lf 10805715085)) (node (lf 12819226795) (lf 128653330300956) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 102262635233338) (lf 14698602707) (lf 14698602707)) (node (lf 3244315) (lf 7305766411889671651336) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 1106032) (lf 1071984267817238596) (lf 18143619751945)) (node (lf 8120606761) (lf 1035920281325846568) (lf 8120606761) (lf 8120606761)) (node (lf 6241820701) (lf 112158239883340) (lf 6241820701) (lf 6241820701)) (node (lf 3457353) (lf 972870987395973132) (lf 3457353) (lf 3457353))) (node (node (lf 4228112407) (lf 954846690329395224) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715013) (lf 128654404042796) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076801099) (lf 1035947769116541018) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 114354578309142) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000833945388945089052676) (lf 837764098019508268) (lf 1044946174962384928) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 918820090991411228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 8633995060882726027318) (lf 7449747535) (lf 7449747535)) (node (lf 958525) (lf 909801896485765128) (lf 958525) (lf 958525))) (node (node (lf 10403094675) (lf 9060679752) (lf 7453376411968333201450) (lf 10403094675)) (node (lf 11879686289) (lf 819747495990444072) (lf 11879686289) (lf 11879686289)) (node (lf 972894631594852500) (lf 1053954470104891464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227943) (lf 8191291192222633558024) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 6862945483724127797272) (lf 127557846040656) (lf 32437673631771)) (node (lf 104466155454634) (lf 7822239236948668891180) (lf 104466155454634) (lf 104466155454634)) (node (lf 1004422578034032798) (lf 13691191372) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490133) (lf 693635709025861652) (lf 3490133) (lf 3490133))) (node (node (lf 10625756950164884652056) (lf 83570937561112) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 56630687948871) (lf 8633913994989921583156) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742797) (lf 126451354222692) (lf 7315742797) (lf 7315742797)) (node (lf 756688309341978648) (lf 909835981346619414) (lf 756688309341978648) (lf 756688309341978648))))) (node (node (node (node (lf 1204363) (lf 83572212826136) (lf 909811792090546202) (lf 1204363)) (node (lf 55528894341157) (lf 756690505747988508) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154248) (lf 954862083492184116) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856716849) (lf 666609718516678668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 98965375615028) (lf 8191237164420267802660) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 8634031075386093895708) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 100063075139638) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260681) (lf 7010483398720960593928) (lf 3260681) (lf 3260681))) (node (node (lf 99516071190675) (lf 14362402902) (lf 8781560002974881234992) (lf 99516071190675)) (node (lf 3557072917) (lf 918826689671823400) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553951430) (lf 819272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3522869) (lf 972858892767887372) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 819738699897421848) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 94565516771372) (lf 12819292319) (lf 12819292319)) (node (lf 13134604257418382426148) (lf 1053958869091172436) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391845) (lf 972886381095862292) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 85770967646236) (lf 972888580521803802) (lf 581639)) (node (lf 88859811120685952419553286) (lf 6715425576528734748700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314800843) (lf 98964100382772) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023635) (lf 127557308473424) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 100062001020939) (lf 118760006991910) (lf 1187857)) (node (lf 3288719399) (lf 85769423945756) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8633995063081749282874) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 909801896485896200) (lf 3227925) (lf 3227925))) (node (node (lf 47832447049751) (lf 9329115236) (lf 8191291221909447508030) (lf 47832447049751)) (node (lf 135252682399922) (lf 981877084186689576) (lf 135252682399922) (lf 135252682399922)) (node (lf 122060489244826) (lf 963882477154910284) (lf 122060489244826) (lf 122060489244826)) (node (lf 3350935) (lf 7305631306099873546252) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575444) (lf 83569595187224) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 119858310889516) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365787996386) (lf 1053959968602800214) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457393) (lf 118757993480214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 1035920282600914984) (lf 7453250305681208459296) (lf 1138699)) (node (lf 128104447385737) (lf 7822239228152575868956) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 8633913996089433210934) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 102263642062906) (lf 999913472794427430) (lf 11879456905)) (node (lf 62125695688749) (lf 6715389554328785485864) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 12483067962) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 1044939576281907208) (lf 3391773) (lf 3391773))) (node (node (lf 10330320810210796666888) (lf 6715317487938654404632) (lf 8781560015069509140550) (lf 10330320810210796666888)) (node (lf 1405189058061467672) (lf 92367030714408) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690034767) (lf 112157703045196) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260747) (lf 7453340366678639755276) (lf 3260747) (lf 3260747))) (node (node (lf 10805829787) (lf 954846691940007960) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 6863008549512073887796) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 14630649946) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375485) (lf 909820588183601174) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112710479126669) (lf 94567060504620) (lf 127557845647392) (lf 112710479126669)) (node (lf 102816082665643) (lf 1035913683047874588) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 8043735279319965663286) (lf 6375989319) (lf 6375989319)) (node (lf 14020074998952721350716) (lf 127552475807752) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14161240211) (lf 1138760) (lf 8191264189316566958122) (lf 14161240211)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 981901273039798344) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408169) (lf 127557845450760) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 8633832914803465977880) (lf 130857454731374) (lf 85232590831888008332066826)) (node (lf 4094124085) (lf 8633895976193365557292) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457250336) (lf 981901273442500692) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 7453205263087864905748) (lf 3424599) (lf 3424599))) (node (node (lf 10805829789) (lf 83570937593880) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 918833285130944564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194605) (lf 15704342628) (lf 7584194605) (lf 7584194605)) (node (lf 810731505138958360) (lf 1071965570347876374) (lf 810731505138958360) (lf 810731505138958360)))))) (node (node (node (node (node (lf 548869) (lf 83572212432920) (lf 127557308121110) (lf 548869)) (node (lf 10805780625) (lf 1053925883742339096) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 12080185396) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 15435956326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918828891648401546) (lf 11543830572) (lf 127554354987044) (lf 918828891648401546)) (node (lf 1053937981860438154) (lf 918820092333621276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966989007) (lf 954863184077553718) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 6272586614173472079880) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509587) (lf 1053958870366240852) (lf 999917875941326890) (lf 46731190509587)) (node (lf 12282405043) (lf 837761896379007016) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 117654455763016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 774702703623634968) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 7527109346167288709164) (lf 4094009373) (lf 4094009373)) (node (lf 6778806339) (lf 1035944469373648980) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 909808493555662868) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 756690508365234204) (lf 972870988335497242) (lf 1409359877)) (node (lf 98967590600869) (lf 92369446043676) (lf 98967590600869) (lf 98967590600869)) (node (lf 99740291179273090748661770) (lf 963869283820683316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 118757188919316) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 837769595309211702) (lf 1044957170347261988) (lf 1695889)) (node (lf 97318390292645) (lf 8634040082585348653084) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 100063612108854) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244301) (lf 972865489569316872) (lf 3244301) (lf 3244301))) (node (node (lf 99516339658901) (lf 14630838362) (lf 127557845778480) (lf 99516339658901)) (node (lf 12148162708) (lf 954855486422417448) (lf 12148162708) (lf 12148162708)) (node (lf 119311374647448) (lf 128650914381896) (lf 119311374647448) (lf 119311374647448)) (node (lf 3359035) (lf 765688905285681164) (lf 3359035) (lf 3359035))) (node (node (lf 33537051025429) (lf 8633895965198249279512) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 918828889500385324) (lf 1450145) (lf 1450145)) (node (lf 61029808136231) (lf 981902372954128470) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 1044949472692011028) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40134926082057) (lf 10470121500) (lf 999917874867585050) (lf 40134926082057)) (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1053941276368257076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135255098540210) (lf 5903588682303826657288) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731785) (lf 1053942377691824182) (lf 118760409694246) (lf 2214731785)) (node (lf 7449468971) (lf 85769960849436) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 116560715481146) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 7674611221371986198536) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 126453166309478) (lf 972886384317087812) (lf 1253401)) (node (lf 3691421737) (lf 92367030583336) (lf 3691421737) (lf 3691421737)) (node (lf 6241869909) (lf 981896876469731404) (lf 6241869909) (lf 6241869909)) (node (lf 3211591) (lf 972867688861040652) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 10201137176) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1053936877919043628) (lf 1613893) (lf 1613893)) (node (lf 1908966) (lf 119853479100506) (lf 1908966) (lf 1908966)) (node (lf 3506547) (lf 792723697592205334) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1155211) (lf 92368037412904) (lf 7674728328156437577760) (lf 1155211)) (node (lf 127554691563656) (lf 7822257242551085383708) (lf 127554691563656) (lf 127554691563656)) (node (lf 114362968260748) (lf 100063611781174) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161204) (lf 720650709317632008) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7674638256168252833928) (lf 112159246352456) (lf 130857453862950) (lf 7674638256168252833928)) (node (lf 11216124826914795094032) (lf 94569274638376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308438262509879316) (lf 102262635364410) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3244321) (lf 1044942874816839688) (lf 3244321) (lf 3244321))) (node (node (lf 87971199090824) (lf 8043483061248158040088) (lf 1044957172628963398) (lf 87971199090824)) (node (lf 94905178124558541550665754) (lf 810742497637990444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245099727) (lf 1035940072535146572) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490125) (lf 127557845483532) (lf 3490125) (lf 3490125))) (node (node (lf 14966841503) (lf 117657945423896) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 819754096281436212) (lf 1630279) (lf 1630279)) (node (lf 130857656139978) (lf 15435874400) (lf 130857656139978) (lf 130857656139978)) (node (lf 3506557) (lf 936853181466918934) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 83571944194072) (lf 130857453862934) (lf 548875)) (node (lf 2886000675) (lf 10201530392) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 918833286473154612) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411994799) (lf 15704457322) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 837768496066019380) (lf 7453277329477995986980) (lf 253969)) (node (lf 26941055131685) (lf 918820093407363100) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 963870382527004726) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 7674539163777948139528) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 14228185172) (lf 1071984266072408106) (lf 46732801155093)) (node (lf 12282388627) (lf 954855485617012776) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 119854821228616) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211569) (lf 6272559594774731063308) (lf 3211569) (lf 3211569))) (node (node (lf 120409073901723) (lf 774702706307989528) (lf 120409073901723) (lf 120409073901723)) (node (lf 1432179320012783646) (lf 8633913990591875072044) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772475619) (lf 14227865684) (lf 15772475619) (lf 15772475619)) (node (lf 3342687) (lf 972874286467776532) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 837755301658050588) (lf 972874286870429722) (lf 2483134469)) (node (lf 98967590600869) (lf 7527046286976412385308) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 981883682867068980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 127554355683364) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 954863185621057590) (lf 127554757672998) (lf 1302663)) (node (lf 792728653582860428) (lf 981870487385358364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 102261292859450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 7010501413119470108680) (lf 3211535) (lf 3211535))) (node (node (lf 810733705035423890) (lf 1138784) (lf 7674728344649111994430) (lf 810733705035423890)) (node (lf 3691405335) (lf 954855487496159272) (lf 3691405335) (lf 3691405335)) (node (lf 52232909840411) (lf 983112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 936825693675896844) (lf 3506491) (lf 3506491))) (node (node (lf 85837127663781805736280084) (lf 7822257240352062128152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 8634031084182186917932) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 1035945568885276758) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391851) (lf 1044957169273520148) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869319544422404) (lf 837761898727817256) (lf 7453223284083444187168) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 8633886960198017777692) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 12080578612) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7674476113383164837896) (lf 958517) (lf 958517))) (node (node (lf 5436088337) (lf 100064887242806) (lf 127556636950566) (lf 5436088337)) (node (lf 11879702699) (lf 126454307012636) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 981886981401952314) (lf 14698586323) (lf 14698586323)) (node (lf 3490073) (lf 972874285662470152) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768329) (lf 15704612970) (lf 972891881875308612) (lf 18143619768329)) (node (lf 8120623145) (lf 92367030616104) (lf 8120623145) (lf 8120623145)) (node (lf 6510321741) (lf 1035940071327137868) (lf 6510321741) (lf 6510321741)) (node (lf 3342663) (lf 7231889365801174908940) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 918817894384107544) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1035922480349102124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249640) (lf 14630518874) (lf 15638249640) (lf 15638249640)) (node (lf 3408249) (lf 936838887815544854) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 810742500255236140) (lf 972886381901168672) (lf 1155085)) (node (lf 32438747504683) (lf 837755300114546716) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 8043699250522946633782) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 855758700152012808) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 9060515912) (lf 1044931881982099498) (lf 1812127763)) (node (lf 11879702697) (lf 810740299956912168) (lf 11879702697) (lf 11879702697)) (node (lf 119311307415701) (lf 981896874993221704) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309861) (lf 972888579313844232) (lf 3309861) (lf 3309861))) (node (node (lf 118757994471560) (lf 702645112806801432) (lf 1044957172897398858) (lf 118757994471560)) (node (lf 105015911276699) (lf 6863008545114027376684) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177982622) (lf 128656551526476) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391829) (lf 909808493555531796) (lf 3391829) (lf 3391829))) (node (node (lf 53328528777241) (lf 119856968712216) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 837768493180338228) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 8053981280) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 9329115143) (lf 909834881834975254) (lf 9329115143) (lf 9329115143))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053925885017407512) (lf 1044923084815204378) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 7822176177757792567324) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 918833288083767348) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407344681134) (lf 909801899371872264) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 385055) (lf 98965107114036) (lf 7453340379872779288612) (lf 385055)) (node (lf 24741897609229) (lf 954848889352650780) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 100062269800502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3514795) (lf 8781343808202534502408) (lf 3514795) (lf 3514795))) (node (node (lf 83418980840614172431630340) (lf 117656804851798) (lf 1044943977012838448) (lf 83418980840614172431630340)) (node (lf 3557187605) (lf 11274879016) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568621101266) (lf 786504) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3424565) (lf 7305577262904345001996) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539944263818) (lf 810731503327019032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 981879282807144492) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 1035944470044786772) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490145) (lf 7453367392674450538516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 85770967482396) (lf 972886381498515482) (lf 73735)) (node (lf 88858040197222780681601030) (lf 774704905331245084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 12080382004) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 936856482887630916) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 981884783385329718) (lf 127555160375334) (lf 1695903)) (node (lf 96768634421388) (lf 85768618639388) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 918836585008037946) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326223) (lf 855758700152143880) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519273109) (lf 8053882887) (lf 1044943977952362558) (lf 954862087519273109)) (node (lf 7986405415) (lf 8486466136592473571368) (lf 7986405415) (lf 7986405415)) (node (lf 122610245066907) (lf 954875278705459276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 7674539165976971395084) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 918817891968155672) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 963864886311043116) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 14362116182) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 882793492458504214) (lf 3375473) (lf 3375473)))) (node (node (node (lf 83572548509830) (lf 963862688294420520) (lf 909815090625429536) (lf 83572548509830)) (node (lf 10920688686960707141640) (lf 6863008536317934354460) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 100344827939107644646129676) (lf 7896044233139708969014) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 5682263782215928414216) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 954865384644313146) (lf 127556905418790) (lf 11879456909)) (node (lf 16040452267) (lf 85769960947740) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 12483035194) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 7453340364479616499720) (lf 3277083) (lf 3277083))) (node (node (lf 2214797333) (lf 1106040) (lf 7674755370644922777670) (lf 2214797333)) (node (lf 8120606745) (lf 126455112319016) (lf 8120606745) (lf 8120606745)) (node (lf 6241755165) (lf 13690994764) (lf 6241755165) (lf 6241755165)) (node (lf 3490121) (lf 7453277316283856453644) (lf 3490121) (lf 3490121))) (node (node (lf 6375596055) (lf 954846690597830680) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 94566053969964) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 126458467762266) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 14495825942) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000834017446539126980612) (lf 94567060275244) (lf 972891879459389472) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 954848888547246108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 918834387058524214) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 936823494652641288) (lf 893021) (lf 893021))) (node (node (lf 12013707411) (lf 9329115208) (lf 1044943976610185258) (lf 12013707411)) (node (lf 11879653521) (lf 7527091329569755938856) (lf 11879653521) (lf 11879653521)) (node (lf 117112082825364) (lf 112157702848584) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260711) (lf 1044949471886704648) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 756688305114120216) (lf 1044957173300052048) (lf 32437539397651)) (node (lf 104466155454618) (lf 7896026213243641315372) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332689952801) (lf 963886875201421396) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 7453178241490100633620) (lf 3539285) (lf 3539285))) (node (node (lf 10625756950164884619280) (lf 10201333784) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98530627489893313900199942) (lf 837768494254080052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 15435874404) (lf 7315742765) (lf 7315742765)) (node (lf 756688309610414104) (lf 936857579513495574) (lf 756688309610414104) (lf 756688309610414104))))) (node (node (node (node (lf 1597579) (lf 10200743943) (lf 936833390257422362) (lf 1597579)) (node (lf 55528357404677) (lf 756690506016423964) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477224663142137864) (lf 8486457135990288580660) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1657386792662171728) (lf 666609718919331852) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187979) (lf 12080021511) (lf 972891879727824932) (lf 1187979)) (node (lf 26941055082509) (lf 954848890426392604) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 100063612010550) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293449) (lf 7231844327605877866504) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 14362435670) (lf 972891880533131312) (lf 117108257235091)) (node (lf 33538661720085) (lf 8633995053186144632872) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764505) (lf 1053968763756265544) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178809) (lf 8191020978444014092300) (lf 3178809) (lf 3178809))) (node (node (lf 18143888236565) (lf 7527091320773662916632) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 94566053642284) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604253569890156580) (lf 128657088397396) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424613) (lf 1044943975133790228) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 85771236081692) (lf 1044946174559731738) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 6862999529118679597084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 12080414772) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 15571026043) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 100064618643510) (lf 127556100014118) (lf 1140957193)) (node (lf 4228259887) (lf 85769960816668) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 918836586618650682) (lf 5839167571) (lf 5839167571)) (node (lf 3277077) (lf 936823494652772360) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 819207) (lf 1044949475510583358) (lf 84022336846697872777953286)) (node (lf 135252682399922) (lf 981877084455125032) (lf 135252682399922) (lf 135252682399922)) (node (lf 122060489179290) (lf 117661435084876) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575436) (lf 1035911484024619032) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 94564711661612) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999238) (lf 128657222615126) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3482023) (lf 999887084514967574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 1053934681110429736) (lf 7453277327278972731424) (lf 106507)) (node (lf 128104984289417) (lf 7896026204447548293148) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 837769594302578742) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 7674512142180183867400) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940553) (lf 102262634921995) (lf 127557308121126) (lf 14026940553)) (node (lf 62125695672361) (lf 774711499716657192) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 1035930176930496570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3522845) (lf 8781505937789120135176) (lf 3522845) (lf 3522845))) (node (node (lf 88520954912905) (lf 6862891440528599253016) (lf 972891882009526342) (lf 88520954912905)) (node (lf 1405189057927249944) (lf 11275206696) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 53332690001951) (lf 112158239916108) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342667) (lf 1044943974596919308) (lf 3342667) (lf 3342667))) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (node (lf 116561924366530) (lf 819754093060210740) (lf 116561924366530) (lf 116561924366530)) (node (lf 109412288167125515646877738) (lf 14630715482) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391869) (lf 936842186350477334) (lf 3391869) (lf 3391869)))) (node (node (node (lf 112711552868493) (lf 94567060602924) (lf 1044957170078826528) (lf 112711552868493)) (node (lf 129204361732267) (lf 85769960620060) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 954863183003811894) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 1071931485487022088) (lf 3162371) (lf 3162371))) (node (node (lf 945853788618653843) (lf 112159515148364) (lf 1044946175633473578) (lf 945853788618653843)) (node (lf 3959857203) (lf 837761894499958824) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 116554944118856) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 1071975467697684488) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 756688307798474776) (lf 1071984269562069086) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 819749697698054188) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323032608) (lf 981901273710936148) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490135) (lf 972865490374623252) (lf 3490135) (lf 3490135))) (node (node (lf 10805829785) (lf 10201366552) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 98962489540660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 8053981284) (lf 7315693645) (lf 7315693645)) (node (lf 819738704125280280) (lf 936859778536783894) (lf 819738704125280280) (lf 819738704125280280)))))))
set_option maxRecDepth 524288 in
private def p34139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2412583390192054c97fc1d524711d7e39e875ea5fb113454646d18fb21b420a4c0eb029204fa97dc06903ca4bba97cc02107c5016601f8058a5ef03d401152f5853e030c91452f381b64932359c6b301394ade01d92b6a5e3039424280baa5df0394976c48701754bae12f80588d7f1ed435f52e980c64a02973c68b0d311a3e01b80650d1e4b42972d2a703ed4b2e1d892caa4b7496c04e52e3858648aa970c0e525bd1d1e3a387598fb61d6296fc06b059e02ea222c06d08891ab61268037013a1ab43ec8699009a0014963525d813a49740a0444780da111a96dc1d100c24b6a96ec33924714b6e07792d986724a0296bc27b002205ea96ac6071a514b3e9678446a5a71a6c38152d188de00dc1d8841707f11ac6358809ca59f006c05d46b18d621a6c02646b78d6e0272966c037029e0502965c5d708551dae34d876aa553053c95452c98d5a0272963d22d04714b160a99238a5774aec04e47c38fc21f0c31c52c3806e091c0148048a5830d8c1c652bf8d361c4295ec14f018e092c15e9239806e49b43c686f9046e00440029238a4db00dc34f86cb24d9496e92d823ca5771acc39cc7b50e714ae615682f8a47b027491e81f6a56f03bc0e7806306c60ce40bd92ad256b498436a4685802e02743428682a567074403092b28e9f1cf43a752b3871a05ec39d878d0db14ac6357809ca50b4a140f852af8d361a9a956c0ef027d4aae2a284c50ab614ca13ac06304e91ca63f08728a55300dc06381c903e204fc953d2610dcd4a963da8704a54700fc06e8058a5431c1c3c686aaa53f019c06b82ad01054a7610181bca53719f43e787e10fbd1a5e34b8774a5330ab40e147838fc21e0a3e8c7d30fa1478635a809c8edf1f843b746ff8dfe4784171529783c60e7a94ac03f00ad4a4e06a9254a523122405d528f892a15c2946c0d30d254a2e3ec86fea513083c2d3823ea50f1f2c37a52858dce1a6e3e5869aa4f700ec125927aa507053c0f852818072027492e8144a4ff1c3417347278fd61c9a93ec0b7073d49ee01380488d4b1f6c352519b8c7219f48cd87c0a46718e4919879aa4e3018c01d820f24e209dc37992798fb61c0292dd25b0de949de01d9270a4af0f448e5469380ce020a347c74f013a1a4c35b46818de21be4340868f0d321d3492b52758d62027292bd25700991d263e58748a4e71be43c6874ca4e3083c11c4057828e015a937c3b109fe0ffa936c049000604fa935c07324d30b8c387c6a50fb61c3a933c06d24cb120c05d5263a4ba027292cd259013949863e586c6a4bf0334914525d8d8e496e3e586b0a4b31acc8ea813e8e271a3c3895257800e0fe292ac0670372020a361c7d90d854896024809d244a1a62929c7b50dad494634586e2a46b48d4378524f839e04fa926c03f00ad492e3ec86f08ebb00fc02a47458fb61b4a345c7d90e891a163ed86ae801305f436986d70d0a1a2c357875d013a0024212524980c60aec923c0cd2481491601d8249046e07c4921c6f10fb21b8a920c1f1247f027491ed2250dc5065e0348196a4771b243da86f6a47304fc02492378d8648d63ec86988d771f6c35d52338fd61f02918c68f0df11ebe3f087aea45f033c0f8522d8df2027434786b4a457083c11b522985c6489e04e870d244b1f64356522381461ef6052839e80b700fc02d46958d2a1ef20cdc0690335488625691f48d2f1a5c3eb521f80a605ba90ec6530ccd486e10081c2a407480c39347158fc21c5290cc1272429485e32c83ef0a0548561838326a42715ec32684bf0f2a1dc42735211824e483e1848326a41b04a40de520b899a147c8e3c12909e51c5e33e91c70e2d4826184920782560c9a3e2c7c50c711dc63e98770a40b03ec32346cf8d2e1b3a3c0c7eb0f01480e3f587cca40318e43c287d30f891de63f58778a3ff0a1c1bc51fd8fa61c5a2cac0210b2947ee102807d037d47e632e813b0a091d0e16a828487b70f6c00b87430fb219fa8fbc43708c547d6333857909771f443e98794896312c405384baa3e7193425f84e4a3e300841ef51ef86ee0dec8f6c06b05aa0a1a8f5c03f01ba096402a51e9807e097402d51e7864603dc097451b877a146a8f2c5af0c8d478e37891e18fb21c328efc0a3014e15c2399c7d90e65477605380b70411476e020840b0cbe10228ecc03f01b6057c02b51d78e9647563da86c8a3a7102c2d785b50c8d47461848324a39f02b40598022a39b17e48e5c64b0b46472633e879f238f1f4c3f151c58082122c20451bd807e038c8de51c3892a02ea8e0c63b0c82145a8dfc0db007e46f60b28056a377058429551b9890e12e28dbc03f01ba096402c51b5807e097402c51b3823a008a8d8c2d30c31146e036848b0881145628d863d0a2946be24384b9014615c28d6c1e1041146ae28b85150cbe46a222dc06d076e116a8d4c4850adf01041da840a8ad715bc05b856aa34f121425c51a583c2121c2b851a3807e037c02b445b88b6120c22051a1890a10228cfc531233b19f43c0919b8fd61f728ccc7cf0f3b1f843ce51978542465633e87090f7e1f928c9c6450c7a0d028c8c6450c7a078c19f518f8cd615242118534a31b1514299518b81fa06528c4c4d109a6008a8c3c5450cd6156c2628530a303129c8c051858bf6153c22946678c92199a8c1c4a9095a35528c0c3ef0835) (ReplayFast.packedGroup 6 0x10ae032842a86cb19b41b245358cd614d2299c66b0a651ece335918c86d719b41b543698cda0da21b3c66d06cd139632684e484f3018c13c45a38c96168a2cdc64b0b351676325859c8f5b1f4c3e2477d8fa61df23a9c7d30ea51e7e3e9879e8f331f843e447618fc21d8236ec7e10db91a1e3e586868e471f2c39146ed8f961bb235ec7cb0d791cfe3ec92c88cff1f6433f41db8e7e076a398c73f0e611c7639f871c8e171cfc38546df8e7e1b7a3cbc7990f2d1e263cc87888eff1e643bf47758f321dd23b3c7990ecd1d5e3cc875687671efc1d947ab8f7e1eca3d3c7bf0f551d963df87648eab1efc3aa47a18f7e1e82348c7eb0d211e3e3f587ac8f1b1fac3d3473d8e7a1e3a377c78d0ddd1e2e3da878a8e4b1ed439246e98f6a1ba2341c7db0d0519f63f4867c8fbb1f9c33e47c98fbe19f23e3c7dd0cf91f063f2867c8e831f8c33e46398f9218e2370c7c70c711a463e0863887671d041d941db8dc2076a00bc691002d1a2634480168d0f1a1c00b46838d06005a33fc67f002d1bfe06380370dfd493e1b181d1058a0e3291cc03b25c548ae0778039249d1be60e386f8a38b034c3ae51bd8cd64aaa3a1c06b0e85468602091a0a317037c8d3513181c646e2220c06d0881022e033808a810f019c043444380da110a145c06b05150a1e0358286850b01ac142428980d60a22205c0410815021603380848113019c044511180d2462a0cac0690329064e0348192833301a40cc440d80821032207c041081d10260208408a1f70ef48e24f5781be46d2384c1b902be1aba383c0d324991b4e0e386d28e030a340de86928dff4a1402446f980c203b40cf817a8deb164c01146f188c212d2369c0c902aa067c942927a8d931efc384438f8e021f6c39a838e8d8f02740f846b5819249ea357c0d504111aae1648061041e0d8c13d87010fb61cd40e8833125811a36031836304f61c1c3c686ab0726000c0394561819a0b8a24fc6ff04ed0fd619893068727018c0e88363262205ea04ec0630dd21b943da87db0e0a1b4c96b40558ac2015485c9111206243c47f282bd039e083c1c99061019a02747ae81a1066a0544922409da0620e4c83080cd041e03bc0e78061057a034c19a824902a24914986820f057a00ec01f827724e21c0c38085a50f961f6c36386af0282027427d83f508da103c8984393841e03bc0e78061057a00ec1c98f5d052609dc38187cb0dea0cd47ab4393841e0af401d8335049248ac37b87b50dea1b243e5813f0e06053413b8f91051a4a4a02ac055205642c48748fe100c207441b182c9041e0ce413d80578e021f6c39a839280ab015487d91bd204a3f747a880c300ae41740d0815107e3074439b92a703e1015e01f80db00ae036c19c923885cb030c01d803f0416090c14f802f046e1be4378878d0fb21ad434686ab0d961c3404e801700ee051417283ab07e2127c27d90f5234243e28dec2bf00c6083c92a91bd1f694956107806300760afc19c92ad0672083c031803b057e0d8c92a827aa55b3cd4149827724ab4c5c38150fb857e42ac80e8fd31e96018c0e8836301de0a4c13c87070f1a1b640bd81a1034a415c36bd1d91f0d015636b8055204a3f7492a90fb02a2417287dd1bf21f5495619c80d324731cdc36487b50dee00ec15f8249046e082c84491b521fd015615f92391f6a075419c8055255a4c64066901280ab083c031803b01a600fc0a38055048248ac37a87cb0e0609dc1468151029a4954809531986720754107803b057e4ab48099315262f1f2c37a8f56a62b018c06986e70e0607c413b930d833a0a3434952ad841e018c01d80d3049248ac37c86f50f1a1f2c3658703027e09dc075828d24ab49547bb5239841e018c15f91bd86c609ec38187cb0dea00ec15f93031eaf0924915473783a200ec19c92ac8daf407436b80d1019a434482b91bd21a51b5e7e980ef21560d8c15f86d7028e1cdc0ce930325651cde01f80d300aa090415f869301060a3437f46d79fa600e40e890ab06c6034c15f8737033a020c36b87028e6f3f4c077803903a20d8c031817b0daa1b5e3e586c726064ab22b0c561261a40c22b0cf57247242c48558ebd203a3f4c98185608107018c0338279051a020a2b0c0ef03a2032401b836300c60afc36b818102f606742b090d50e6e053c82b80d526291cde0e88037057e4ab436387cb0e6e4b0298ac147235915862b081450d961cec1c945618ac24aee95d83928daf00dc03186d50dae1f2c3da86c70e0a4ab413c814f02960a3482b92931f0d48e67ab9303059200ec98a8e8d205640947da80c90496018c10781d5257a48ac91c90130dea052c3e58f770e064a4c1468276a62b0b2403081d1262a0d8c107827b0e021f6c39a92c0a62b4c5487444118082104298ac2c903a23f7476292c584964b12989d2610e6d4c46952827aa61f15c42b9930189aa1502952d2a50dad49b607184b49eaf4c0498681d126063d5c85890ab1d7a3f4c15f82550192054c960926d0e771e3439d4f5783a20b24982930f1d963f847ab8153017e48e2987c2c903a24c1c7ee8ec5258b03249625307859200ec983530584924c12986d0b922223b5c7f282bd0192092c0a9930b839e4c2619a9238a60f07441b1922b07261bd43e58736a60b0934765530386620ccc7e95301a03a40c4746902b1f6a)) (q (ReplayFast.packedGroup 6 0x1bc41f6902500aa417424f903b1d8943d601281a10dfd40ee15e8249019a400224fd05d204a092415e849f20674cac7ee449f838e033436586c30e261b8c17181f1051a06740d0928d1ea1015637883ed0492409415e805501a2032487c8ec5093e3f7491586cb246208dc10586b58d6a422202ac6f107da092481282bd00aa3b14800d30b1fb93fd624a931e8d5f0ed420444a385b2470a02ac3ed204a1abc02a42e580e6044c35e86a680ab0fb402a8f510de2409403082bd25e6057c7ee8f8b01de0cd491581a5005a128c17286c521121a9435d807302260a34113c313044d1dae2c785c08e130cd49158701a47608f2251c0ed00c20af419a82e52112097487f405580aa1bc41f68249204a0af424f84a30d5f073c7ee44a383be1c247c580ed00ce036c030803b0d5e08dc10590890e0249d493084a28e0343d487c86b59eae43fa357c6f723aa128e09f8fdc893f0cd47ee43ed8de2083c1f682930186018c124849e87db1bc402a84a31e6a09241f681470d5e4bd40ad87071d191abe0a381df01aa1abc7bb8159249a3a321f6c6f109463cd438083ed03923ed2257c76b095d0fb60668249041e018c24f828d1fea3a3435a8f7707da036481d92cd0092014481e802b082e40cc96090348d6b033415e803b004e1ad437f86990d3a1a7c0ce873f0dd21c4c34981f705ce0364252903a9feb092410780cd00c6127c14682bd251a06748c283351f691c06251926f20251b4e243857289471bc498e84a30da6054479646d384924baa251d31d0de21c04978815b0496071c066820f00c61b4c998849f051a0fb406c8fff259a0124028802b082e3fbc7fa92c120010fb612580cd057a00ec349819d249207c437f846d0dce1bac015869b250e1c4c028927705ce0fb42d284a30972452c2b79156a663092c96b52cd819a018c15e803b25991b4e12592d70da63dba978d2f1265b054473a52f184924b5c73a52c9a5e248e2380c0d3252a4c743788701265a0924069924d25920a341478fcd251a4cbe093822ca65b1bc412492d70de14cae19a922a8e03034c37882490e014a8614b92a0a6530bfc1b2532788a201d2378d01d0de242aa87ec485096543d687e8471008243d2992c7270f8d4c8e1da850908110f7e1da83dea6431cfc35b86990e9e4c8297ad2f520254c86026800707ed440627f8144a1fb11cc88081e721f94406236847501760b6488046398e6218e298fc2d90c311c0698e86f1041e07ac380931ea5930334964531f819a4a1235fc6bf0d114c76378824925e94c461da8410a5eb4c4493792f52637054c7dc52a582f64a9413d5317892615ba988c6f1041e018c97a9311262e3cfc14980c3093d4c5e0a39317017a030c9268e4ca62f083c0319319262e393298cc14725e54c5e149849ea6234bd40a3926f0e0e3a8a8e9d1d30e054c1e30e82e6a5eb1bc493792e2a5e31bdc392835aa5d74b5c79652e3a5ae3ee296dd1c90b414b5e19a92d3a47248ec91552c9841e4a16031849e8de349bc82b86f125924a12965c6c324554b26120824f21ae4214964814723d14b2606681c705761fac7a581a103e21b94352927905264a26039800504ed1fae06980588d531aa437481f08abb1e042ae85308de349bc82b80cd25123af43f58037019a071c15d806302b64b1c7c392c9051a4b2c01590c30de2067434980d921a2432402892cd8d321a7434f873f0dd21c4c0fb84a505cd1bc60ad8037019a49240f8846d0dce1bc434d80508de3432437852cb806e033415d806300921bfc34c869d0d3e067439f86e90e261a4c0fb82e701b2129486852c98576018c171849f0e22001434d8048a58f071c0cf80270dfd432620b90d321924b0627792bd876a0f8a378d0d101b21bc2956c20d005209dc9698048a51349bc82b80cd25121fae7a581a105260aec03187eb000a127a950c02f041a01cc9508276a513415c06680d32512421402c825d21ad4aae146819d25194a26031828f25114a9e0ac8048a513083424f528584aa3af293dc3bb0772191a938c049246e48aa937c3a500a91bb6106831d04ee088c3768702a4d7036c0af875c868706941a1525b8fba1e5c2bc5255818600bc14f87eaa48b1d9c3ee51d3a50e48e28c6c14f24551abe0dc86ae80af015c13d434381da0e4a19dc33b0c7e0d0a8c2c0cd248900260328008893f0aec24f468d858a1a323f5c05f24d51fa602f92f48fcf00ec96347e58076496a3f1c04123a51a3e23b868e8d0300f43404393858a0e4a3f0c06525951f7e16492da8fb700f494447d988f249ba0a4c1c902911f4e02092ea8f97010497847c983924b323e2c1c925791efe1619270809b00dc0264049806e0122027c037009d012e01b804a80a300dc02845df8cd2177a2eec6690bb9176e33485da8a6319ac298459f8c96167a2d0c64b0b4105ee030817a846f00ec11b407780be01da13bc06304ed05f6030817c830301840c043fb807a0fea1fcc03d07f101ce02f8072884f019421343f7807a0fda1ffc03d07fd0ff601e83fc82ff01840bf423b807608ea11fc03b047d08e601d8238847b00ec11e4145807205120a0c0390281050e01c8142827f00e409f442580ca1092214c065085101d602f807480f3017c03c47b589564612190c64f064113ae32684ea89d3193427444e78c9a139a13dc06304f5) (q (ReplayFast.packedGroup 6 0x1a7c13b8049051a009c9498f7680eb009420c845100964abc03a40f3813a020c126805501060274161820f02fe3f941b1918504f60674381869b258601247e6802501e505fe161930a81e74a7c796409d80aa0e8c04182c3041e018c01d805501e6037406b80e101ca3a3476b8ea31c9a09bc776836303420274952827b229607cc00192790d464ac424e807481e7020c02a80f320623a347da82271e6a05fc80981cb1c5a38ac161820f00c600ec19c83431eee00b40d4814901d61b1436591d50d121a9435d927924621acc9448075022a08fc14c829b0aa60f2c261858d07e60ecc3e043438672089c79a8343203247ac0b1903c86870b0c107829704ee1c0c9438279a1fe48e2113c17f2026072c161820f262a4a1c13c83310dd905fe0bf82271f6a0cc40dc8f77033a0754075813f0d8a1aec1f68279a03246d481f417f82fe089e79a8fb50586083c19c81d5044e3ddc935824104b248e480c86f3052e49e413b42278586083c031803b005a03ac09f86c50d96475434192310d660eac11f846d07e61694205903482ff0b0c107929f251a4064146824504ee0cc48e940f381060b0c107806300760154113827904de0d0c24d8e171c323b5c751836307261a348a5809d04f6000c079829905361a8c0f9870524f201d42a7925325621f1c2ae817e89370b0c950849f236e425a1a1c2c3041e0684830836304f61c0c93087371f7109e624d8eb10e6a0b0c107836306864adc13d8703250e09e224dc2c3041e069424d86ab1f2249ac12092d71fc909e67b7926b04824c0c91c4227810609e41138af31d633b5c95b8e7495e7020c39a849fa56e43a47dc422781060b0c107822709373b5c1c7c3631d9609ea113c2790106089c7ae92b71e59089e13c8083044e127c0dc838f09363f94033803f0586018c01d81cf25ae49d4120846d238a07fc05d422784f2020c11381b9071e1cd67f290ff25ad126e93086c6871f083c1c992b701da3dba13cc0830586083c24d826f04f23b5c1b1838f04f509e6161820f04f20674161820f251a0a3413b870324c21b1c0ce928d051a016410782c304ee1c0c94382410e670cc491c449b8936067404182c3041e127c76b836304f61c0c93087371ce9127e04182c3041e015413c82c3041e018c01d928d051a09dc93c849e8ddb091491c46c7a6563f9224fc067007e0bc48e281ff017611b495881d1039e3f9224dc19d044e020a13ccf5d06c609ec38192610e6e3cb2137c1d1038e4182113c0550586083c17682271eba015e1b181d10662015a113d29f251a3ac476b824507e9020e02a901d2156020c75e849f1e96089c3639057038e09e416880bf004a00dc03086ff03e2090437386e50dd21a6c3528745009601cc03a828d09361acc13786f91f0e0be437680e521a1126e224846d0936434407284b48d8f01541d0822684f306841d09056844f020c75e849f1e9602fc855901d21720b141b18279044e1b1c82b422781063af485590b9058a127c7a580bf04f24a848428025203a452c34c804b230a0904351807500e60a341138f870dda434422481d1006e018402a873308da2bcc359473381c212ca376c4192192430a113d14b0d7203b4113811284f3407485580831d7a127c7a580bf004a01540d090570e66012482f901d1e96090402a81a120ae038485590b906c60b14376873524f209e414682f8a0bf42e401b86ed217207441b182c500c21cd439c874524f21acc13d905f002214b40c04733a1721a6439986eca0bf0b4c86c8475090243448d290d4893f01541d1901d2156127c82b90b9223a020c75e80c721d1127e88e905f048201540418ebd215640748e181b91f0e009c85880ed22960e4c35c820d0226127c842511da0be01540418ebd033a44728e1c0831d7a417c02a911da53e094c842505f80aa020c75e901d2156444c82b80c7223a417c8c2d14b0d32012400180050725452e1b182c50da24a2c88c801104f5447606380d7033a4a7c8428693051a4ab4162905ea2330d8c0e8817aa2270e9c02a50e9858a0d8c36350b1874242e2041c08304824a8c02a508f873202ea354c5ed0c860c9c115461b8d5201ca041c055203a42ac30d90570106417e1d190b8a0770b440f392ee8947079c251502b826204dc07b83249fc3186430b8fd38b1e17b2041c2c506c6020c7a581a101821b1a041c363058a03740418fd3260603bc959408386c60b140ce80831d971c14579c7390ddb4c0c92746c7838e1b1a30dc0550742186a36bc0dd2499186e855901d00aa42e41b1861b1e961b5c842825906764c0c1bc8af28daf08341a186d68c37407485c81d121560d8c02a86ed02be3f4c9818f8701de04fc30d86c5210a1d1494f819d02f51bb6855901d217201548f591c5210a186c7c382f12525186e10682c501da00cc1c992ab0dd9127e156822680ab015424f861b1d96054c7f0461ba632417c0a88fe0893f015481590e92162186c982849e8c37015485890e9058640ac8a5905f20760904122911b211e3d5c88c8059014a029c88e84710c36444a88ec0cf038e018401d927524c24cac7f0461b88ea44742d9861b08160f042f6514b81b640ec87fc24100b140ee02a90e9216240ac24fd2d71fc10fb6019831d022501561f68055093e3b140a98fdc8de349ec1f1449fa63241740a88fdc80ab) (ReplayFast.packedGroup 6 0x38a499252898bee09cc1b485dd0f561cb279bc4ab00e23cda93cc7c10f42166a937c7ab0bb91cd639a85dca2af19b41bf9156929749bc2fc85f3129549be49885f1126949ae11282b4a4c71804460525d8972119a929c06d00d24c02924c203037d484e03391d780d206fa8e9c69709cd471603380690381470e056809f09711ce639c8740a34b3d6427251858c92199c3e7916b8f3a1e64316859c96532ca458c83d1161d456626684f10a2e1464248856ea2af17dc13987c70e4e0d923a3c47707620ffc3a3842aa29711ec1d885a707fd4476077906aa227019423c873ea1ff078c1b88192a1f303840ef80baa1eb0384878c1e1017543a6249840ea1b30b3c1538284a1ab00848309189026143468688ed1049a42da868c24904aa3b0a864c5f92001430e26b85110782191a85cc4d50f1542c62c285a0a15711342258f14893f127c1fb40178ebe005a2b2c0e301aa3c6a1fec471082e15941fe4073a55e01ca84bc7970fb9422603582d50175421607580ef1e0d41ce07d819aa0d700e492e417b839e05ec95a8140a0c316443308646a0bf029c0528616a0bb0bd403f82b2a0af1424827c491081d3e462458f90a07f07249318142a07b0dc43a1503581ae021a819c395061a0dd2818c0810385409624a91b0a03b2fec1c18b94a03319ec909501386663f5a800c5830b393f9625f84e69fbb049c1934fb981ea064a7dac4cf09e13e461de840a9f171e7c3d84f8781020ada7bec21106493dde22e84b09edf1f0434a86229ebb03640434f598eea1f727a8c5450af53d2e26784f28d7317cc35c4f3f86120dea79ac76f0f3a166c31984e49daf133c27b4ecb86120ca2762c081031a070275ec7610f253ac6331851c9d47133427a4e8d8f821eac2ef4e33899a13ca718c4370a8138b6331833e9c570a041bd4e198ee21caa70bc4370a752bce3c985789423198c28f85168f17063429e47878f0a1ce63b884e68e6f08941134455895617ec22a47358f1e1f1a399c4cf0a751c5e09683288e0b0a042f446f98f8e0bfc39383688ddf4a6c33346ed85020dd2368c7650f0d1b1e18483748d830bfc1b446ab80ca017c35546b980ca018c35246b5825a0caa355c4ab08a91a962c285de8d470b541b892968d1b00ec3a68749246249d400682388d13019423d873e8cff47ec05d8067037d18e606580bf01923d622c6c3f90acb4b9c026455d83c2038c976438d807213fc3ec91d702890afe15f838c8993163c2f344c3857e4aea24fd2e7009512762b3849b89aa14ea1f9c0a7014a4c7c2c7861687d30ccc09f439381f60c240c9434381ba0e4a041c1d5067204fa02bc0f503ba06cc0c940558326065c07e853a809f0154027805701063b141d3815b20b9015e8898057009e056c98d4337866e11cc23e9156866f45ac238915884f3008407b80f9082202762db85b90c8d015e0278057013a4cb4751426f8672493a02bc26f009e015413c8e8d07420b0c107805684f3038494a426f809e027475e911302b6415a111c3c1077e191a04ec055009e020e0a386d6809f015404e804f01063b1406383a720b9023619c8737247608da041c04f204a0274046808f0122020c02a911320ba03047a8822304de42248f5929f055a4cba137c0cf21f2024413783a321e109be1058279066208dc37b91d52065088e82e90251c6238cc01d8f8b236e03b40cf9089041600cc137831d0d721b04368924b0cfe1bbc37c817d09920914105823704721634111830106fe0cc419b863906c909e612286b484ef118c043404f813a015413c80c7009e0e9c809404f813a09e405f80c70122020c02a804f04ee3cfa14dc78b0ac909ee126923884ef09dc1d08f5c84ef09341a1404f84f2020c02a824d0746013c04e8279018e020c107809104ee0a6c8304277841e4a4c14682770e064984943923926061b1a027c09d04f2020c02a804f049a031c1d092e2809f027413c80cb018e020c107808d011e024401d8055222641847be907306c603b4013827b254a1c0c0ce869b250e1a1c94f83ab209e091c027927707d21694835838f890a102a13cc09d010601541c78e8d04f20e8c81842798662023c04880bd04f20cc41c8c6f70e720e421c7c05507460e3a1e5c4cd09e10ece3d687850a610e4e12f8058871f020c107809d0122015c05e8735041e02441c7405780ae3b5a1a1c20f05370d8c19891d304f5027602a83a3013905fe0e390f4813b05fc04e9025010643c4164824d20010a6610592c3246a08da0bfc055074605fa12cc4930815089e183832483e7058c926417f80aa0274762808302fe091414c417f813a0154762808303e6015404e8083204a43c4113908923d609647a88331053641740d0817e8537080c935833b1f16069450841f383e63b1214cd1b7211109be07683ec83e743c406e902503e6089c84482592571089e19882c9041608dc37b91d50e6e3f720f9d02505de0bb48e2928d0406067482e817f87e23f7204ec05507460272079c7170641027604e80f300aa020c0bf9031049a3cd401280490d32492c399417fa06205fc12681cb202607cc34c92c300924064013929f03723dda0f9c2c3041e492c9459239071609ea0bfd03102fe404c12680d70586083c19892390de61bdc93c86e904ee4c340f8417fa0620b0c107824d066248e4379923124f2)))) (q (q (ReplayFast.packedGroup 6 0x3fc29abc547098213929aac4bd0a394d4e2fc861ea65f082c9975097a12e15fa9a8c52d0ad94d3e29c8194a69b0724066906a8c37030430d534b8082145405980af1e9615c29a4c1d709fe05028a4d149083245829a3c1d50b85045601681a502291af635e86d4a68b0af43f253438a5614a49a0c4cd09ed3a9674f8ea508263a8299fc03f1ce24cf62098e76a6770ce43e24077853e01da34bc6970ccd1d5e3ab841aa673191431f851ca66f032412582bd0e7e41ac34c800300914cd620a9152a667105c8ba5331841e1f9a93bc2c324ed0a661238298a2b3198c8ac532f8486498a996ceed089e393a922c18d24894c962a392a0a0cb419420b90668e971d2c3a491d524ea002c0a0531d8b0a17cc2ce52e3a5c63b0a3abc7570fad4c6e3ac86f2a5bb160c2cd45c385924b722dfc5c30c7616fa98cc1c91e094c560129224a61b006c1f15309886e179a88ec339059240fa72cc08108d5395e1d884249c8f073c88e4e459c8a396472081a11cad39167228e47034a3a02722c1a9033e39127cac21d0c02168a45dd3091175163600a80050b19396e0208e5b082e10647ca4e5b808200fc72e84131cb5395601f8e54a61312b446453058d321a2c1fb53038bf2202297ac4171e01203e40784ad10313dae05980af008215cc7b58570a5e301042668518a5d700fc77d4f6b89aa146272acf6b25d6055c0a88e54a5d73dac01f8e67029a39627b5c15b02b2054c7b552e7847e48ec0a252e384863b4295cd2b923f14b5e18383409f7700fc7dd8e7702a23a927ddc15b02a63eea966c90315e54ae63bc8790a55702cc05084b8800f1a743a5841707ee001c02542bf83960afa931c2bd0fcd49760a993088d031a0411c5249851649161868376a483082c1658238a383473c20551978c1a163c2dd508383964902817c0ed034a05f2813c5370335406e29781809fbf073c07781449fa703540da86929f670754075814d07d13ce626b83c30c8d3cbe050809f1e570edc0114e65858608fa714c1b71f7125360ea8144926b10bc24e49318f821eac2ed492f930a01c44ae49298f9e1e742cd49218cc6191a482c5ff120924461e989078b0a166a482c3d10b35240e2fc854d119f0f4c79a48cb8c66138c2d048b9870e22e2463c087037d231621b846891831d9c3d148b98c0601c445ac7c10eca1162458c43108cd0ca6185812506511ed62a792450f69218e04082b290b701b40358fd2909b172443181af00da019c03588b1116a213445c85ed10b60acc15a85eb0b0217e416d82110c0a18843dd859c9173217405680ab10be1854303900f066a439a45ac8b5069e231245ac1af069e22d42fc88c0916b22d4033806b11820acc15a82db0422188486487bb8f3e1eea45ac06d00d6181430385eb118d22c605588e5015201ac0348947119e21ac11990af20460d8c1cf90be9157049c0dd486392a6232c1a788629113019c03582b4855f089415741bb80ce01a410181ba907f1e6431784e6835f06bc47247fd8666420a25bc06d00ce119a0d7c1af0ffa222444a9297124a22140338069096e20fc0e08129025a20741a4889c896f05e425b4895815a027c036806724b922260d7888506fe24ac3fe83010cda2434326854d112a254c2fe88ab129a254c49580ad013e12e40358889095a23da455c06d00d617b42c0858f2336196c4a3489580da01a425e84c10a822492446c2db232d2226180827322ae0ccc7ef48478b06192c8cd482d905a3cbc2258f2a905b11342278ff090273ecc0ad8e64901b12ac92d4809a12e15ea3fec8cf035f06bc49747f38bd617b42c786188dbf1dd427241af9112019c03481af0dbe20243f99249035e211a3f9c7fd06a21fca3fec06700d20704096835106961ff2404c6df108e2004406854d06a22022406c80124264aac0f592b90eea1e5c2bd855900da019c0348351038214fc08084e709822032400c06700d2492236fc37f0c9219b4931882d0dbe22c42a687dd0eea1e5c0338069100207ac0df48018a9a15ec2ac854d00da019c03481c10a7e040495088b88dbf019c03481bf0382080c096880106ae22320d7c88906fe192433685511156204c93188b10cfa1f1c94b86df0f0222e40bc91bd116a22542a8819d0152027c0348801041207bc0d7814d1f652256033806b00d2147c79c902705260a5c817901b074e46dc0b748139156244494b8903252e24a444488ab112a15441bf86490cda204c30087c70f0246f448f929706a202b4054806d00d615c4412851f238217b244ac6490aa2204c1808657112a4a5c4a7837f0c020c041398e29120705e4494489586fe19b430087c700da01a448382730b0a38a43488179097a15044814813860215441a5835110260dfc4828931252e17dc139892102f238a2409c06d00d624144098895240e190c2f648ab9112154495c8775126a18ac32b84e511820f4c45549358cda15441bf8649259a24d42fe86eea59b15441bf86490cda180437752c18f9e199a95cc37f0c9219b43eb87dd24c6195c33352b787c611a2959c7a10e314abe33e86df03614ab62c2859ca55720241a888b0a54b108c29852a18982139a94bc06d00d24a4a3bbc71d0eed4a4e2678540a51700940244f378b5a191a47fc7c10d2a187a25bc953125602b404f806700d223fc25b8f369c5319b4035806906d2) (ReplayFast.packedGroup 6 0x153c6a4548fa3fa18d631a8320a91b0e0c51c548b825214a2a44c5f717b5521e6ef85451be537466e885451bc1521606b869295672acc6e6854b157d2ace2a28551156530b660785491859520e28f8512948f291c524854b1859291e2a28551148d5206a4085450a9e352aa40cd570a92373aa3fc4a70af151f62ce947ba332199aa3cc63728e51bbe32486eea8ef190c1ba54758e8251ce8fe879f064251a42d05471878e13da0d8c101036151b6267946c907b154441e546f8cbe191aa36c4f128d70edc1f05469878e040427b4d4d986a15445294a919a9a2a442a78abe9a9b155c2a88d54951335342a78551151135366a68557156d5196a328d5728cf155c56054658a9e154454954639bc6153c6b04a419482303c2ab8a489483153c2a88a4098fb193c6ca944317652a5e63e854518fd2a5654a85450a962a5a54acd7d0aa22a52a30c6010f31517e10e8b7ca8bb0f4ca2dc6df120d51661e989110dbf1b7c3d15457898212fc6d44aad8aaa2ab2a2ac2030385514e1a58ca0a8a317fc1eb91a4955b151c2a68aaca89f0d2c5bc544d87ae3cd2a19c395286542c61c1821d0e821e7c85883d31a5d512e1a58b82a8870e0ca215449862e466aa23c5470a9a30b2a22c5470aa615346a05443843a5082a20c10d1335115e3348456a87f4cbc786542da85a1e8a573c21b15cd115e2a98456a87b1534530543b8cc20d028d2c64d234950e61ca9392a7bb4f741904e8d8696322222bc3d70bea19343ee87411d1a1d9c3cf8457052e4dfaa1bc34b194950be2f9942ea86b0c341ca8376a86719849c95431a86218042ff8ba4a8632f1c3018d5aa85f17dc2fa8ba2a32b18f429e4a87a32a0a8a541ca87285e2a0c2a78a96a85f15442ab8d32950f154c2a68555150d50b63ba84eaa85709ac9b782b6a8533d642755427861a4182a12c3bd0916110aa11c64506ed508633485850be6507e8e4859c926319a42c285f31261507624184b8a837029414554198cbe1712a0bc7d10ccd505632b8c90a827266c1a88be8a82315ec25dc4bb0ccd4bde03684f109e60edc97b540f8042111a9f1d3e31891503615483a8a81719243258c3ca81319243278898a80f008414580b9088d5016101903095e71e0c5795403804204caa00c35913354ffe4f6834919254ff617882b6a7f7135c01153f989d6139418e88ca8d4b17cc35253f7820240c29fac1fb01754fce3148666a7e306140df53ef8972038c0df53eda78a4fae52a93bb87022fea527d3bb149d4fa627493e78eea1e8a9f2c2d705154f8e1c28ad4a7c30e1456d53df86aa2d6a9eec63709cd4f6e07184b8a7b3123c30b53d7895a425a567c385159d4f563d793d38f72187a9e8c2c924b94f3e088810f12e14f3626c8646a797136475847918f021e42360c37d0d814f2617a82b6a78f0fbc2d453c586fa0e1453947b18f62177a9e1c6670caa30aa9e0c3d323e54efe56b81111b414ef6324864d184529a61be838514d140fe01c903ea7770df41c28a6c97ef29441c08bf6a7733e2c2ce53b78be237fa9dac11115a54ece3258e8ca76301640b353af8222242e485834b115d3a3633485f31d191be61be86f89d1b161474646f98cda1be29d6ce0b0bf237ea9d5c2d70c2d2fd632b8be894972fc41c08a4a949f2fd41c08a4e988f19a46244c39988e30e42f88c3a988f17e42f98c469173155c45c530b849a4c2a003c0cb000d4976126925ca5130dfc944530781a24c1a1fec0cb07f9456628f9158871b075c1c6408d8592023213cc49304f14b1615e92c48d1f032c347537f8be64dfa8a4c49922914a9e01392a6822b03b408a5327a66a459280dc1d3203524462f98910818b031499350fd81ca43f287cc2d121f14b1e0f0857282f703bc0bd43e983aa0fa2355c5fb0d5501d6062807482ab055496347e188ee1f823edc2c70fb51f6601e87d8a6bb07949ae534f83ca4d3a858c5f321614ea62a68fe4829300e40a447d381ba1f4a813c1e5204d4e869d08086888b111422184cf274f0edc27b53a587c213c29d1c5a70b194e860528286a73f12549cec2d701754c8e2489322a73712ac2bc53998c9e19b41be87c0a72f08741515395831a4daa9c9c30d06794e4619a9384a71f17e42cd538d8c8617029c5c0c90b1948d619a8153049a03ac013938b027e025c047823d246a01229c5c027049a1b2c8ea92310d3a08f404892a6a71348dc025538786120dda1fdc3ad07f51a0624782d70bc618522c6c58d0d014e161058245046d4e0e24a81e70ae139961078e64a7032aac1c08cc8a6ff0f5c8584df9a6fe37e42fd85f91ab537e69bf8df90bfe35aa9bfc5f10bea17cc6ae537d870a0e1c5b5537b8cb2195470452d5a5aa198c330904ea5ab124411193750811452620b91489a4b4b54692537986f60a9c8f753779dfa4cce9999164a6eb198c1a04d6387ae0f4c5864d1f9ac60f4468f4073804a01ca813c0fd204d4dce91d8142a6e3082c1648236a6df034c042536d84b60a9c114536b899e14f29b4c1e51f714d9e93d8022a6cb0ed48d053638a9a46129b0c9ad13360d2c50742598b660962039c0bf00e601229afc15b018e01229aec48d0a7215c29adc593086a179a309c02701920122308c6110172184a934c28105613dce73081531ee501de15e829f24d201da9acc5ff0b354cfe99f8415082e)) (q (ReplayFast.packedGroup 6 0xcbe0898c3529b642c2089c675065e26546d4811313d6482ca4449eba96e2f542a2866b0c960e0c1a587dd0f1236fc8de949d194926264c4835116e926161ab89848ceb0cbc4ca8da918fa19d45be950e8ceb1514a18432f98fa0cbc62445058cea46f2197c9951b5231f408989eb040604a40de817324162df4a6b8be10b0a17cc2a2866b18561314282832f0ddd27ae5be89ea9917500457849eb98fa504c6d44995932a044c645920b2a7e36a44f58c8b27262654a9f94b71b522f8e5de8c950cae37624cacc8b272631f4645953f0226482c4ca8da906a22f8a7bec5f31bb1322e63e8da90226322ca5b8c31177a376c6d5821d0caa54e26ecc21d2a7136a663e90b11b524e4c9058cab141e0d246274da99b52508463e8dd9286a05cc2a2866b0c963714627919d17b537666d48c7d23de313c0b98dc50a8a14b4a1084c51bb136a68588c7d1efa54fc6178da92726324a6d4c4fb069236a27bed0b11bbe322e26791fe98fb536c08947cd8be654e23dbc6550cae322a1ecc4c52a6d044e8588c7d1efa1edca9f8b7d2a7652842a68649033a1614a8794431862227c4518be929f2130432b87cf0f9a516c348876f079a0f640895541980e0d2c634553b994a0d2c624550fa8962db2a4bcc4d069632a257ecafd15e11ede7be8c7d2162543c3db4f7d8be6525a3dbcb7d1fba1edc652835114111ede5be8fdd1efa474410892ad0f461dd43db4f7d93de0d4464a4c7da162367ca9f8d831efa31f46124f7daa76367c5be8c890cae3df4a9c553f831a47baa60c35113bd42c67018df317b63694a6094210a9a192ca828c4f2162383aa7bc4070b8953066d294c12a1e53dca878dcd1bd6516468a54c19b4a543ca60553d87ae50b49bf54c19c1e377c260854d28b234baa10c6010be62f4a900c7810f650a46300864b05221e643e394210f721e3c310828f2a4d0a4614887b90f3a1ebc95682952a4d3766a60864b240216145e98dd9233b0e0c8ce5201a4020e0ca63953d170148063a087dd24021e248de8c92aa7b48043c2550182e65402a9dc6010be62ebaa9cc66723324ab23bcc7790f9954de32e813b0ab61412573c21d15cd33de1eb83d319ed141628285328da31b4422955359b9e151c6c755339636152459e52cf80da4b3aa98c4332985542ea858df0a4030bf432e87ac8ceb05cc0de432f8cea19cc6158be9098a46f432e832f24012b9e5738b6caa5f12ac84b552d878e11a2148c5850c420a4414e93b9a772549aa95cddd237a370a8ced19d23792a5e2a68a96aa53028c05b84b9088e118aa93c5850bb9549610e82a32a424ab28ffc18d0f1615048ff94f2aa4719a48e48906aa431c2c3d24d7f8a9a15146bf4c1b8a9a151460d53d38f76188a966c4ad259908ce11990dea4df240c9e9477d8f82161493745058efa1412949c18d2525547e2118452aa3b49ec1f054318c96510aa17d42f2861546e3259420aa334f9c2d155178a2e14642488570aa2b04cc0de5513814e15caa87c18d2a1d544605b84b2a5734ae42bc47b78f6e4c92a87c30923dd54363c085328f6f0404193478d8f1a1edaa85c6071bcd54262a7854d1811541e3e794f8aa0b19a4707483f8a9a15e43c9876f107d540e2468442aa0304040de54458caa1a5c8f946bf879e47ca182c4a91bd10c0e24c85590af1044e1a884e7060a0c0c35f81128e07043c9924275841a1a1c38182749a6351146984d7d8fae199a699c4c108460f3c25384e508a61d943b947b389821eca06ac1bd038203540434d319a66153c2a28d309a6734cc2a48d7ca9ff18ac8d254a18cd25282641c6570ca6320aa7ed4bb12ad53ee16f82a0a9f32fd43334afd86962bf26e6c54d0a8e3732a7bcdcd098236328ffc0a923fd53d61d28376a9e712342b954f1895a4bfaa77c54d09d553b601f816ea9d745d483e857722f553a6a6183749b0315146c04d838a9a15146c154e7807e05b297fc54515e5052e16483390296032497f498586962612651c6570ca6328aa72c25d02dd538e25584ad17f92bce8de855b15e553862c586070bb92f8632b865517c1537e32b86eea91713c4a4584f6a9bb0c24a6dc12d064d536661894d78ab630aaa6ad20b2825534e16d83a8a9a3077c0de54cf859e035c17c54c58406070ca628086a99b46d40b34c0d8a9e151460654cb86ee0de403594c2a99301a4035837898df195c63754c7977646f45db54c581a6059aa61c3110045530633586691bb131be2a7854518dd52fe23480d90971323632a8657191952f61e28022a9770d2c468480d8a9e2032a5cc8cd0692206a4d1c34b134552dea4b85f70be22f62a5ac38317b552ce1ab8992a6c30d5c9b054b186ae274aa44c357141136a64f6920b1b51343625584a71a193af62298ebd0af1382ea448e0aa7ff482c9ff54af869227b24f5c35713d551560949454a95b122425c54aba31213daa54c5c10b7a529e2498408a3ff02d40f391fea94b0d2c64a54a3869632624d1c35713454e4e1ca8663272552863358dda9c17382c2fe8bd29c4301c4710549f843a472a3bec77d0f0952760b99434a937195c6525499858248a25bec395067526364c6835116f92ac62a885451561525e5ea86011bf952561c18a34a92718c4190547587060874a3a4d438a9e15146a1549180b205ba6a4cd490a9215146aa4d499b9a) (q (ReplayFast.packedGroup 6 0x150424e81e50175558633085c089a7133c269819aaabf07740cd555d838606fc07a8132aab70c3c0cd5253a4a6545401155598a1a088aa65c0230312532aaabc4d707894e569bd9394a93f070c0df8121293d0a8613982a0aaab0fbc6e24ce58cda19a46724cd18cd619b466853cd8cbe4f32a4fc0690045486e034806b06f543b68768d8d0a9e34e2876c54d0aa63552849d49f1b1e154c6ab4f2b80da3caa7adc12724353d560f38376966715345994f479e8e43b47ad829721253d1e7a3828f053e3d527a3cf4705264232490d4c71241554e2a6857ea16316fc85890faa773062c9dc492189aa2482aa8c2cf05090d961398364aa23028ca8840c5806203127b9cf7302b2053473c554f98d255361a889c6aa8b078c0cd4c8baa8a322aaa5c37f06fa2db2699cda51a6637caaa4c0eb02810cde23c83369a67383c6978d751a66377aaa3c401078955161aa835713054ca61be9328aa870b54145553f825a13dca9ec645064d22be05188aeaa7718142f453bd8c9e4ef2a79d4f30a8154e6248840aaa6f13fc7235535833606f2a98c43308c554861838920a617054c985551589ba062ca8a9503aa061502a8ac53b0a7a110c0c591ceaa1f02ec0c3c569030e14f2a6dc023242e536aa86c661298e191aa83c3b5238153e61da92169b07360ca9a54db82420c9a97ad16725ea45daa6bc1210045485e18580228ef31de490b54d5978a2ef42ad8bb8a98f0c3c01144b3890e12caa5cce7d09fe3baa99bc03b266d52be2a784a70afd07ee2b581fb0ae5527e2a6854f1a7534ce2fa8d3283f7061c0fd81bca93b24b4493855b1239522633184d9061e191aa3ad1890046048c279545b838607040fd819aa89f0204233544b824e0caaa21cca30ccd50de9268260a84327bc2ad89e6a803061c2a040f781ee03e432353f584024fd237cc5fb0df120fe326883ea7ff2fa41a78af0a53b129c94e53c780f606fa9dcc4dd0a794e862fd86eea72b194c6dd52ad895a3434677529d879e453a847c397211d47fe8d8931f075147e603d82f5056546761c1949ea1d70f4c69550b98982151c4c250b18cbe16f27f8c2870d8d3fb67f88e71082e3fb27bec6551b853d7632b8ca89d7b06342a04e8d979e08746214dd9843a086c5724da9876a103264ac5850bb5324e926826896cb0d2c5b24be387a6300a5f0ce8d18492a5e3348d9e8f6f0f5c3db49eb8c0e4f1a4d0cbd7043a312a4c2d50d0f8d248ea9082a4853b0a7431148af814e15d23dbc3d319f114161eb83d319dd115e26084c51af10a5630382908227044c22b8295061a0c24197445796fa044c14a832f02260a547ee8ca106a227fa197d453187d0a567018113865e044c14a8df282270a54089830d29450cbe14a8113061230da14ac113052a0cbc22b830d286d115e14a8e0e865f0a54089830918910a56089830d05f619144918505052a0cbc22b87b7241626123dbc5850be619a44f5854517c5115e19782951246044c18683092a1e192c1a58a9728850cbe282832f2416248c089830d0612504a197c2951246044c186830905f61614334864b18622fa461284c10cae1f0ca8342958a0a248c089830d05f619140c690b90a82159c14a832f0202115c90589850be608741c183210e321e849564457861a0c24a6a42958226141485c85670ad215649298923052a06343228541084217cc334830d06120c4422b8203037a0404a25818d0c8a150418682fb0c9608741c1834b06421c7433e854d0a9e22bca988c6a88af54540f5820508ae1edc2bd854d13111ede3c987af0d4a09b41bc8397110e02ea22bc5f30cd2192c1c188090a9a0d2c1ab89a0852b044c1848b6d02260c341848be902260c2418689230a0a1eb4a099253069e063410181bd020206fc322854108420c244508c2515e254c460c80871eba4e8462684572a7a0bdc2558295053a43aa3d6c54d1849141628281130c8a47fc491830d0612543c32587ad0a8a510a3d6c7b71ef9141608983090c8a47fc649830d1246161433482fb0c9630c45f08c2b098a504c3d6812904061e142824c938226248c186830905f616143348be10c9630ac61284bf0f864b024f5c64b28e9248e64989eb124642c4089830d05f619145ed85850be619a4325821d070651cc3a0854527fd324e0898309189d27ae49190b102260c34184831105f619149ca818d0a82313c2108559252e482c2f98c931106008c2198b9f13d62ea2649d2970b0a17cc334864b043a0e0ca3987410a9e52e401184331ae927ae2a783d1094e3af2491d0b10b0a19a4089830d05f6191432591ff12462e045db8bbb0cba156c26287c30f5a1dec3c291f9298e27ac4c849238c96044c17d8309061a19a42c290b10c8a47fc64a85f3062208741c194730e8215146a489251246324c01183dd09ee04a4a574c9597ce30a432e8c2f0ab613143e187ad0ef61e148fc91bd133227ae0b989a382524a72197c4f70382117c2224113822637b46d4939313d636a49058c950226268c1974da982262f14a5b8c95065e044c6d4903328721984136821d0b0a542c9dc4da9a89e08746469538992b044c6f94c7d8cbe191c5bac591004527ae0898ded13d60cbc089864b178a54d4a2149eba162044c0c6943529460cba4cac18d06ed19d61ee84f6865f0cbc0898c371fba27dc5be83511931) (ReplayFast.packedGroup 6 0x2a40368069261d3cfe03580691e7d590e0a88ea0871f3e441c78466ac830894a25563f8caa51eab1ec02109b657762a095dd0a7551eea3d8906ac772a842a68abeac7315442a68a98956b2ad42a88dceac6f080c0949030ac6b0f742198468ac670c440995631850249a415a8dcb81ae0212558cab11576152c6e5562f844a0ac2b16c5c521f6179ab15c5f90c4158a62bb81cd03ed589e16c85e8ac3f587c61156258862179ab11c5c50b8d279e1ab89e6ac434664864561f87ae305a460c5ff08b223042d1561d831a50d2b0dc2812065586618e90c8a46748cc2cd56178b0649e2a91c5f32a455856550810f14a505c61018170940328040878c42a84350844fb522781a2489ab09c2ff04e60da2b08c28104510bce17982b6ac1f0b6c3d5560d8a1243eab05c0f70045582626784f326d315049b4853a85430dfc15056079e6a4b029e9c0db041143d624a90f4a5c717e4129825527a6168a7aac1e51ea942de85b92e31d6942de85b824b048e425285bd08704a242dab02c1cf038e074c7df5603806e00e401e8e72abc3578412892beac031334affc6630a3147d632a855b23e928462668a10abfb51ec48852a5898a4a92afdc28106f20dd432180fb269e17b2afcc4952bd957de07a80f90a7957d619895f29e6701ac16b9580833f06a40cf8f32abe70b2411e502980c6018481455f18cbe571401153a388fe4e8aaf7c485081d405e80b8245049e42da80bd0950492421a7bdc64d0aaa1e627bacf751e191dae30b876b0c313dd67ba81a11ef530f60d481a5202d085e10b8219187924f649e8885043a2272af0c0292bc157b616c8616abd705440ad8e78ab1b092cac655e9803e0f82af3c0ef0281579607b812eabc7078c1b880549f3f3e9c20b8f9ea57f4afc17155e184a20122aefc21d2b852e662fe85f917313db620b8f6cabbb07940c955db9caa1fc2913c2c1244e4c1aaecc02107c14b960e492e4abaf07240a892e5a5ca04fa7e1c3311f8557562418468aba7122c1de84108fcf003c00a87e6aba3120423a8578ab9f1c1c1304f518ab63d42ae6d5c5298e4dd2ae5c5511011572690b8023023a0c9aae3c3090c8d57162c884050b81570e2fc95c18c9646143148627283d56fe0969214ab7b191431f8516ab7712a41e8861f0f764d62adcc3d3226f51ec2d15117a26e445c7af8743052643daadbd18909e156d60ff95ad873a0ea23abc7570ccd527621f853aa7ab080c1d44aad87021e623d5c5850f421eac556859c8bb74f542ed41fb8252482c0fd477d8c961df29c5c66d03de0e0484b44e9857a4e2a18fc31f09d1144e2ae84850a25505e141827d022549960ee806901c649929d5c1dd03251ac601b86b084f70cd413d41178d8a1aec08b52ed81be00fc0f392eca4df11dc1d883f6a203075c88044b381be12ca81cc5e32755117606c845d01093a4e25685f924dd2bce01f941692930324026492792ae249c4508357007e52ec19d8821074a059a493c91d12ae25243bc88a106ae0d2c32a892d016602bc2b98041007e208446894390682238c32286972b5a04a4ada88fb108614f42a8949d124e05e481c8e93082e2bcaad5c5512441569e2c78704a9fb12b47dd52eb869223324a4c03f129205b47b988208f6b17ec3da4949ab4e228405980af0ae61de4a7e92eb21c2402c4a48335104223440948341287256d442186452b56238c8238179124d53f6a7e882106ae255aa7ed49d016602bc2b984cf0a7a00640948193287253f2ad3c03f003204d40999423840605ba901c18d2845465605f802524e125260a9900a8ef34654ad392031142255c48e892711f652ec262866112921de490e55b5815e00fc00c833b072a064ca0bc2030252059a8cad19502e622844ab9417067652eaa0bc651071252ec1ca88e32b5e505c39551958166569c0578573232956ce2a6855110654e6e2a7939aab6305e48de55af85fe0df41b35203ab4e527445089570c7a0d2c4688661067625241c4839511c60bfc1be9202ab5b24b401f8525121e4ea4080811102ce080c42152038ab214f40b9921d24060d9aad5c03f02da05bc02b853cab5310548a855a792ae228433194baab4b198c96b55a38aaa13aaad0c6430c760d02acfc7cf078e5622acec4bf23a7474c333559b89fe001a556caad042209b415855998cc24b5aacbc705050251daacad21504554c1e1609306a58b0cd496243378ab20cdaa93c08108d132562f98c94955b17cca934a95955a2a52ac9c5e327c9241e2f989068d57153c355540b8c9e502a981c64b2605447601d911ca4b300e492c44c38396130a354c2a70d511d2e01c874aab230cc49b852738b4e452c939823cab1f1064015804aab1b1bdc34e849f8092001411c4007829e001c20b91d50f92004c001849e9c8f018472354618c9651828b5c64b22d5562e17a82ed017547c68f88130ab131e742d155878caa199aac2c2250649560e30293528d7f154c35f558181c64a42abfc2110b4555f611291d0a1eb0b4c87a557b856e0ad4176828aa79301ec9e44497892e50642b55579816a02dc30b557780ce01b42345327a64e3bf2abac5192a72145aab9c52102d555c6a61802302360624ab7c4d901fd55b633094a8985b034c0434c0d981a30b2ab5d1bf038555a6321863b067d559e0e5861aaacb058c13455638a76))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4c78b8f0d016e019403080931e323c1c1de81e31e0a3c4c97384fb081112be2a18f092d423c6c0658f0d095e0184000800b1e0e078c7828f13029e4e2404144af9e42150c78496a11e36032c9698f171e1a02dc8558f230b6615bc78a86ad05920b0c7898f0f03ce5a8c3408f1f2b1e113c2bb84ae8d5b5a8478d80cb04623c340e286aca1575a8478d80cb25a63c5c786803b038a02dcb1482cb24ea1a6cac7804b1e2a000c1da840909f641ac7824543ad423c6c0658f0d038a4a0c0ef8e411e0a4f4478940cb8196033cb3642318b4a08c42a18e4099df0a9c1434543a5063c249698f172d423c6c78680b70146102c2078f91076a0efc27d8f1908ca493403290ab028e3c1488e8f1303c6079c78385431e3e14bc67742318b4a4b4c78b8f0d038a02dc118840b1f220ed478c8f1500ca00ac12686b084633c34164823504623c4cb5192372d214b4e9698f04ad1309342c652d3ad423c6c2388f0d038a5a9c78480cf25a613fc78f81e703ca3c4c783908505920ce40309259028e053c72080a324994b4eb508f1b2d4e3c2406784712d123c4c0f18f0725a6054472352d39e1a0af478896891e265a8478d96a71e1211c406780071c823c348db8f0b048a0cd49695689ad423c6cb538f0908e2033c0038e4101463c848da96891e155a9eb508f1b08e23c3494181dd03c2077c7208f071e3e3c4c06584ff0fbd11e623e8f17090211e47918f19077a0962b52c0c724b948de91b8050ad47077cb4956a1816e028c25c569f819a0324b36d66d1e115a460ef81e31e125a44782569d881e3c5ab4dc1531c815a660a88f08ad2f1d7472056958482028c02c569382b63c22b48d18d1e0d5a3e15382f8ad1b1abc78a562982a63c129a7c0cb02b658a2969d2831e12054401f968d0b4a169c7918f210e1a3c6496980dd1e220af49a79384a5a7123c03682d90176078c78392d30d023c3ab46c20b04764d3e37b92831e12033c0a881c923aa1ba40a1813f03e213fc0749085033a3c7c9a78f190e1a3c82b45c3330416091416482370dee4a1c8ea9275001604fab44c33325063c240e48f0d041609141648391046d5a1e1d0833a8e031c040a15685866a3c12973c1d500720ce4006927525024a1c008823e801b002c00692e6ad07599c786568185720b447868f13041e0ce4b3fc23f24763f7ab3ecf23014a11d42408f1b23723c7a902c7e31e41091e10682c3048e08e2288c1e70bc615042ba43af80820eba213d25d1e190ebe1b890270922079c84483af1e3243ec29c941b0a22066c2f29204875f0dc424881e7211202f416a803900ca11bc35b875f1e3a4c8c78a90ab075e109ca1fc5d305154e4627d82cb287e3c847ab93911e1550fe37b91d5066a050a970c03f01ba02ea8f4c361033a064a162c063058a49d28e3c2bd05863c449708f0e8e1b00f42378065019e47a414d8f1d1e3e0d0c78886b3263249d439f92870dc61c348e3967b095a0b9c931c2491e1947a6067803d08de01941a18f110d6647a498c9274a44f125430b51e98e9249bc8f496791e3d47a698c86b308de0ec43a4926f09f6033c01e80650e7e4ac4371870d0eb2489c78591e9236a59ec05180a70ada3c342968249084a12ac1735227807a019423782db07621d241fc85a503d6093c9138f231fea0ea28e3c46f00ca47a478592631e2e471c02d5263a0ae1694a1f51c78482471c7868f232b224cbc78985a51fe90a6e0328f2106863c44359966f1e12033c238803d039a1cfc14d46b3857a3c3214dd66f1e1215dc0e680651e420d0c78880cf08e200f4371967b00b647a41208f0b1e1a082c15e92630d660fbc14d567b828e07dab3cc4ff1e094bb623e92ed1e3d59de0088236aceb036c02c567387423c4ab38d35d03810136065804cacdf105cb36ce41250746fc78e51c7a38e4a0c720533180c64cc2b35c06300ca3c3c78c8483211159a67ab8f208487090c1258f211e163904b338f571e35599e12482cb0b4e3c1419a930723c7478c11e566581a20b2c1259663882e4e8a976c47708e23c6478d806d25d9598678f965f83ae3c12b2ed2c51e0907467fa8f1303a24d74783528385820344120841727463c328e3c2c10c3a0904068825d1e1a3c2c2d39241250e1c4417343ad8b4e0eb423f83fe9e6f16c479b407b80f6070a7e3c1291f713ef627991c71f713b967de8ee5082e453a7dec413082a3bca666c66919993ca6098921484a3094485245078a1a141c3234f259d4e054c7de45ab8b0616aa14bc0c725050a3e7928297051e3ca2792cf2505263f1ab2dcc9713bd5966a638e2c999b19ac3368ccc9f6f056c0a98fb69f4342ac7cc444facb23e842278f1aacb311442258f18acaf0934028408d84160232a20c3b707c54f3e84382531d85325e9e7944114a92f965f28b79043a325a3c3c4c10f0e14c250bc54d0aa2285ab2ac5712c8a02eab29c0fb032559463368cb49dcf105c2098ee6ac9f0f8c1db8466911f1334a374875825a4712437c875111e0dfc437552f8a9e54ba935c4ab0afd252e42d894a91b319ac33688d890eb0df41c188749263192c49845bb8c7e190c2dd46859e7e019c035926b035d05de038845882eb05d40bb86849e77069479d564d80ce01ac159538d8c7e4e32b25c09f00b15926186921aac8f01b403585ecac8b01b4034853f015a) (ReplayFast.packedGroup 6 0x24400e823105a60a6c04b92e124ba390204bc0471e463c140e7806101fa3c5c01c809108da123c24a84890d6e3c6478f8f1b0e9e0ec427f809307ed02567828f0d066a3c4404d8f0d01fa3c5c7828019003a08c404a8f13012e11b423892ed0176159472087c51e11025e788969f008e3c8c78281cf00c203f478b809101d208c494084fb09fe3c7c24a8572812b026cb4f80471e463c3478281cf00c203f478b8039012208c40c092b10fbe025c38087450eb213ec27f8f0f06c23c7c04a828b0ba6178c78c83b126a210aa0c0c0fd1e2e3c1400c801d046211b423880bb1e36037c2b28e4126763c2204dd69f008e3c8c7868f05039e03f478b80e904620b6416b8f131e1e0ce41b1826f012e060423e852d251e3c7a023cf0d1e0a073c03080fd1e2e02442d3847f01361ab4788969f0ac6011c72083390db63c4a356c09b017203f478b8f0d0b4e3c140e780e904620b3c1688f0f1e26083cb40836306721ab427d87db1e3e1bcc3a293510301026e07e8f171e1a169c782809b066a0e3204dcf051e1a0cd4023c0fd1e2e11fc78281cf0122018401c86b70e9e47849188f0d0b4e03a492c87e5047e090c00a820b1e220fe4785804701350e3607e8f171e0a03a400c801d046202f406580bb1e36121c2418f1f071a3c62380cf0500c2073c04880392575025e7828061039e024401c809681fb03f428b8f048db70b4416a8f111e1e5a7c12593308dab093478646cd9e0a006400e903b1e260ce47864517866a3c3207ec0fd09223c7c782846d03ae121478d80cb01d202442458f1900ca49640a380a7249a5a6a07ecf0501220084204840b09f6169436a8f1b01fa390494180df1e12016492681c90482051c3808f0c81fb03f47888021081213ec2058f0501d2145c2848f1f03ae05148ea81532d3e1694048958d1e19145e010840909b2476c366851681fb1b5478d8019003a08c407e80e50f96143cb3e46d58042102436a86d98d9a3c7a36ac0cb0042102c2d2840909f63c1404880e903ae11cc940800d1e19150e1258543000a08da366c5091e3903f678280e9004203f416882cf1e1a3c4c7878409081613ec2d2894d0aeb48ec73240fd9e0a024407480210032007411880bb25c202f40708e411e12053c0e4925900c23c1c07d80fd240909be36c873b04dd158eb4f85a7265e3c2cb3396691e351446b3793a31c810ae61268e40812b11b40748493092a123c78b8f1f1e3214bc80d83b101290a6e00c801d046202f406580bb09123c6a04dd1b71c81025e8f0873b249d02562158361287d024e20b829b1c81024615c8f0d05963c8c04886171e1a0b0c78782c91e26024c1b88021003a0064a61809105963c8c11880951e3e55bc28884dd0ae9025678682c31e1e0b2c79185e31e32174c1648f1301260dc47838361057a3c4400e8091003243e478486cd1e36026c04b80e9004215dc297901b0db61d7c39e842b0ac60ec427d94a71e2d024e78682bd1e2208c400e82b901220b24789801901760b0c78782f50e85024600c8f0d0d9a3c6c15e8f1105923c4c1658f2301220ae40748231092a3c7c049839f07420cb478485772bae3c12049c2cb1e46123c78c84931e2e0ec424a8f1f00320b0c78782bd1e220b24789809b012a024c0748021003a0d84a6183711e0e14bc80d86d50db61d7c21585d326f23c2c1058687005239041a18f208d9b0b2c79182310912471a357c0e509711ab616584ff0b4e59fa162c03b019609341989239250e0b14340c1d51e09150e12589488a1f0b4c94844b39e26032c1d08f09039a48fc9a744af9e1a12bc72085a50196169c7918ff51e260b2478281d524b912be118928304be3c24b25870d1e3212349708f0d05a6169c79143af81be46e211dc23b076a0ef479083af09431f4c78883bd1e32019478d846f1e3a1acc9418f09019a415c98c85b31e463c3430e803b0e7e092493f43af88d212ca11dcf0d09221024782850f09f654e42d292831e1200fc118823b1e3612840658f210b5e16cc3f18f230596391c97383af1e0e3c4c120806906de0164a8687bc875f54e42d28491081213ec78281c9095e3c4c06593311c8e3c3c1d78f06894308ec78d8475094112be19c93732be508ee2488409047612862578f2288f348c4732423ba5063c2478281c9272108c60e28f0d2d423c6c065823108f239049418f0904763c7c0f381e51e0a3c4c783908505920ce4030854324b21284972454388f239040519294847711e472080a3252a3c14b508f1b08e611e472092831e12032c9698f171e1a02dc11d81e31e260b2419c86810b4a103c7c884fb1e32019481f423b9e1a11e47208543057a3c448db8f0b04163c1cb508f1b25063c242bb847325a63c5c0e280b7066a4cac12286cb0d9a48c439e823b0b4a103c7c884fb1e3214bc2b145439e0e018484296a11e3611cc0658f0d038a0cd492c447984625a8478d80cb25a63c5c78680b708323c7478a8f210ade1abc99185a50b6613ec78f8f231e0a11e4b1482cb25ce391c78981e31e0d12be12c8f2084635a8478d823108de3c642398f1f25a63c5cb068f1c84635a8478d80cb0a863c241188f131e0a05440f38f1f0aee078c8428f0d066a4b92118d6a11e36032c11884af1c823c14340cf0d2d423c6c0658681038a0b2419c96950fc91a06b508f1b0196)) (q (ReplayFast.packedGroup 6 0x96c78580291e1a09042d282310ade3c5420c804d0d32492cac88f1305a204e209fcf0d028a0bbc09f8f1b001e3904790825b1e1600a41208417095e013478f86990d3a492c3749591269e0afa0a2c5a50b9e3c8209cc041027202ea09fc5a50462024479185a71e2e12143e58139803e102a007c00f1e4103f678c8f1f0fb23c12007d2831e123c1401c81c902723c6c065800f0482097c12e8f111e1a3c2c0a886b3066a4e1437b9287246247543748711027e0514173800b094a4782007c1391e36032c9418f091e0a072401c92a31e221acc07e8f23001e3c5c2d982591f22128478c805b1e3e444c2bb86e32cf5003e9418f091e0a054478292831e1204e478d800f09fe3c7c27d80fd1e461c3478c848f046215ca007d2831e123c1409c8f1b01964a8c78886b308e2003c28b903e801f4a8c78886b31e0a04e478d847125063c240e480cb0e9603f4791870d1e32123c031800f1e1e0ffc16b85e30b4a185207ed2a31e22060409c80fd1e35060609c8f1b25463c449418f091e0a07240a8823b1e3e15dc0a286eb0e26498c9834139827202447918f0525063c2406f8151075e3c7c2408f571e16072401c803f04625a7c3598f0d066a4e14b4592871e2659ac93a4145ad3e07da09cc3431e2103f6b418f1681273c5c78682bd007a032c23696671e46123c24a8f191e3e01941d880932cbe49d43a4967907ed026e2d985c6812b3c3c87f8f06812300547888499295a159406f8f091c823c3478283350f89011eb2e8e40802b1224357400d81ca143a003c0fd1e2e011c783800708fa11dc78f935d1e31001e0238f071e0a02440748019003a08c40068f1f002a051404a8f230302125405d80071e36159497d80df1e123c44720814f2699001e0a2800d1e3e0254791818101360054782809101d2001c78481c906c5001e0038145012a3c8c0c0800d1e3e026c00a8f0d01fa3c5c78280390122006400e928321ea59bc7208f11264207443a6874f24621a842a1813900a1074607e8f171e1a59bc00e8019012a3c8c0068f1f21ea3c4400392831c8213a42d28f05012200e400a814501360604990926f03a23c62003c0951e463c340068f1f0032007412080071e124a0c87a8e4104963c42003c145012a3c8c0c0800d1e3e026c00a80fd1e2e3c1404880e90392001c215906a812b003478f8145013600540238f0701fa3c5c782809101d2006400e823104163c4497d8f1b012a09041218f090392001c72092e101ba12343ae8f19028e01948354243828a003478f820b1e2200547828f0d0136024407e8f170b4e4b9cb394095828a003478f8019008e3c1c1058f1125f63c6c07e8f171e1a169c04d80151e0a024404a81c91e124a0c288420b81fa3c5c78685a7001a3c7c0a2809b002a3c140488019003a090c04a81c91e124a0c2ae8e412cca3c6a0a2c0151e1a03f478b8f050122082c0a2826f1e46169c9738f1305a20b547888f0f04865a0c93b8f1b0df61d3c8a583ad1e32116c78a4145802a3c340068f1f01fa3c5c78280e9011e032cb4f8f1b1e221b3416982cf028a3c8c78786cb0b4e11e2137c0151e1a3c1404880e905b20b5c7898f0f03aa0ce4974420b802a3c340068f1f008e3c1c782809101d214e478c8065041609bc79182d91e26075496c426f8416011c783800d1e3e14e478c852d002a3c3407e8f171e0a02442d392e70e8e3c4c2eb82d51e1d082e00a800d1e3e3c14074808f01965a7c78d8f110d9a0b4c16781451e463c3c362875907190056786800d1e3e03f478b823109f60054065969f01363c6c78880b90d9a0b4c167856d1e463c3c2d38e6526360e3200ac0fd1e2e3c1427d8f0d001a3c7c0488019003a00540e48f0925060a6c7208f230416157478d966f049a4e8a105c0b9258d00567828f0d066a3c1427d800d1e3e0244074826f002a3c8c0c0829b2d32496200ac26f1e1a003478f80471e0e03f478b8f050072024407480190b4e121c93a92590fca1d249438147048608fc788801504164bec1fc8f0b1e36105c8f58e40890f003478f80471e0e006400e823100ca3c642468539115e02ea137c00d1e3e011c78382310172121c032826f1e31121e2438f11014a3c347828039012203a493a9259250e051c2b18f2305ae3c3c91c824104965a5a2b1c0fd1e2e02442d382430479121e78680fd1e2e3c1401c809105a60b3c7918f0f0b4e018c9168e648857051c02d8e40871b011c78380fd1e2e14b429c87e11e310a6e24a92c684df14e42b6409b8032007411880bd019602ec2438f1a801b3c34b42809b1e2203f478b826f1e46169c14d8f0503ae13fc04880e9071a0034940429b81fa3c5c78280e9059e0b447878f13067215d4880426f81363c4478281d701fa3c5c27f809101d20b4c14d8181250209bc19c82bface63c220c0c0471e0e008403180651e1e060478c426f81363c44169829b1e0a075c07e8f1709fe0244074836281373c140eb80fd1e2e13fc04880e92d3e026c72092831e120afc791826f06c70544835426f80c601947878f1904de564a15fd69f1e0a075c07e8f1709fe02442d38243012909be0238f0701fa3c5c78280e906c20dc4789833922024c4c15f409bad3e026a0c0c48f0bc60a2c0c8844681373c14048809783ae497204ac68d0fce0ffa023c095008e3c8c7868f05039e) (q (ReplayFast.packedGroup 6 0x20b47f744a1894212bc58e44e9a8060f8a261c06f051e3f1414f8fda8967088c20444af965212841e78b10894b04845ba44a19ac62ca2243c66d155904e609c8471260911e63a0862d0b35116e07c93fa8857081c90f442787360cea1fec0f503290fe6111840c87ef137426d8022875f4ab46868d46875b4f3c12682451d690e362fc95b886c70a1414482d726b50d0e491859c856b0a0415a42e78956187a16ac5f30ef90b4e1ca833e85a31334268956c859f0f5c9ac42c58c56189c2aa8738857f135c202851885730d5c4f7429b8aaa043439c4299804204ba14bc297021a043c5284297953e042c610427b80da1234878426f95ae042c625425984b23dc40ac8e7684b305340a98e5e8497156c6e142479bc617e46f842438a5207420eec1dd27a508fe186955a847708ec7df81531d5108ee0ad81511cf508e68ee8572846f18f4322833e84633b9420c8ee8841f163c2e3420b8bf2160c30f87bb0b3507de2a485f508461b4495241d581ca46e20e8d5eb1e49053e17f85f3070a0874b098273272e069419041458a3e38ca09fc3870c0601c42ab8a8681fb17c4a7040e1878e55fa065c1e70ae5026614085ec812f23141ee8022812b10dc2f64093907a24b2048d63b0aaa15446c640518046462433a404d9b9a36046c6404b88c611a406c8692808f19ac32690b8808b184430c848f0bd90046063959a801f10c4264400788be021a002cf0d0022001400382c905863c4c787800f1e0e070c87f400f9e0a0cd400282c31e1e011c15e8f11008a003c72080111e12053c05e927100523c2c9b68f20808b003c36a8e408023001402380e10d663c42002c00501323c1402380bd001e109c72040059e1a003c7208f0502a603f40088f05008e02f40078e41006e387470f80451e22001434c869d0d3e013437487131e120b8c17381c9052e07dc2fe873f0aa20e1c03092ae800b03f402380bd001e3904024804b00020012026d24b0d863c14023800f1c82001c102827b26560252025c0471e0a0724784856503ae3c7c05e800f1c82563c0288f152cde3c5c9918f1c800b011478880fd1e0a011c05e80a7001e390401b873f24ea489499b8699250e001427d805104720fbc2d2969c808b3c1402380bd001e39040708f0903924972008cf05008e02f4053800f1c8200dc78981d500223c4407280e11e363c240a78f0d06720a64790804b1e1500469318047017a003c72080371e0a3c4c0ea809724ea4a1c930873f0dc61a64053804d1e2a3c3419c85c30fca150c04980910b4a01140088139129a3c5c27d9310809b003c720802b0099025e7898f05008e02840078e41000e0194000800b1e323cac78a9263009a1a64361815307d1024e19c8236809b011c05e800f1c82013402485652d25024678281d5008e02f40078e41006e001c1188f1b0aca03947848f11231a130c78391e9052d012e048873f24ea496434c928700060044ac7804b047e3c5420b85a50ade3c5a048c06326da3c3a023c0931e2e011c04884912cc102460498f17001e390478680471e0a075478982310082422478780910d32492c13d40918196025c78d80931e2e003c72080911e1a092c026968c8197011c0498f171e0a075c36c404d80561064026409381263c6c04bc04726323c2478281d722623c7a023c0911e1a003c023409387ce024478682bd001e3904125969f04625994049841708e23c8c2c685a5012e3c3c03582d701763c1406587ed006e1cfc93a86b126421a64943800500a204ec11b40cb83aa04fc78940979e1a003c720809104960af4238969f082e16342d296651e46025c78980cb1e0a04fe0eb8ff51e3d032e786820f00c611c40078e41082e024415e824b2d3e00dc39f927526421a649438051046e04ec78240979e1a083c0318471001e390404882bd04965a7c01b868124ea4a1c11b83391e090246786800f1c82093409f8f1b1e220244020800f1c8208c40658f0b028a3c3c10580971e3201b405d82d305a23c8c78984750589025e0658f0b028a3c3c78880970416074409f8f1b01220104790800f1c8208c4210846f058a3c4c16880bb10ba16bc2d985ef1e46175c42f420b8586018c09f8f1b1e2202440078e41006e11b424882c509663c7a0a2c1d1028a3c42065c13f1e363c440488041012e003c72082310195074609f8f1b1e22024402080971e42003c72082310482096c7858f0d0197032c34c924b048e49047878f2309264b7a065c00f1c82032cb1492c2827f3c448d38091812212e40488f17012e08c478d813f1e32074478792df1e1a3c140078e4125a21d3c35084170196082c34782c91e260e8472a9656841707240ea82be83a304fc78c8f171e363c3404b800f1c824b443a69231049a49da09fcf1b01223c3478b8097027e3c8c0e890391e1d0746238800f1c82105c06582c32d1106069438e64828b0b3cb47413f801e3904165824d001e3904065966281fb003c15c40919e2e025c04885d11e41024605c80b3015a3c840078e410462090412d8f0b1e1a00a40488f2324821bec925874f0d3204e478d92ef090603f209cc417009902460078e410052024424a8f1b1e3e59e41fe4097812e04fc78b40978b4a025c78d90fd23523e442344097801e390478680cb027212442498f1f1e460b2c04b8f048273003c7208f21028a) (ReplayFast.packedGroup 6 0x373e1c0837d14a537362a794669b8719b46754dbf9da2187477b4d81a9723c026a9c28105652a3e112832a925324a454785511aa53566035939e86df078c1b7965299e733cc69a83d31ab10a4e8458f4505264242685c55b1a1535f62c987e2860747dc1818e168ffb0cd43fe4d63a2aa43cc2eb914c9a9707340eb8fc0807300e401d8fd89a8f0cd47f54d41807e582a69bcfa7200e437c8508635227d28ae1be8a2a84332bc410c821b16d929de2ab855314ed34361238d5c9a03164c21f85ee932f0a5c4b68111132d2e261c38b8899ff52cc5b642e5a20a3d8c1499122834b02d405182f881db03b40d282e499ef594c07d80af0bee485a674c32b064e08943f5805b00b2028c7ad839280c7018c15d92748b7b18fc32185bc982b1a4c2334bf797ee357c3018bca97ef18042ff8ba897df160c4824bed861e03fa5f5c5f9108d2ca6335866d17d92b9e32585f9090d2ab63259522950f12ac3114a85899a051428f87d30fc60ed42784a798c92548a37bc5ff0ded29a653c94af150929462fd85f91ac1292664b965b1546042c6124a0b804204d24ccc60f0991261606182e2817f02fc945410d930a5854086810b184526164ee896f022226624a6c35713ed252666a855114e109be1378a0a9253153c2ab8abc9247031c9a34901954615446c748e38a9a2922457c5f91829217e58e85f91641217642e89fb0be6281242ec5f90be227e241ec9cd0bf2273a3f3d5d909ed1f863bc92f08eef1ddc190477b97ee0df41c28a6e8eaf0e141c08bea8bab190c31f93e50b79140e5348a4914d20e045f740fb81f60662204c51f21f6529c32185e70fc2147c0208409015a1f8c3bd87570caa140c32484910172529c17d83e70baa1f8428f8041081202b43f1877b0eae131432a85030c9219ac17d864509ee0f1c6f185f30eff161491947579b66102405680410eae195ca638c908eaf19141f38d0b09ee0f1c3ab8dc28a0736fc1f38ded098a19542ad85030efe35f23bdce0f1be6010420480ad0922371405c94a70fce01043bd921728151f9ea6385d88ef70bec1f380410bab1754a61828a8bb3197465545d5898a19ac2ad85030ef61e0c3e191870baa176488641f78ab6129c0fb4757895a1d5a3f0c0410a3e102405687e321f61244399840d294e46841f387e11bbe344432287e71a96129c6e747e78fce1fb632a8daa8fcf51c43ab47e5895a12a46a047e3823e008a3f0c7330a3e191426487e109ee0f1c6ed8dab1ba658fc6ef47e189de118a359c5ff0d650b4e18782d28f0f151c3c345f7886658f2150c5f705411f7e2a492a48b57194c2d5447788ee395a3edc2a9299d1f6615582288fa7147cb0047c58cbe57123ddc48f20711e5612295908efb007c86a475f8ca64e823aec03f004501de061807688fb11f4a9b474f89aa558a3a6c30f06810a4633482908e971534a2e47478c02549239ec2cb24e50a5633482948e770c4c57344558a9e115235ec3b5077e13da249c5e70bda124c9ce4115a05e1af408a472f839e579a396c1ff0751020e93092872cee020a22fc3b708be0f82389c371014a551414280f500f51c3616b85e3050d08c67728231228d0fe631d864307f11c060918b748df7153c1eb96068df304ac0a246f78c921d04377879f0c522412379c5750f261e543ce87d127e62412375c79d0c92153c48285ff0c5a1e62374d4250e651b6e2a7926a8db30b6c24c86228dab194c368c6010ddd1b368de81a31ea108e637786670c5a24a20f0c1e104710b9e2fd82e68d97153496646c58c9a1ce235bc54b02f22612299c4c12542540429946b38aa6513214dc64d05351ac608691d28d5b0e1c2fe87408d43192c2c185ff23922412118c23122bd1a7e2fe94fa8d330444ad1468f978a15145de468d8b3a4acc2c642359c1238443038e0e8093017c01b80bf2629004e05f802500921a64361868b00be00dc0eb847d269213fc9128013028608d41ff468187d24ad488c46378cbe146231ac245066a3ecc91d93708b87558c21e950e8b5b192c3268cfe89d317b42f382d70c31130e27784e8851f130c1478f268b1b0bfc1be832083571e243c187dd0f2606ac2bd456d89aa385a29cc601043a1e7438a86350b3914de2a683d327f103ce327854d021e14dc327854d021e03ca29bc6370e710dae13986c081cf0b640f381bf01ce0e7c0c69382848f33dc68083d11a6d039e24a80cb037e070c07a83952a8a14dc2b680690cc6039c7fa83f32b8a2482073c66303ce06fc0e180f5072a551429c90270a6e15b4080817300d20e2424a86050ab23fd4afc83f30b663cdca9082fb0a3215bc099816300460f141e3858d04da40f4ac580e7093216b42e1836b0e5a1cbc34a87970c3e19dc2bc82468b87337465a8cc71d26335a2d6cc4d1be2368c67494ef1c3256ba2c6c09507c915d62a7947e8adf13bca5e453785b2079c0df81c301ea12542b7935d251e15cc29b818d073e198c7b58ff50b5a54842c68821026613bc95584650aea3eea2c6d409038605cc09492ab08ce3f8413689551142424c48086f911c515d64aa88fb095224022b7c04103ce0b6424a928f0ae606341cf86630ed515b68eb84a28acb15142ad925a8ac7133c21b936909ed150e1c383811725145e02094f88a231934a14450f832606640f2853a889b3b8c2268ee0895f)))) (q (q (ReplayFast.packedGroup 6 0x1f8628f87e12695220e410892d0caa13ec057803f0032249c1a78af3241204ac0c98167242a07ac4158551282215642ad88828e2f04b4472871695ff00fc7608e7929da092419a8ecf2d0e22ca558c041267129a68c9952083eb0d3c0fa41f9874207420fac8cd06b21ffa047c1f9011e07d22afc03f04aa157a516c41520d9284e01f887d840621f24cac03f116f0bc445b493b883239ca49cc3d30b064f049f3938e926f04b427b44418a5a110227cc12d09f1244e2e490b691bb0f1c7da46fb8bfe1bea3f0c12b0fc122de112826091074dac45b45338a8e14ca43ec12702cd1da61c4833906761ffa3aec30913291d4e02091931d611c2e42b882710aa15547f246d1807e3adc19a8e6e8abf092475f4459807e3edc73881511d3d106e32a838c8813584436343eb86660cc47ec42a39a8e42fa0edc5f10c0e187a0bac54b090d053e98486411c2d04f610293c6822b1e6c3d287270e161c740a7409380c6539c28f892680c7051c2709207065600b45098a2d242a2a3c322830b042219b428f806300461d7420480a1015e2bcc49681670d260e4c0f5813d11ea28bc49c89171106024c300864b212e20248e584130832157c2ad8e8b1cba0454725413d82ea09c433381db027909c632a86571165076e2fc87cf0f3a51c42d141758cda24cc48a883b10fe19541c085510da104f633688bf10fa244c41b865d0bfa0dfc2a886ee80c72a3c19592070c8a19d45b7808b0756284c28f8211242a00b40a3824111ba2a445fb8a2f14d2327c49b893b1bc2357c6da8bcb1a362b1c038800528e201c425384590ec61da43a9870b083e106c15282a3004e184c1f582bb019209c434d806302ea157c1c581ed027a076a534c02d151e0cac90386450cea2dbc5178a910cda084469792571ae929961e88a64945f0dfc1c08a3891bb2a3c90386450cea2dbc509851f005a19b490a864911ba195432b8c8d191e318c6368b7714be129c1e888b891bb481c32293a706562a3c90386450cea2dbc00d802d0cda08443218a2d2412296455886ef14d20dfc1c088dd145e0f445194a698cda29a2558ca890cce567ca554a698dde0dfc1c091371465296646d942e875f0ebc0958a1984520caa427c84f1dee56a48b043af945a481c185812b00461af41d7476ba36e0e840b343af875e0e9c3b548a7a15e0934764476b82560cac1d791b702cd0ebe90386450c86284c516812b06562a3c2e883af242a4e3418580230cea147c016821124121dac0f582032cea4344a5583c71e56179caee8ab11bf212c42b588a7046a2bfa3b5c12b151e28b4903830b0c8648241d494ab02ce3cac3f585e72a860aca1d7c12b151e481c31f85d114b20ebc053876a875f2964095921506562a3c9038a13145a174418580230a3e482402c83af02ce07fc1cf48a7914e2d045888b1d167e2cd425391f4914f19b42d191cb114e1e8c1c092f50f2e2874534855b14312ac66a48ab1151254cc63787cc875f18149c686450cea0844321863f0ed6184405b8495091e1aa439983c50bda43441d49073078e1f640e081eb15fe510c1d787cf0cee56245444aff96ba2d545a78b15164617ec2c195ba875f510c9ca87d70f2e2d24a08857f075e342c25694af1ae52966903864502560c2c51680230cea029417682d905ae0ea41598203010928b650992070c7e190c09592152412007c3428409109a17442e04a138256481c472c64509e523761bf83811459236e2f385ed05ae0a12453c66d23960e04509834f14b100b69038645025600b427b487387a244da427d1491dce3baa016cc59241204ac90a88e5240e0cac108830b0c8a0c4c0a383c710e60a34547884f0cea229c66d8b09196632fc2a784a70bfe23042d1879d0f7212c467385d125c63e9c3118ef7049200b46749022914f4824095921510e62a3c4538aff069e3142453cc59241204ac1959215240e191431f830b11ca21cc547884f0cea145c1e38211114e314c62d85ff226e1bcc32a85592906315a453c657069e2c1c73d8b00909f008c453884f11b921ce62c920911ca481c1858873170a236c011484f869e213a5c2c12b078e481c1858645241219d41db8cb916de2e346578cdb094e29ac32488b90cd65774665487382560cac1e38c59241223949038211061619144398b9311ba008c659867516de32fc5388a9114cb129c03888c090e704ac1959209242a2394903830b0c8a21cc53288d500452996904812b0656485490386450616239443982110cea2e14656854f16de29941c395c319612dbe09594c490e70f1c10888731e56008c33a8b870a9e129c3798b6f11821564399806f28b521ce4398cd3114d2e1e6298b8719a7195c300913696df192c2a785ff0b4644dc3d086270cae1f045b7838714ad3166904812b242a2394903832b04220c2c322892d18b233547328657078e008c33a8cb719a639ee2ff91369ccb4824496812b11ca52aa34cc3850d31004619b8ef122da456c83a80112005395e4838e479f163252720d153049e1282719d4d9186d0a8638582a09c3f057c1d44e1da2a6459420991748d331a640888776905b192c3268d92895f1954a0a447d80c211f2076c6550f9900b6061802d01d911d641684af1e5a11447ff41d7839258140eb901488df11c423a846f22b9386604c848f0e09376e61a858d19a9) (ReplayFast.packedGroup 6 0x6c0978357003602c43fd8e552d0e222a050c0a1124d057600d8820815f226400d881b016239541d0833b25d5028605880930036028490a832b04b602bc40d8917119a395409d83a107d63faa057c0b101260284195825b00820c9c9c680af072608449079215003619240d683a102ba0fac3ff88c9117e230cb108836835b02c404982f100360b6c72a95db10321fe4408881510060e1c2fe8583219219b41a1879f0d5a30f40d68f8082bb00fc1518edd1f2605643ff40a192ae02bc00c815d01260cec1ca819325ae1944058822704b608441d09599014202c404982f10d26006c01f866710421f3c3ce882703f2204c7e081a11e6107e601f81f582a60544755415d803620840fa8271003600640988093014202c4178869305b60d444158871119207e412185fd070e0d4401f815d02b6384c72181ad0ddd090e049803f06a222cc05888c905e221c42fe83870c9201040a981511d42385427f95cb125907e600d80a1015e08220aec5fd020222a433381f90fae1b3c0ae41f98082199c3ea86950c46126420b855f09de3fe20fac01b0032090c0984093803607d443387f5105207d400d87f5016200fc41795a5067614a40fc401b83ea00fc4ab8739125a006c42b86550cce1f3c3b780930406059c080812927522152049c9570e7207d400d88570caa199c3e7876f0126040441d870a8127255c39c81f5007e024c290816c80371ce44ab801b01620bc412d880b106a20c43f087cf125a1924419883b8256249a419c019121221e4ad98833026a17f48e8848711ad20d639c8834901702c400d825b05e21ce44ab880b106b284c493480b925a1f843e7876f0fa2202c08088318656249a405c54d0c9221249d4891510f61ab441a47e18cce195448e47398fc2243c4ab801b125a07d439c8a131016199c3e7854d0c9202c441d885110620bc412d88f310ee47442fe848711a920ee4ab801b125a1ce4509880b0cce1f3c2a680b110b212b443082f104b620ec43f832b070e0404424946112652186496873903ea2164256886090b3255c00d880b0cce1f5c3cb854d016215e42ac8ab1064a096c2e8480bab4a29a239cc7e1016200fc00c8739026a1de61d381668e731f843bc892d12ae00fc101816702021ce4315880a8e73255c2a688490c9202c416d81f509ce1dcc34a886d05e2255444385fd0c461ce4256838311212126313862f23a5210e25f86c48037255c00d80b1007e0e9c0b7401b9086284c05880b3008200fc00d88490a3e24b4ad9885907c61abc4274859816207d401f885110620bc413388f310ee08441c395c311dd212642181f50a4204ac0494843908602c4290884910970e8c19d480b921e23ec40589549093212442594bb0ef224b4448888b0cae202c44b484b807e04040b38203110521264858892905f07d441748438fc2249a417c82f10cd20e62aa95c2906f0d44ac388b281634aac058482986a2212a413c83b106e432441c46d1873e0ea22afc041007e4cfc7f6893b1fed02c605881f5008200fc2af86d1104e1f8426688290ef214744178261108639544104843815e028400d820909ee08b41f080812ce2513a417c84906ae1fd2414d2151052212c1a887f4905348544148697100920a619589950422485401f84f7078e20a412c8351117520a63ff87f919a62042413c6d10abe02c40fa80930a52249c472832681272bcc4968927065600b41088093104e15441c088592b862182368c55f016207d447a8867012624b401f881b0da209622afc55f12ad1b462568950848702bc050803f124e04b409582090486206a2afc0b10abe1f8447d86d110420d5c45047fb86a20d2c3fd46d18fc202bc050812d0412569436887538ffe22ec7dd46d18fc20d44410469786a222a22afc0b1015e028401f8927025a04ac104852903a22082058c041007e255c2af8101016224b429086d111d223ac32a86968163255c2af810103ea00fc49687530162214447482612b4a084498688ef1152195c33386fb0f9a1f3c47388f10ede47dc99288ec8163010401f86d112ae157c3a995a514d2243c4ab855f0ea602c4057852b2b4a46ec1d4839f23a2284c496810103ea010401f854d1052199c40587cf0cbe1dbca7783c70b8e213a414c21110c220ec4ca887f12660e1c300918490171534020922123a615649aa4753925a04040fa8019026a04cc3bc8203075221b447d803f04c20844405865711a2243c4aa87530ab21b2c4a0480b8cce1f3c38a876f1016224c485858d072a235a405c0410a9a139c25e851d0ab248844aa455f91f607d4436880b007e059c10181eb02da1484496895704c20844986855f1086265490a920f064e2ac457f882b106620bc41488370cae0dfc300936295ff15642a8941114d3195c46848439142243c0888842910722841a593af1055202e020803f0a563dcc40286d1a61a08c22afc041007e396c7cd8f99082a397a0fac92d03ea23d405980a109722544256855f07460cec466880b049a0cc4368480b9faa0ccc85d455f8abe00fc859824d1d9907d61ac81f51042202c27d85210caa24b4a738101121e1a5e34b93a8901720840fa803f101614841a7816f15fe22cc12a824d06760e8485a480b869e23441aa95a5114107d64418b11101607d41aa95a114d21fea588c7e1124e0d3c09592151165)) (q (ReplayFast.packedGroup 6 0x243e2fd952e921719a46fe49098ab2284247ec2110202163247dc4bf02221dde3bb84e691f358e42aa8ab6894b483c184957d08b623d442c84a50b1e049408e88f091eb116ca3748f389ae2162478c30923de483c477c0f502611d763ae8a7719d923b653e838518010c0e63483031a3a34b42fc8c690cae039401688ed15020d3c1a891d1162e271c1128063174234141c385550ddd23b6072830918d23f74aa648eb8fc213ca474c3dd1f69239e2ab84868f5717cc3d54753887e179a2a3c081037d0396697954118d20394031954c8a0b0bc4ae793fc81cb34bc072954086070d2c60340e59a5e039468e8d2d0bf200b46348d050cae1bbc2a68d1681cb1acc6978505196a0dfc33d86791a3a31a46968d051742157c32b8cfb0cce1f3c3eb879d1e6a1e5c68b80e5078e34a433d91f706061d4c32084892611141669785470a0a1ace65a83811501141669785050a8f16b463486571a3a00b46968d051a22199c2fc8547253514166978c690cae0d3c33387cf1a3a32d41bf850515be2c3c46186b30406049c8188b0c8a0b0dfc33d867911ce33f45cb8f3505e208947c3850491cf34143b7932502022a3c5d047698ed22e6468c48e58c1a183c05d48d78c1a465c24584c891ab192c93c47e7a22206541fe87e691a304a4a6248cd8a523d2a464c1ef26050f660bc83d8875f08742c6412b85ee0bbc05d40638256018c1d748c391860d441a78976918726741ac8af4917f0d3463348bb899a2162459c3c7239522a6afb812e914313b409288610c8d226613986a4912f225c2ab855119e1225e53d854f14e9224e0a9814d1cc522460c2882a911711342f7488788ea054c058c0b1265a112c2288e4c8487090c0e048839dfa054c806487f885a1aba36cc6d91cb121ee35e938c90f351b439946d784ce1b5c13142d18c820b4243bc1e329a1006600c94aa90e300646ac486d803235f21d7c019075d219e00c8a848fc700643f144938032124a380c0190e01170e00c85c28adf00642b7427b803209ea22dc01908b5218600c8b7490b3006463e44a58032129242bc0192b99215600c9266801b0064006405180320142428c0192cb120ee00c950c906f0064b2a4835803256da419c0192be120c600c8f32905f0064a74482b8032562a414c0192b01144e00c8512904f0064ae448218032494a40dc0192995206600c9570902b00649fa474f80321d3a409c0191e55204600c8920901f0064a4f480b8032536a402c019211d200e00c94748fff006490b47fd8032531a3fdc01929851fe600c92f68feb00649b3477d80321df23f8c019211119fe00c867e8abb00642ae44a38032128a3f4c019236502ee00c80ba8fc300648c440e5920e4c741e3821101c91ede1eb89b68f67113438244559a5633e434b84551a291da630085f917391d762aa855314e91d4e21b94bf23ed1bee108931c8deb087434646dd803202048188e592a4e49940e0455f8cf60f5c0d586290c561b7c9c744818aa60f5c37d86290c561b7c9ac44558956453a0d5c6b32581069e2c785c48347156c0d3932520321db40d19200834f069c0d587b285430a8498e43658d2a17e4b07862081cb3964a938f8701ca5072150c2a10f4909c61bf836483b30f742af41b1850251dc04c402d8cd6344413884cf005a19a469488fd2ca234740ec84371c2e38c49498173032257ec5408ba1012e01bc0d840978032025a0eccd2d19f6345c25884ab03b2115467d802d0cd234a4b2895fb15022e84038808b1c451156697866b1a2200b4b28875d248a55020ecc02d096233ec6968d17095638d468e866b1a2209c426788f90ce2189c33786730a7638ec21081d91a5e570c71e86670ba21f3c3ea82410ec21a5422a82e70c46120416687e8836334b469796510ce2189c33995c30cce084410e87cf180e1b740d88eca84e334b46828d1d0dea09c239cd2031d791bd63358d112ca219c43398d2f0dea570c4248c070202044410e8a811d8a2e82385c437012a17ac2c78ff484e334746828d171a5a33ec25883e504e100b60168c070e1634ba016cd2f1a5a594433687391a0a0e54016954e8e73594469786f51a391c2eb28834b072a31a21fbc01907ed1bd633886732b86212410881011d9509c625582708d9f10dc04a95e30a7d1a5e68187b71a35008e00c83f7293a008a2afc01907c238c40c8802288b3191c226c0190de90e4e28f8f4a86870064011427187ae38da121d55f038507e6335919e835b0f74278415d86e2065a059c01929ad02c62268e488127105486240418b1627aa01fce7d02b63f0200dc7fd1f863f2200cc01b104202c405986af0126255c00c803f02ba0d5c1a8804107420cec44588bb025a0962020c03f03a23954277804082bb02c400c809312ae05741d08e55025a0d5c448415d92ae0cec34b40938162006c01f852b012602be1d381d08127006c29580b101661abc402880f21b640143b483a32275010622c8041007e3eec2af84130832590a00cc0b1003602cc00c881b12a202bc47a892d0d5e53f200cc01b0126057405882f10ff21fc41c38819100a00641088811125a02862a895c28033006c00c80a12b4a05743ff86570fe220641928ab10ab256ac496415d80320284ad280b1003602cc05786af0d2e0d443a940af874e02c200cc019003604bc057815d0032) (q (ReplayFast.packedGroup 6 0x26c46b08e0109520962148c67b0cf2168c89b879d0cae526c7ae87b9052128c65188381171128c6533837f1461297e32a865716ee0e1c52f4a35894a0a6c1578a350702329251aca7306fe28ea3fcc7f9070e0dfc53647f9971e0e0451a44a5855e044c2524575978e0e1c56144a5853650cc79f84a5095e199c3eb87970f9e1e7415788f1241e0c248e891ef17a20ff43f080f50686084433d8679060614a427887f9078e0f7439985a30ab22c642ba92211ab90abeabe82ae953b039433d95fd0c56516253cca9d1fca2a9a14dc29b14f22cfe547957d044a0bc415895431c3e098253cc29b044a474453c42f380fe0bca55ac3c50c7a170253cc29b055f0bc415746b18cbe190c35887fe855f08941308707249a506c15749c98c8618fc32283c527b21712485ca69088602dc7dc8a7691d30f4c1e889c88df71f8433a880a81c30384a9f429bab320a6ca5b88e90df6368c2a68df091d323a434287e105363d74a5b8df10a9e154456c812d2a7e1ad440583c7042219d489b8d5c91d30a6ca5b86fb9eba2cfc377429bab320a6a358c4050b890a6ea5b829b0df61ac2450cd890aa22a7237dc4af11d2339403186670dde1f3c3ce8a6111422a5c37d944a91d30c2490491d11fba0844333890b0f9e19c43ce8b75263a23e2358c29b060652dc29486b1022623c4a5b8303053614a4358811306123cfc2578325064e08448f78bd1024a242c48b819511d25192358c4af19ca1bbc35884af0cce1f3c3ce8a61152e244453c8c88952f37b42a68d9e94f312bc33387cf0f3a2444a604a619b2a15346f146b1895e339437786850fc213c4279812d024a51941ee83428537197c18194b7053623d437c86b111423f74093944b0c860c2c8e28343080a080c0e18a6109620f946168087109e417cb114a61880a197c03e94cd0b81228654a8a830d0a17dc41346b199ca1bbc315865729363224a2c8ca08537197c450852b05361a145c8429ba96e2284295829b14ba195c33387cf0ce252dc1a88b628537197c14d811319ca29843428b7885370a6c313862f0cd22a5c56a86b11411228645089639e7e1292450c303296e29e4266865f114221d4096953f10160c9c1958675078e164420282fb042203540b985c12c461814a318c9f191e44dc3149289293522863428303296e29e432f8dcd12662284321830b187a0d0c219896292672ad42a2854b1581228632f88a11266223a53cca79175b3cfc184888f0b2232b253cc64919ca1bbc32b949b18c232844d68c9914f212b41e3938b2a7e298a557c5450aa22aba475c875025a23aa47acf3f11e92e4615f880a96f3202c2028bf08523187c14884ad16f12e3688492c921c52dd66cf8f7b15a90a6e377862b0cae26b4644829b14c52d8e4ef8f7b12e12986377862b0cae0c9419382110202570c3628c809217570c48586ee92c729841a889630aa2272a450c8a1064d2c9e336866916ea3894536807119792c6655b8387177d28ce5198a6b070e2e32519c37f070228ca54ccbad070e2a6257dd57d022526c64c5837f136129be913851c946f2bec537837f146d2bee1c08387172128fe1018166933b2674593854f163126a6a5b8265844a0bc4132435986b20d4451f42ad855a40d21accafb06b226a251fc34f12fd28a65b18a2906fe28fa55cccb10a9a155455c4cb19b0e154454d4caf82223f92552ca991fca2a9255ec1ef0afd2a7e55e8a9f0aa2362a55ec54d0aaa2af264dd3251fca36aa641c7e9241d067e7ba819f1e764042639c62b0cae194c6418c7328a2326a656c917241d32961c38b94993f2eac2a78bc4991f335c2a78cc098fb552c80e4c0faa1230742a98c0e98d731ac638855318fd31ae2a7854d18d52fc63228518973b1ffc1924b8583ce14525b3cb8517e20dfc5b34a6194c215442ab8c7094bb2e7463f855114b9267e2a8854f142924be497899e91730f5c45c4c6f84520c92636c1ff02dd318e1cc86c696c70e1c1c08b6294c3296c2a78a60980319a465248f9ac7223e46c24a179802285c5934c598312206c1d281bc98af15242a78dc898a7147c26681ad0fc60512628c7ff1883245c1934c3d899a14ec2a089570ad2594a272c62f09c930062aa854d14392fde2aa854d158123ee1c288fa97a302d41cc8ff0973b1554a1e4b99870e0e0c51f4b978e0e09aa5c3c3cf1ab923d6184920f023a218447a4b8586fa0e0c5c64b758cda19a45c74b6f81ee04c240ac8150385290e1da94a891c7238c521855118392b7e26c8ade96ab0fdc29d4a85950a353c2a98d8696830e1c2884b3f8cd2383259ac64306812c761aa8c40961b194c5e8497792ee221c5864b11a0be52b2587c1d128422bfe7b28efb2016465482341a19eca411c0d0907a95eb0e7419d4af386aa31120b4c11b02d12b7e3319574810b02141594ab19bae36ec2ad8de6950b15342a78d348b2b1654a444a03988a0d5c5014a7d93d63ea253dc4cd0a3929de9b5848d14d1061e26a818694eb0a142f54a69899e4da2509c4d50ad23ac24f5d42106ae38ca4cec54d0aa62c6a4cac0a32a25255e267864692ab30642a78c3692a31f8441d494196a224ee1aa8c3e926719042c8891709e524b63f084f309e20f743f149278ae607942a040b38166070a490c12900a1238e2aa88e2923b03d40cc4917824a0d0a48ac4bf0535) (ReplayFast.packedGroup 6 0xea255dcce5171a2b4c6de8d9d097e2aea5c6d49b0ddd015e58f832b23a2174402b4b758c221744265917d046a4e5433387cf0ede34a44f083c709d6367a58fc5210ba234440b7497d92fa221c58f49a7934e221c63a4b4195a636747058bd32a0a15545a04301864604742da41cf839e149c1808b7511e32a94120831304ba0894979907d201a23c4144815119e12dd60e7805b0603073c29383131a8a0c041208883154a0894478828919e127868a98efd264e1064af79174934b0ed49bb4301839e2a946a28b75039e149c1808309134a0f8c3788021076a04c490a83030cca336c9bb49a596ea073c2938d4522a63bf419389a502620c0c0109327083246848ba4301842235145ba81cf0a4e220c1808f2900420f8c4d2c1cf1e5200846a285272b321844206917d264e31ca180c303095e0d643e689a513ae0c044f0469b814a1a6a3decb3d2d421ef425c469b816a08220e7c1cf1a8a094c11391d10656057c368805904c6094c195822723a2057c36880590482058c0a38cfc84a7051c18991b70a42438c893824904a6089434d83a922864764198920f05122e3234dd0e323da1a6c5c64253a1c646dc89382492cea01641d480a3014e037caf6857316f653ac5a241cf9a6647441958d4500af32fc0a3816100ae41248068efd214a073c1298d47224e4b148714d478742450c04690e29a8b342c5ba4d3586b64b2438f8e6d25963a1a699c14716ea0c4c6858cbf040e14846888241044a1a4c692ccd30d3a1c941ad900d066a438a688c5211dfa0e9c1149127019209540a38313051a438c15e82e30e221c8c1ad869b866a403224fc0c9057a0b8c388869b250e127a685c5c70536174267ec31305de0a2c678d00d21c60cd45c64ced8b7a4e34201861696eb34bc5ba8df299d30bbc05d84030b7e00549bb4cdb962216fa669cefd017e3d9a665c4850d5d32fe290816e96f32ec45bc8bca997b089c8e8832b23b232e602c86d1814a028c06e86d09963074450745b58b6a12ce11191cf096532b67b98a0e994b29fc64a81a0914f229c62d4c9f849a433c20b90de914f093445390e70bae435a049c0931d7d32566888d0b1a2d323e723931c81273ae42098eba804f009c20c84172181009e04990ca800b009c012800499030cd49644c739a4a34b262ec1531fda315e20c84151fed2f1e1af87250d3a4d7c05f8c5684b32f1c34e872506be09640ac81531ed92f1e31c8bc7254e054c7b6825898b73bc476485d71e05315e7a084171e7931560608e4e978f18e405f92a700092efe8bf910b0bae45ba5dad169175f105c8bc4b9ba2d2456c2eb90f6973313bc5c8c3dd13612e3e25891c317131f8427884f307ba245a5bdd17d224e18748ba424b849637c24afc6430789197632185911881193690a8f290cc203da180c4bf0cba27fc32685f10cd216141e9945924661554180895e96f30f4ca168910955327946d881ef15512dde1398bb096eb36946e28e03097e1cda5b1c4a71ae1092e1258ddc967b02e493e4b1983ce032c05c839e95c343243cf86ac9577018c6ce85552a0a1b1255bc3d32a324f02553d1dd27b52a96815832a953b19343e087a107a6166c31991a48c4b12b43124a9998ae35142a28d4e94f3133c4d783b70a81287658d85571439152e50e854b167929ce18685f70ff929b68308a6790c220ea52fc433146b062c1a14a3190c63964a27806b076e204c40d93b9280d276e16286ee93ab1954377444b889611447b048a1878e0b1a35ccc730ddd132e450854d0aaa2aea23cc7cf0fa21e7423c43cb895617ec17386db2736188cae882c1039a491a100c20100f50b1e28f83ca84eb132c35c8c950d4a0b1c13a49b39b8e152c55b477f8cd21dfa4d8c7ff064d26be267950326d5265e2a8855513a9038607086b4827704ec570498d9cb2204ca27498984521ad236cc6d91f0d0a5e4cb829713b5076e25681da8a2702e42894077805e01da2ecc6550bb114e61c1853883c70dfc5cc415d83c6057247ac5f925b9233e0109514905b1924416467586da550a2b7c4d10ce913b6276856e90ef0a3488b4857809a34ca35bc66d0d6d1cd6334873488f3192c23c45658cd61592417c66310ad18962a8938a858b189416245db8be2176a289c0ad0a2501de12780768b8713542e1468181de1a0209cc41702710b5633482d4812f4a5c04b474b89a63ef23a3c0c92bc11cde2f9874a8df70e0c3a34575a99220ba020c65900810f261e485870b350a6e14d867b0522018c2ba83070e6e089c90a921926ea50cc108810114621fe4519931d0f461dd47f293808aeb0a4434288270b2215d432f88f5080a1bec093944b0406233c12d962307520b6443b839e919f1a143e288268df70a442ba88f50536018c37d45758522018c2ba8127040655ca2bac2910536018c2ba86fb8df61fe45188a9d14651bee59f82908aeb19ecabe91d1241e297c10881010cce1f3c3b786fb0f9a29e42ba838717351bee33d8a99154a3f941c38bb48aeb1dbc33d867914f215d41c388cf175d0a46acc8290894b14ac28c4291894a0abc148829b0df6262454e89b106a22dec1bf8c5a931326241bf8c5506a226ba37dc98d06fe26cc1a88c5c852328d425282af053656fc09688752a7e1ad437d832710161af41e3821101ca18fc32184b10b820974b1186050522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474446d427980ae06841958093064a190c0e7863f16de058c0a3822723a2476436886851a820404185864505e258bc9fe83a921fe4dbc718852308a22cf458c8a9501ca118c27483b50b4a090412a827905ae44948058709208d0b5e12584ad1be6323433387cf1b1e1dbc64d4279a0b23f5c86690d321c240842bb84ff0a5e369a12ac95d21b506860498057039e46dc12e8225251a068492692f305ae029405180a701be0ea4293846b04aa43ec13c861921c63d9c8ba915322ca1a4c8be42798b1e1934858938d073e1c3419388ef06f5095604980570342493406f8225251a073c16b846b04ba149c05380a504f20fe430c90e322ea454c8b2917d0896095213cc0930342493402b91b725e6265412e85270752037c05180a5039e089416b928d0b1e193426485ed073e40f4907853f026209e470e8303194906860498057044a4a3412e81cf0a42068431c83e50eba01b4413843f117332543b4c56b22f51d76258917522a6112c67d463980a6148c2d6c46708a301b421a8826834346dc290825d03423d9c2d684b107ca45d48a98451082645948748b7b1a1916b612e852100a6148cb27917522a6119420990fb22c9148e25c80ad09124d6c41341a1a36e148412e8053028e089412083130b1e5664342882703420f9429190b10e1a33c2291c58f156a100c241872d0925120e40286388343163c21a935b133217b4472828507321cb2049c093154a024c0d0821100ae08940e782d70a4616b4241875d11721da42e38882917300b44df89c312c226f4570898689071da42418057044a073c04982d70a4647dc2b58c951df6402c0a989c68907073c02b8093044a0b5c29181a10a4e22e42588483086e5a842b98c950b8e45ea45cc093039e015c11282d7009612c239ecee91cf23bfc77d8eef09fe117619a873c85af0f941f183b726b600842c985ed05ae1172291c1cf03420fe4291876904610fe687d90e907f2179a3b4c0930a4d148e0d095ef0126148c2e393268343024c552809300ae073c2c7864d044a22e40d0802d06061da44e28a7f1a12340c5cf8387122922e62c783e3076e17b4010899908bb0a14098920e8343068402b80930a4e073c4ba823121f609a42d984c8871b346c53f8d03173e22e467c41a180ae089410880930a4e073c2c7864d12ea2a9c25883a903a21ef44b6838d241e2dbc098863d004203d41f18e31009611742b581a092eb024c552805701260904189929f04b6149c4418d2492db0c0c4e241a1a84206822f7d0071fe61144798409380ae024c13080570126099c0e7805701260c94321830b23a20bc4aa8816d044e1a143ff80e50b8e1484180823121f616cc2f7416d902617b2049c05702da09a40b68057039e148465f81ff0742024c2658685104e0c044b6830318cd25b617b937719d236a44f0488ba1f617b23e5c4b509122154056888a8b7f12d4a8887cb091216fa23ed0e90bdd0c06258801526b505b602b81cf0b8e148423e8cbf040e07fc0b68323060250ec342882711ca4d6c1f2823111e30c0c69746398e8617b223ec5210b8e073c25896a102de216c103882711ca4d6a02fc05f192a402c870833515fd017e129805f02be3a447748e511d9e39e477d80c3057a11f20afc417206e3fe48b1911503a64b1202fd11f1de640148af904122e60af431c847c80af015c02d80570ba2057c0a387eb2cea46dc02c80df132a148401dd17b29d63d9c893917521c641f40e6847300be0af401d88f082bf089c19591d102bd257688f900520821c2615e870890734334863841321b50926780824d21c9015e02b8aa51072092458f920f026203d41d29386849332fc41c8527241e04c40e880f504924e1a1afc35f21d1256e02285e884930e8c12489829073174458f852104223bf44418839049a438a41cc98112ea256c4bc897f12f60e0441c438d92da25ac4b7895d12ca195c1c649f192e646c40228593239d278e9bb80e492e717a42f5806d089916e642780e482772b7409d897286bf529c2dc822281833b0c7648eab1ca639f46c082c301820cd481f4025993e2f1c1af8003004a1c7c36192f51e624d247af49a9866a34d205fc24d25920d6c392869d017e3d3c20c8f5291e3030491e469388a209562d38cf284930954124824d1d9d095676082552169132e265833506623fa2265d0132179094e76090cd082e436a0fad0e90789073e34981cf03ea149c47841f58d26016c0e7c25323a2073c0fa869313522cfc3fc82270656040426594b715752766178942a84a71a4c0fa82529353094c65e41f5839e1a4c2e8825d044e47445a1415f82be32e201fc1f5007d1a4e4ec8693039e2cb426585231106403450289c113c627c45038655095a488414d917509fe27849b291648d272cb44ec8267039e14844ec8b2d044a26a471f80930d2608940a3824106260c248f7816f1fa63492349c4cb0ff22e347074093844a051c1208313065a0d6c392869d19a610ac3494027804e024a596cb2d044e47440e78b438996342c9d68dfb01ca2b4c6de8d9d19c60f4c25f866d07024692596c9d91a160894a5b8211039e132c6fd8dbd1b3a2adc69349f996862d645968903169527664ec80571549276629085d104222dd40e780571106281c50289c113b227e4a4d838c96eb073c2909215020256645ba4c758f7a) (ReplayFast.packedGroup 6 0x4744072823121f616cc2f382611a160bc417b83a3010e132c157435f8b8e174402b95990d0a202c2c884b12d420d7c11284550226342c3de847d899632aa22ac43526b611a403e88e486bf12c419291d10c8a0d7c23483c500fa469a1afd6a1096200842198f77085a066c9f7434d8962115214fd15322ea106477e42659a5633e42558d1484a31fe43e68a3284930c248f78bd107f904ee7b39127214a3bf4806829f04a204ea0e7c9c3136e12ac4dd413fa00e10647f9409395f20f4457b405f9daa104c76c405780ae018c02f924d0146016c17b80db013e1f8429484f3024a2e2427880a70752032c06f80a51e5e1ccc1fe8093073e0c248e8957d06f6084412e826d027e45ec1259175095212b46ab409380ae018c02f805b249a0bdc06d8529014e0ea406580df0e0e024c01d80fba0fa0544806405f869a017c02b80fb04ca073c1248329044e0c948e8832b04d61a1428b87ff01ca554427782ef05ee0f741af937684930d3407d8057039e0d641248268827f00b41818b9f1a3633e453f864b027d114614285ec86b301b41db8c5084930d3417b82ef039e03ec02b82490d0a314401083b507ba0d6422883090cca1fd2228c34d00ae017c124868518a2164c86c85ec86bf54443e5435980c64e342df832709de1142124c34d05de017c27a8056839f0d3407d8267069a03ec134834d01f6017c02b82ef05ee073c03690fb0fc231442c9843b086a12d405d884f06b2092402f81cf00ae0d340368c51087603ec87d843505ee12d4427859305de02ec1ac802108f90d66acc90b101ca1eec63141cf869a0bbc07d826500be015c27a86850fc231442c983c506be0d640e7955086bf164c1e284c90bda0d7c184955089eb4854acc812508fb2df486c89f081f70d3402f805701f6083c23e832923a2204c46d82f104c111f602b834d0342024c34287e109e603ec1a6805700be024c3428c51076e1f842e383231e6e13221ecc351226e328213cc27913e612a44e540fb869a015c049868501f50d6687d847c869b015c1a683d9065613bc19284ff06b213d21a6c22900ae17441ec805f069a06841ac8f4b064e57a425888b90a2e4dda1ecc5d100ae018c0d08fb5110650843b4434d80ae13bc0928255102612c4af483e11dfa11341da9333013229a445c42d7887202ea157c46518f2221c4d5425991862c5446182591389094e7f68c5704a5054e0a9835a817f317405f42919e7e06ba12cc8c3117d02be45389a7069e0d345034093ab32171a02fc05700be0cac049822723a206bc628828900c602bc27783b7076a0f7453480e50962022c9bb8d0b04b23d1c1d183a7099607444d64259956626445dd8b8117262f0c5db83d9147102be02f83250c8a02bc02b4253a67a39ca124c0e5039f1994ae34195832a229c4bb419599ea221c4e0405f80ae017c1248b8f0b8e0b5c77e83f91b524cca0afcf3f1099017e0498249055e14bc13482af00ae018c1488d2f039e015c15780632b321a1462883b5012609245c4808b078e2e3c29794b705220904189805f064e3dcc12c82fb13ca27f45038e1b1cf23ba428084fd0efd017e02b806304920abc1488b8f039e56643428c51076a0edc5c495d90126022c3f0852f04820c8c79b805f0e660784658405f84a6024c2b5873d00be24745e8819480bf15ac129815f00be054c80241cf80ae024c1248063055e2e3c297829104223ed40e78ab3024a0c8c13485b50462346c53f8b9f1a4e0e1ca8d452f84820c4c177825b050e112a228d377074e07444b642af8452024e02b8063055e024c22884ff844e47444268c510342173c16b80e51b520f74258937688a3015c049845089eb191427885d12bd2145c9c644b39306221c5924451864a4744031957b08a20ac433a828b0d360ea2228c32500ce314403182af05da1744676444b910633c2049c09300ae018c15785cb04920b5c6d483f926ee0d6425843f98c2231cc8be435987ba225462842d79f6a278445c40938126015c0368c51076e03ee3f080af849213c2049c09301f602ba13cc4a7095a273a07dc05700c60abc12485d101f609e490783270baa4e3415980670a2d09e6031832304aa54741f08661076a4ddc441896c84ab0f7444a891681f712c49b28b1101f502be0498057015e092412a80671069095603182af0ba2073c1918125056601ac48b865d0fc229b41e2809d21a22d845bd83588493015c0d0c0630a5102be02b8063096255dc29488348127015c03182af054e0bd494f80930a5202bc0d08249064e18fc3218a432719092615383230746119c363951d07c219841da89e2834312c400a936501f70f7444a85bb188102be02b80630a524a7c23484b101f6073c05784b10a523ed44b681a126ed073ea9e84f483430c8c1af856b28422efc124897c81f7015c0319215060e19843be8125122e12cc054823104120744403409380ae018c15785d080af073c02b80930342089c19291d106561a1431f864323b22dbc6a086d102c609e407d88db21f60edc21a843b096a03942e38e1c81f7024c13c928d00ae068419583250c86073c31f8b6f02c6051c11391d123b21b443428d41020209042e985a507f243ec1db8435087610fc25a80fb01ca112c1d4874301962a0c7a3825510720b5c3df91068897097c9c643f984f206841928643039e)) (q (ReplayFast.packedGroup 6 0x9c24780bb038a0e8c02f95f506620b241c8404f82a6013c049819f0466483c42683270656008c0d782290ffe10040b381ff1055067e0a98093009e067c1918233035e047411480232382007c111840110561434636423387ca08ca0cfc5cf075a16ca049c04f02a6024c3bc81ae832b216c30b40af9c8a09340cf409da30635c42538dee8127008c02784b10ba20f942d983ad06461f140d7811d012602740728f3f1905027601184070f8a12c41ef8507081e21842db844300d6229c4a740938ba2213c1a1830311ed013e0a984b10046018c04e85cf01260cac9078327253e213486c8643009e3e44114851705da17b43ff84010c2a02bc259404f8126483c04e832b0b9e0c9c18580e50c86054c86c929f00c6008c26684b1046608a440982ed0d52143c1d38045027e229c64f804f1dee391497e8e52827f06844c18ef702b641e2049c09d0b9e12c401181950c7e0c24191884d01ca245c1d68591076a068486f8ef722a204fc19a8092832b054c6e58125013a173c03184b100460c942bb8f9104520a9c8e08223076a10041e0850d236213a414f81948aef02742e7815300c612c4119822909920a9c1d193770d8e039204ec0630b4a027419385d1271a0c9c90784b101ca15dcaf485168aef115444982791f4e437c91a8ef6813b054c0318023099a12c40928bad0aee0c8c86c88bb069a01b404f80a92bd217440728209109e00fc04e8817114e1fda2bbcdcb00c612c401183250ba214241d6891707c21fdc429806d110d054e2da81530aed11f635c8ca304a1054e2da86850482054c25880230626197c4b1847d064e2a3c321830b07ca039404587ff080a555c42782312c4614ac3868167028e4eac05f447d8d0a008c130832308b6216408e852b08fa04ea2dac1530ba243442d94013a1be3bdc7b1900722c2004c8bb45b389620f9425080570342454227ed1bb0a3106be29584fc82a7008c03181af0b66483c2da81530aed16d68ee8b3d0751054e3428a8f064e0c2c321863f241e018c3589341102630f40a983a911b61a6c30b415382a61ffa2d9c1af0b660c8c13045b3824a1a1401188bb0aef171c13441af896206bc9078a19051a174407290d10342448c86f8ef71f4e0af406492bf254d1426202938c835f14241848577010a06ba2bbc50906460c2431f84b10046245c2bb85cf075a16447c883b514d2247407281a12246437c77b9043057a032498584548b23133428c84ef046515de202852f8ba24e32284c1250962008c63785d1010a22ec48b90d100ae06848ba84ef2ab208ca042c06b013e021223ac40926720c9a204d1bb0a290b0e32f88610b8903ae29595bc817f009c1298335017e26a2058c40908ea02c400280ea80932efc6a582c300923d0cb528f3085870b2c161910e8a0326941f144f589ea13fe295829e89fb174409d44f98a121ba227ac4cd126d132627791f085f302e405382f888fb197c8f28518882b41e420b907087bf4ddc1ef829e80bf11f402f8415083244ca23ed12f1da6105c8964455827e39f2227c58f022d103e32f858f0a0e170209dc4b107ca04ea08bd3cd11e60d0a075c0eb022e5522204c44f1f423e5a1fcc7050812386498f42338b9a12c4427830300ae319c13282331a450d362c7888e860f17cc2f88b4c8297068477b913f22463e9c803814b21bd06860d084a7095a2c820d0cb4509522c6a0a9c63f0d6210149c18a7a82770a7c1a6405786062c52011c13b00ae054c0d081270242468c011870708d60abe4098466834304ec02b81a1038605ac38341a184064bca011c1530276015c093812123b2016c8d18707249a027c05280a3014e0bdc1d481bf132a05c412e830703420e54acc819b081e008c70e83f88343015c09d924d013e02940518171044a40f412e8153073e23c457d8e1d089a222a0b8c22723a20e7a09dc13b02a70684290413b88fa015c0b8921511063bf419683130276403412081530e3e1c94361869d2456334c0db904882e313d4157805708aa12d41f183b7076a0ee40b8847d12da13249bb44f588fa220a09dc2af0276015c22a84b507c60edc1dc817108fa08a4a27888309935a84369917b0a76508225ac875025a2e4209dc2af00ae1c5c23e832b0242204c1928645044e05c48e8845507c603941da937708c25a84369853b033606fc1d3826b1f0e04ea23ec45500ae05c415785d10b8e5664342880b07720eec1db84b5044a11f426483bb077200849ad816d1e6e0c241b144c99a16283a23ec5d100ae0abc22a85c72b321a1440583b907760edc25a81d11ee60c8c79b935b1a160e9423e44b5896a07448e885d102e2132417883a311b6132c68589aa899309842e844b5865604048e880e50ba21a144058b89036606e42a085d1074e4ff446d83631a163d1c0268b7917a5115602b82af060f23ac1f242af80ae0abc22a829f11e24854090830711725914405959909b60fe42c9843f00464b541e2445580ae508c02b82af08aa4c9c44189c688ab12c487d848508d20d7e03e84b8855f015c1578171824e05c2157c5d10b8e015cacc868510160d7c15784631cb243ec21a823102260392157c35f0b8e174402b95990d0a202c2c8802109f20abc22a834d86060d3222ac5c7046243ec2d985b50bce0c8c6858cac855f0d7c2e385d100ae5664342880b0b22) (q (ReplayFast.packedGroup 6 0x2a5490780e5064e08a401186450ffe190c10885cf253e0bb417a82a7004a5a840ea80150602215423a83c5078e015c45380af1c1e2b0c5688ca30bf244da02bcccd152a057c5ad8ca3060e1f343778a1f07022c1a012d20f01ca008c19386450c7e0c2c2528643109e05b40228025046a14740b38ca30ab207aca08950b1bd9004604d8323012602fc05880130b9e013c0aa80c100221fa2024c2f90d5d0046011863b0422173c114804921a2015c008815307f2057ca2187cf0f3a27e498e8b5082bf2d745988b47169e08d474941538bee1ef48d78409075100462e7804921a2015c114828d004618ec1918155023a213c9bb88132376142cb0192f500220cdc6a5846700ca1f640b68611004a2d7c6df8b5b082a175c305925f21dd012611480230c7618f419185cf02aa040494f82ed05ea0a9c4ad804502a65a8435781d510aa11b449a8409078a2a541fe83c70092229c70794430f9e1dbc275834f190901260a38b5b18b601247a6902302fe416a0a9c229054e0bd4176929f0c76047415780232aae213ca98842d259e318c07240c18126026c19180bf0162004c2e78155023a013c01183430de2135c79c82290a3a0ca40ff409b812602fc0588013009e008c8e8832b064a191431f84fd0a3a1ffc2fb809b0752079c59e8570813717dc54a855901ca173c1d681d5204a4d6c012823516be2d6c65192212a1500968b48baf1e05004e04980bf0162013c2e3815f04d2008c04d8325064e171c0aa882708b6561417782f7253e004c01283010b5900967f88249126a2012009d29f05ee0bbc011863b0b8e084412090d90bee334454a891d2052004cb5086af03aa0054291885508da10241e283c7296e051c0808153046a2d0487380491e05004e86c80e5253e18ec08e81470b8e0844189884f26ee204c0b691bb0a1652dc308801302a611bc01280c082bf013c04980bf0162026c2e38155104e008cac286f11e72012a0aac327026214ac01091651dfa220c1f1933512d9026e2e382690612008c185863f0c8a12944138175044a0d8c2e38323042217dc54a8cf70c86090417782f701365a8400a8523073e52dc6668153046a439c887904d07ea451204dc0e50b8e089454a8241109e05b466694b70b8e039410886110ed6026c0a982351769054e65182510ddd02fe00f809f015a1a1479f84b90ba20f8c2dc40b18046024c05f80b102aa054c19341558a5e02fe0118093009e02fc0a983270c861ffc9c6802312c608941b182110cbe588c30281550bda2c4482f8c1482ab108421a829b1c06323c70741538cbe0c8c22d8859023a129205fc02312c6039432f8313064a1914321830b094a209c28e8cf70bee46bc13082f1290a5544120815302da02fa0a9c2ef024b489c1614093809e008c0498155112a054c7c8815f024a0c9c28b9340824b008c0a98f91024a47041ee82290802118c234807f0971057e44a80630046474419285170ffe10042318aa70d5e31d20aac093009e008c031868517122e642869343024a054c0ba83430646088a0a9c405033d024e049804f02a6057c031804f0126054c0aa82590b9e008c2668233154e0e345cc91ab03a20754198438d954e173c01f8331253e57543574331a1a2260a194d1b900fe11a2119d3771732213a0ffc7f50c8e0d0c1e1846282ab173c01191d1064a0ca442680e50c7e2fc41a18b990bee213c8d78a7a82a7008c2e8938d111e225432e40b18a5e0c92049c04f00c6008c3428b8917324d0c0928093016208941a185c704d20bbc17b929f02a65a848dc885514f618ecaab415388ca213c21a843304920392058c68517122e6401184cd23a20c9432187ff01ca171c1e2826910fe213a049c063009e1a145c48b992686049401184cd10b2067c32e8323078a10d432f8685099a098416182ef14dd013e0278089ab4a008a027c4b10046054c027868505de0bdc0498155011205d412d80b10276056629585070782209a058c02306120c8c3ff80e508020f7c05d852b03fe059a044c09302aa3e440a9804f05e20bdc17786850046314420083c1017602245e891b10bcd02260a9804f05de1a1417b8155004608cc6288401017607141e083b50126096c03184e11f220bc404482db096213ec18980e5053e141c2868323187a296422a8cd11126056405889d08467024c02781758b8e099a0acc6491946510c3e787d50d2a05644948a370ddd056631184ad09521f945608175196d05560a9804f05e212c40aa8159105a0f94427802d060609941c641598126171a05fc147017d055604984b100c6171c0aa832711e2213c264937682ab013c0a982ef0126171c133868518a2008401184cd00c60bc412084b106120c8c14280e5109e204c28783a3074e026c7cf841502b2055413c904281373b247618e9507ea3b72049c04f0d0a054c258802312c6024c202819f01360f94072882709fd026e011868504b6026c3588324833f19743ff888e8127013c011896302a60bc417b80890962024c0cf83e50b71067e01189630cbe0bc417b82ef0d0a0904258831304b60c941f280e50c8a190c14285c5094a051c41389c90a3a02fc0f288e48127013c342815300461974447830b0126096c4194093809e1a14011865d111e0c2c1a1865f17e2258c0a982ef0b4a0bdc12084b1065613bcaab80e50586) (ReplayFast.packedGroup 6 0x486335866d199d04762fb964506850396142895a81c310fcaee40df8b2625cc8e7861881bb10d42f640d5a9e614f2060c43d093902ce3008bd881630f5c6d04089830a0222057c18705ae1d3a04ec3a7037d026e3368cdc8127024c2fe85fb0bf22e8a049c0931792180c6ae40938bfe18045d3408987324e1a031c023131d016e2fe86011bfd015e8bf803b9be6377c2ad8dc4804717f430089fa8023008cad280110076015c02d87eb0406049c0e140578022008c18982410d0a202c0108057040648440318053024e512cb2080e5236a08448db83a918ea070c3e28743185a06f459e9545263e34042199531296e126c1e38559028e022411a910f21ce32048074089994644dc6f18a612442380202bc6851016008400880230e0e4bcc92680a501460bdc1d48171073e06fc112811312c60634389844d12b500ee00880230112015c02d87eb0ba2051c04991b72cea016415983a9013e037c36886a3104e0c24907816311e200ec01080a70146174428a930f1e5e3872049c7eb25460ada02bc685044a0bc402b8262811302241148011011246dc1088291251a008c12e8093241e0c9c322863f0c860c2c3ff87c50136018c029809d06de02bc8c5851708023e44232848314b24a348c58f9108ca2c9c54195dd08fa215a057c0af237e1462057c743071203949468c75167a4c7c2f48ce5296e14740f38571261e17dc1db8a8308fa2f6c11a887705ca104c8aa409d87521cb48df85192a2e3e44aee409b802246dc979924d24460ea2049c0230022022412e8241236e0844148928d23b20c8c22d83a9012623c404d814700c6014c0b1811d104e02748c5803ba18600ea04ec0230a2a46e470e83e51026305204dc65f0ca218ec8ec928d23464934053931f013614342058021076a13c4098409b91e2026c04e846704aa510204ec3c711e213ec8f8835909d252dc059827907b2027204dc46b013609e4057815120e2104c83440af9fe6104c7fd409ba00e437c83c8f63066a0544497409380220224148802308b60c8c0498163104e088c28c409380220224148802308b60c8c32391b723b20ea412e8241251a468c92680a50146029c1f9839f12c6024c628840b0949024e10884fb044649ec79c859308c60a1c47880931ac62e6c20980b28127024c5468d6d1aa2356c6b58ba5070e0282049c5ef0126129c1824093816245e2044c01123a20cac8ec8cb90522015c131829100ae4744120801106560c4c06e9551249a051c0b18cf080af0c94008832b0ffe47648e8802304be171c35883a9080a0b641cf80a303e62e12008c0890022008c02b801f013e02b43428f3f10ea12e42e880e507c622ac27a405780ae0a34008819d0046202c010809324220c24a6e957d015e14ac0d78efd21c602041268f67110601ca049c01110fa03940088057101622dc04985d1013600440fe820501ca015c01180210182218c4c6883109724d6c05c828a8183174427d84b1035e13d409683590d7a0c9c31f850914f643440a581a11fea02ce8bc90070163437c8b6845d22c1026e0088c75101600844c690d1027d024e02b88b700220e9c04d8093035e02044074093804622dc2e887c505da03940088313013614ac0498efd21c60c9412680c0813704b494c86b480af026c148801100ae3f74193812d016214ac05981b329e902ce0118011064e04840578fdd03a209a419840b18022015c193812d1fba026c01180b10a5603940598c7527b644c424284088167140414f40b18022015c19381210522008c057c5c711e6202a02bc01110fa0c2431f86450522004401180af016214ac25280e50276145c27a848500ae12e49ed840501b202ca058c0af0c7e191414880110046202c25284050b8d02be184830b0c8618fc04d82910022008c096953f13120d6425a851701aa296453d855903ca066c24e826905220044a9f8517061203941ac86430c7e588c2e380af0c1e1142057c0112a7e12d468595ed075207ac6f980af0f261e740708e02815f52bc2be91831ae1026e148809b015e02c41148011064e04847ee80230626090440582ef04b623cc47880c18a5604ec2258cef086a0c049ad8463262e4dda058c09b052202bc05840bf970e3642058c32306120044011880b147e024a057c011004604b4a9f94dd13120c9c25a83e1076e0bbc17b830b055a1d3c121409b80220c9401182910d6a512c8e88b9d012718fc32280e50a5612946658517080a171c14f404f90b6113a008c0890021009644a844c802728bc2a18a7080230044049804f0026009402bcf91090a46a4a5f40259f22005695e84628027013c44a8011004610144d88023002210140098093002a009419185d121a21fa40ac8883130500960118405173900561308323022e16bc13440138022024c0278ccb00ae004c1958327253e0c2c28b8465077a0d0a009c04f01260044665805700263e4400a929f0049015e033806d004b4af423240159f22008c19285172056209c20086af08c5004e0088093009e008c32f8407080a1abc5ce929f06461bc423540118136024c05f80b10026013c008920f064e33dc3ff85f7002a009401187bd235e11d41d44025812602fc05880130b9e026c008804f241e0c9c67b830b0ffe17dc00a90d101ca190c427881301ca17dc10880570bda13a43ec88b0802b)))) (q (q (ReplayFast.packedGroup 6 0x534c54346519a9e154454546278c4e0e141c18a3a8c4f29541c38b6c8b5f087471041ed83da497a193c3270b5e0e141c193c5147658c456a834b0632298c3e6839528660c3471693948b5f00441938a55070e2db417893fd26de0982193c4790ca2519433882f1064e52c409d8d730b5e19b43348cc12c6235ba2d7c6490f820d2c37789d50f4231ec3148d3f271e56d428f88dd09fd0c9e33882f1051a519432884790b5e1a5c19386270cce1a143e74327828e17fc12086490f821f743cc86f713aa1d9434a879706061a8469684bb0bae1aac0f68559064e284448d46a195b2210442283ca8d2f519434b866d0cd2335cb188dec8d2f1bdc68b45af8bfe00441208649129a11141ab8a0d12e2208c40f84bb03d607b41d48327072a16ba338d4650ca2024c3388bab0d270874ae046718126519433886508d0b1bac01643278f261ee454382e72ba20c9a338d5c1043a2e8411cc6f707a208e2328c0110a2f19245208c3718323134328866d0c4e311c5fd86670f9e1f4437596310a2d194600886f7180d12ee324890f0db6189c25d447988f219443388385159119c63288479150605d45648d950222052a328c4790c77004461f44798ca211e41c28ad90c762a4a23cc13b1506570423c8a931a760c740a5457787ae106223cc577083211e468286670c4e1bda32ed5c1043a15f2328c0110c9b30dc612848118310ab61ab82ac8c8f0044612855f183118ee2af8aa28bf716e42fd4639a786313452a8bfb15ce1f3a30bc73b2b81185647285e8855f1bbcae0862d063a0aba307c3d328890a1e47482868b6716cc525460b826e1bbc5248e268bf730ec2fd8c10868b18042ff8b65068902be00f80ae81c3133c07045ef80422b7a2f0d20b29150ce6338884881070ce404140dd8b2603720d6c4d10359068e33581a28baf17ec40643b38cd60eca2eac64b246513b609184ec8b9f471440a45cd802208b22e5c3810d6d17062aa88fa81070b24041415d8e2605722dfc8a91e9516ee60c8c4517de301a1fcc37d07f116e62ff88ae8b6f0f1c00c45b586aa2c2a15ad269056a4f2403381b1100a3864321844d031238aa2d9c38506fa29aa2d7c97111ce26d22d6c657191116ae7aa857283630a040d883792b2e123c448459198260f5c60f457d978a2eac2408bb28aef0f5c1e88d048aeb123ca0c45538aa60f3c20c45438ffa4dd2297c81316a9148e33184d92a2d145e5d08897150200b435644198c9210643e786670c4e53fa20cc76f0831139626784e48887133c22189568a2b19541aa8b3a8a1b4a5c42845098ffa50ea283d5b50252080c3a69534894f129c4ce45018dde195448f445588aa3b5a0f1ca2903c60e145154117822e0d0c32284050a390fde520835507ed13fe266851f0cc6545a0d0c163034113f6a8395fe89eb2c34377433daa860cf2272c74b01a913261aa8a54896b1f3c3ea87290eaa12d4ad78cc9196a3384660918119ad12d66038c45185630648c08c368967487450144a786aa303a252c133038512760fe95ac8937068451f448585620e8c2ba448390060d0c2778c5888fb37749ab8da288eb1d5c522446f870a0df452b445d8952538c5ff44558532242a228c3892651113e6248385292a3122225d4a3186d11169b0941285731bbc33582b91861110eb2980d4887310dc98484e9035e122460a441989ca1e621a2c5ff0c022dca07fc34502ba03fa209c51f1d45103e2c7962c881310c405d43b18a42173c89340178762005c23b43f996062c1c5828481160101ce77e80731ecd0f661ec83f916990ff66b285ff1be90fe62fd885e87ef267c50e43f58c82179a1f9c4c517d50f7e2ff85f918ed0f662ff885e8787151450d43c18cd619b45c543ad955e26ca1cfcad30aa237aa1c8d3ad0be64eda1c6ca390aa22f0a1b1c3f70866150429d9401036e1b4c2334359aaaa34ba1a7cd751a5e1a84704416d82da1a5a19bc64b25b502c60588d70866b19b43348ce284f32f4c5568bca839f09e40e743318cce1f3c3ce85a30f9a400468f432b87de16aa194c56b161d0c9e160925e864b007c1f1957683e711340f98342864725cc035844d0ea60d0a157c66d0c5e33041578cc68617171c36b4309892a13a2183cbf71201018e3008b7e8047008c0314305a8da5822180c66b1bbd0be6325961685db3e4439995392186413a172cea505b3419420c8a2c85af25bc2a889f4859f24d421b84e8855f0f5c9f482ce855b274c4ef848113ed0a7e2a99450853723942f3405b80b62f5c2fc8bca8523092c8bd428793721edc4de4023804617e44c542398c4e08e2132c0a5286d0966a0e846884ab468c23540df889a037c035897284a3063426d843f0a810936a958df0849330b4ab542438a9a37ca119d1392282105c76f42299b3a2ddc66242258c8a257a0a8c15102e237fa111c7c10a2246943d088ca83ff164c0f9c36301b906be05280a70c31037e308844d0bc202ac06f41a1985a05940e1419f887e4a3a0bfc5f91c2105c62fc85ff1ae105b60b681711b2505d65288e0082e30f3c1e98d5e82db0f441e98d3882bf460c13241598ade0384aee8439088905562a6896482a715444fb41518bf617e46af414b9092276a09fc83d0bf617fc4fd413b8bf217fc6b94131a2763b6c20b9134825b192ca0f40e180420382093d4570d89) (ReplayFast.packedGroup 6 0x1dbc292860b0b5a0e046228211056209b461280fd052e3f9461340fd81fa3124b0d8475192e3f922d6c3190aed0c5e3b785f90cee19bc33c85ad0b060c5c2cc831d09d50c5e3b787150f3a192c2cf93dd062e138c3e145ad9b722b2c6578d968afb1bbc31c961b188d0e0633387cf0f3a40048b587cd149a0e04624961b17e515de3b7879d200216748b58633070a0c6c2738a9a827f04fc2dc455f80221dec9e2864683730bc422693fd27920ac41e281b9087656b43f883a8895f1e74204864b20022a643a093e32c3608e4281939b0ef512062cf85a30b0617e41fe4409a942586c66843df90360f7421a8462879706241bd425184a207fa184c3090bcd0dc621a8342868b1b5c3574303a88e306c60e424d802201120d5c08104fe5572022c045088902860d68802808b01140508203049a06ac094920b241a484c03d84af02ce199c02c87cf05e21e741d486a30562084400c83c707c251ac1dd85a30bda37e20d5c24d0c9a09340a3834b07be0c0c7ae8c87035631da181c34b18d60c0c1a28c7f0abe15da1a2c0a1033a12042d688ad0796199a181c34b18f5093602280a104061924031c081037e0bc435886b4808b1114050804511a2018a0ddc741291e04b2031c04500c61b340508801040606ec12886d7068506ee02283451a62060e2be864d07061972031c34518fa1934849865c808b111418180a10252080ca2a856f037606f403e806303061b5c40d8185089a1abc1b88397081201120c1c0630606028490584af0252080c0de86670f9e1e0c3ce9455037609340c18050849b06f435b83c708be093446d4063860602840948203241612bc2b7806302261bac1e386b71dae54a2375c6670f9e1e74a3d85a318920d2ca2f46e98b1e1022225c0b908621aa453a430381420c0c101844486071114050844b06061b5e0c4811b03790c0e050880106061b32225c6cd089607fc1f144c9838606fc08d95448897111405086cd2aee132422581c3037a01f40c48185089a102435786a923fd112e05086cd2aee046c181c6af0c0a0c0c22594971d262f82354c4310912118a264c0a10d9a1b5c0de84c92aee062c22686a88daf028436695770236113435484c98992018e243834b00c513266688c7d1b06537c26446d1a81e066a366d4b7060602840898ce5089631f436687cf0cce18aca4d87370b591b36325879d0f322a5c2a6931d1766087461246c7830e24d4095424d82e61604226938f0316093214dc19b037e47ec22f829a8d73092c8648ab08d6f06f426984f687e3033c1f8427f840a07f4178886304fe02ec2189527289e20a49ad83e2836306c46a946b585e20ea2358c6a310c51abe9ad83428813239420445e98c86486c2c9881a881317a42f3941708111aae2b8928f2c491aa621b88da8d0b0f5c6614657a3f22012307c66d06fa1e621e5c7d70f2e1f5434a87cf0ec21aac1e542e785ce35a21e1d6212439028600883c30696195c05086a9088a2954357844b189a154433387d70f2e183c624947b078e0b1c18192210d0a38ca307c6670fae1e5c3e78783189a17e42a88097186219ac30786ee8d5f0f0c1a58657184a112c33387cf189a240c18146a987860d2c32b8bfb14aa313433683810bf21bbc2a8844a87870f0c05086a90c9211145f48c9914c6234c65483850aa217e4ae184c904220bc49348c010dde314c25746a994ba2fa45318c89070a044419c86ae87871ac422283c317d232645318c610aa21aa4336939913aa1bbc3d08c910c5222842cd46b194ba0f0c5f48a6318c2322433681110d5f276c354c5f919511a8653488cc89932fa4a4b95df170507662648846812f133c94b8e171c6207640c891b901b2025a031c5f900c5076626781d923ed1a5e61b8551058e301c4cd84ad15791a166268551114a3b5c60384ad244215fc2ac81ef0e66266c338c4330fc5183e2a88c4d114a1b346158303095a15fc0f78c531335121e2fc84868a9714a409784f2890f18045b44479984a4f0461543c18c961e648b58b29043a0f02237c2810dda386482e8804878711bc23c43878a9615441e142e79bce12046cd42399516121c65d40a180220b9c11c834b02ea08446388a5b18ee0e140504115822a4c72173cc190473183c173834b070a155c11c8c6885cf192433882410bfe2fd4451889f186e31340f6c3870aae199c3ea87d70d2a1e5c1738a870db6574416081ec8ce3155c2ff817504225702307ca550696298a28bcc0917fa183c60544c9862a04b21fbc239180d089e2c7883a82eb0fdc338822712760fdc0ba8b5087ef05d41fb8671044e132428b83551831145e574838514291326338822707ee19e428b83550c4e1a142648395061a586c6248c4d1c5a30ac32a80ed0cce093c3ea8695150d132633883f70a2e089c1aa93bb0ce2089c26485168d0b0d541138c368a2f19c41fb81750a2e0e145134517844e2bc21fbc671044e0fdc1aa851687ef05d459281750ce2089c1fb8239162d0f662fd835507b1086610c95c08ce305d4008864995fa0d549ff44bb86ae273223ccbdd070228f2193c21d0cda04b209fc357027d08e62ff823882eb0c9c5448479159205d40088c3f070a35846f1864906ae27fc70084ab0696328425d8df72866337433689d524b624246db44bb897607ac3af921d0cda1f5466e8695072a)) (q (ReplayFast.packedGroup 6 0x1a54b15860502d223d430383c7033e4d6c3f1801882d331141aa8b5681a301cc01282b70fd6244c5af802500e64e5415b87eb1226199c3e7879d0bf203441e392dd16ad034614680cb028e01cc01282b70fd6244c9ca88892b6a199c3e7879d0bf203440b483950fc20ea4278816109ed05a62fc9395056e1fac489819502d20e1c2678ed71c5203520cac31915e105a61fc857d0cda16d2068d0951d6a421c800849e80e708ac012c0cb065a090417895b5004a1984a19826304d20cec3a6821100a60e6c03980d10f8a4dd441791cf032a16f2068c5a5051a14842af912721c60a2c15e9109047a1efc94387cd263a1c4432a87a305c615846d98d7b0f2e0344aa9407385e2032c012826900a6098c10886610e9a50ccada82d10402157c0b480731efa1f3470640738d5e01ccae1811d126505a610181290bc2484c31c40738d5e5194ae1402581960bc4039802504c60ff41088169112a381c108842705e256d42c1921d0f9e1e742cf83c704d2014c05d91932b42150c216954682d305a4123866723321202012c0cb05e2098c11c8073084e032c1fe82f104220f0c18b820327aa218c0409031072a1324145811b004a0b3a18bcab92b862b3c622423981960ff4178826302d217e432582110cce0cc43e7961b0f3a43242408a850b2233cc307868480e7032c178826300e6032c11c83fd112a0bc4108831704064f5404084b5a0620e54264811b0a0d0c5e9ca86670f9e1e747038da30b0640042cf831717c501ce06582f100e608441314381874a41f2039c5f9019608e49ca83fd0cce1f3c3ce852105e256d41208147051a43242d183c7070206749ea80812a4e39641cd807300a621521c0c6670f9e2ae42bb838084730bc41fe852109620f948a9824704722dec10193d521d23fd470e94eb1a2d0ff6178915907fa225413193950cce1f3c3ce84b504221f3470385830b3e0f1c00c87e308d2383225ac2f10bf2098c178892d0422168c3f083c72aca13da1fec2f122b24e541fe820327aa04a490981bd07120e5400c8173078e12d433343fda2b24e540ba82110472199c3e7879d07fa04ec80043fd9aca0ff44398d20847305d410893950c9617e433383310f9e586c3ce90c90d6221cc32882388d6305d4108889711da570a31cc34310f61fd2175c2eb04d116de8c984f08a4f170c057882080f30b8c38780788a2b08442db84808a0715ac35c90a68197032c2e841a3834617e42cc8f7d0cce1f3c23ec76f08f9068e66882ad0c960fe40d1850287f318e428a86ee855b285c1aa88e283474e049e28c2514aa068c618428787b2424c32695c106aa0fe20cfd3df1891032e0658011050e067c156889501cf171ca198663067650ecad0839d061e039a28cc895080e1412276c12f0add067e06582870a0a00440cf842b904a0d5c452419f819610ac03dc2f1093a13342e38663067650ecad0839b061e1ff40cf8117080a204cb11851909da128c102807a88570a1c203c4cd0b8e50cc331833b287656841ce830f0ffa479c08b840502b24a3cb1142878b8e50cc17886632b6a0cec3a695a1050e225407342e78d56045a073c5c70686045c2029623251e128c2fb820500fe039a143c2f12c9a171c17895b504020f94ad086630e9a109c0cfc5c70686045c20296232aae067c9134201884e147c3e98a110856101c41b41df8ffa0d020b4c65305cd032e06581df02d2004429482f110c601ac05081ab0cea171a0efc1690022077c294820106ae1932100c4b107ca0a1c0e7914e83bf032c0b48011027e464ca4583c703be1f3c3ce85a3042214120efc667278619544f341698196077c040820105e24f541019637064a14841ca9031037e05a4aa2850786c60d0a100c25f04ba3e1a0efc0cb05e212749ea85c707360e54330874d03be08049e482b10abe0a2a100c521040653920efc5c70cc24f541ca839b040604a409a92130a0e157c76b83e110c20ed429792272c4504d609482008197004409a81df0b8e1984a19850504221acc19d815501961ac442e83571871032e293858f081e183409b80cb0d9e292453e46b38a52225432ec1ad0a11092e2c7895083bf04d4196817504ba171c2d2943303be092a2afc85b11ca103a125c011027e05d410881550abd077e00882f104820a34294830513d615ac87091251df60af406491e305c504d6178865d0b8e1984a19874d0d660c940ef824b026a047454a424ba8660bc41589543067504d6008821104ba04d4358811d02ce17cc2fc81eb1efa092ca088de883bf1484330874d2b6a004420781df11ca081c09a81668d6719742e386610e9a50cc44a860b12660bc4ada85c70cc21d3444a82f328661acc1588675867619d4a1d46b38022084435885f30bf23832179c40f11ca0bcc23483428cbb05d410885c728661974541813b0abf157cae0465d8b8e50cc008865d1bf205d410894650d635704357ca4f01da1d5c555465da86619840ba821105e256d4008858f088604eca4095c1278a140c3598c191c661bca323cb1127b211920efc6610e9a004402988e5026a05ac0ef833a8c17133c2fb8a6683eb0f749ad843503e911a606e83dd086a0aac23445b980220ab6156864c855f4e5433387cf0f3a0abc18c900105cd11d637795c1063a0ce20aac8e306ae265c0aa896881fb4e5433387cf0f5e) (q (ReplayFast.packedGroup 6 0x44c0c283a910360d143ed8435001a119a09fc617043103f6039835516662d22057c42701fa046c1a1822d015e0bdc09f40fd840628fc0b5815d034103b601080b301d6008432580ed030603f49c98c7d045a57040a780fb19a21d043b8819f01860c749928bb2833f309454e8c06829f109c0c389350d8e053a07ec02101d603b40cc961d286a05cc07e419998fa57040ca80c3063a2ee45d98339108506566158bfb0cda2752076c0731b06424c07a821d01da05762138187126a1b1c116814f817604fe029826081eb2f142a68bb281db424c6c180f50a9a35ec6828da30caa03b4333947d095a367c3ea85810d2a560c98440f59be236cc68b841b1b1d03ae0108203025206f40b9920b01ea03ac07e40b38bf202ca07ec0fb01fa030c5dc8bc5174253545ec8655244103f661b8c2b189a53c460340fb977a030c61840f58252482c0758019078e1a3c33b80f50a8a30dc6d9821d0caa44da07ac7ed1862087489b40eba416080c09481bd28aa3b5c0c5845f0e662654028808681c718048ce40cb8f3a14e4a348f94818718041c1869280f313347188251146901ce3d68c3680ab314c90585cd02e900be33589d4804b133c305830d14d900860088025005e00946458021004a032c02a828d2c9a20bc12085a5065a0cec292912721c60af411e92870e2215841c0405584d2015404f924c80ab09a441792f30a521acc039403f899a5224276883a80430094010802f85e2322a010c0251916008415b802501962e5a010c02519160bc4017819d004a032c146824100421124040964d007e06acaae861100aa16541a1852b09ae2634331851327b50156292912722fa3d9c16080c300f100feb268863014214a401f83a920620e541cd8123068611a4145403f874a4bcc17588510ade11a40d99248804300bc06580250b72593402a802101d603d41d48395007e04f48fc81af01c500fe1d4839b072a198c01087e1093a149c05d9545080206f4a8b84c309624934427803f138d03d61028c9281d7032c01280590a5201ca071c15d0646550a039c0fb0962073c8ba40558686048c039402f84560bc40658025045600bcb268055026e03d407195ad07520e541cd80eb0c3202ec03f905d2a864d6c1a194890bca4ada075c935032e03ac1a187fd2add03ae295840109ae57fa071d64d01fa03ac03f80e308d6119c1db885081d7198c8d680eb067d03f61ce820901b609a207ac025026e055406580fd0a4a17e414b8faa80ab00bcb268025019608ac108805509661f3c3ce808507520e54649807f20ba550c2348343291216042f2952d0b3d02161d28663067e21448f3856e80ab00bc06580250456090414687e10a96008402c95ad07520e5402a80a7017a41740d789950822550c0a789eb032e41fc8bf91672252412c23f82c1007a01840e3922880ab0ea41cd83952b5a00943f0854b0042032c05d80550a52493420684f309e23bf444180f514ee1184999856b29d626ea02ac3a9072a56b4120832d0566550c21888b123461b4c2948e1700aa0ca202cc3a5067500be04280250b72009409f802f0cc60164068c2110b3a14542c095e4805f1f8401280cb027e08449ca802f2b5a12cc3e787d70fa21e743cb8515025e03d406a89eb0f9a12ba017c02f272a0844b0d833080e7145402cd199096500be34d91dd0c320784258852916f60c141484025819603440ca8073004a032c02c8203033a051c1468199033e14840d18081005d068e29084a707ca12c48a991750942091c1aa845d0a2d00be83e90a51ece0e8c01795672285067e01280cb00b201cc0cc93d51f0e0e5429083e5050e39048934199840604a409a93b080b303440658059032b01cc444882e80b3034401280cb033201cc4448521033e0bd41d18195141601643bc419fa14a16940a3828d056e449c3f5824f1dfa127c871419981a2032c0398175111224b40cf83a3032a1984010856f07ba1344a1385f7033205842b581e9067e20ac21684030449067e444892d0cc256d415b82b100fe068c1d4819f02c215ba0d1c661072a0e6c3f888d70515067e3fe833e832b08dcab4883a81a303440cf8073032a212c44486632b6a4f547c3839507360f9459a93c9056202ec9ba87fd051610ec2009556832b01cc0cf80d1004a0ab40ba888906760e541cd839d047220ac49a8409048a06540d1877b0ca6487437787cf0b3211f2122c2ad0bf209141aa8c450ca64fac37742458bf20ab45ab8653243a1bbc3e785ad15e108e619d8889056e0ac403f87f126ea464cad089350ffa0a2c35584011d61068e0ca8583243a1f3c3ce859f03460d5460183d31841068e58983d3165d067e06880250a4201cc0cf820304720bd4a48419f81a2032c2908073214a00940a382ad02ea4e5433387cf0faa1dbc3d382af05b6067c0ca81a306aa0914601832b184d0abe29090a5051a0ec415b87eb1dfa438c15e87468473009406893d51f0e0e5425383d9055e19320d1ca2315da2ce46578b2e833f4e5433387d50d2a1f3c3ce85f9047258ac311849905a223d430383c7033e586c8fb81a285a34e5433387cf0ede0ab45798a21166e2bac6578b2a84730f0c18b40d1a2b2009406881698406515409487eb02cd0346039802502ea222406882db02d22d7c1aa8c4c832b2c745a94169a72a199c3e787d50f3a) (ReplayFast.packedGroup 6 0x2bd41c98193016500ce2e9800d028e0904196835d0e461c44390875900ee00cc224856f028a03f4178961b2b6a0d0c3f08bed044e065c2e3852d1c2e10dc369857308da1254214917122364c1c8b640fd801a00cc0a28077002203f42e381190ad600ec7d7814b045a429a08cc4cf1c2e10dc4ca91b9182903f60a2866115ea103c472820700a6059a019c07700660bc4146800d028e0904196835d0e4a1a7439187110962057c07e85c71f4e448c3098ef726de437c7b182bd130903f617895b52c36051c120832d06ba1c9434e86610b1e0804221803b0abe15ac7d280bd00a64a9c77a403380ee12c4006815f006603ec07e85c7007615ac8bb40fb828e0904196835d0e3e492c2d2943315ea13fc01d856b21ba57d491c913d0e86440a019c00d02be12c4049814704820cb41ae87210d7613840088393045a06842e380fb1f4e42849be831b006604620d0c6612866163c57a8442833f456443687e3033313440fa41958c2212c42e3823522f2057e0af8def16c634aa0c1c4211262383a0b5cadb0aa237ca02bc56b00ad057632591cb2c2e0c74621415b8422546c0758c4882ab0f742844153899e21b404a414f8b0a087433b84cf26d2252421082ff04e651cc3d840959c2e4c2404a8e31132a0794438406786022acc02d80f10422019c5ed414b84220c740338b6a827f21b421c412386b23822083c7d3080a1f8a017caad005e09e2078c64b0f821e8480080eb1885030e548802d01e22b6c6f98bdb1aea0844532402380aa030c01140fd899a147c20985ef09f9030e32587c10f42015480080c317520f445cf40fb95223b5c1e3822d01160154078cadb189e2f6c2d78d7480ab192c02a9617179d030e10e8597182e241460240b3899e035203bc14704820034196812900ee0a3409a820305e258dc1ae81bd2b5a12c49ea8723072a0e6c38884d3017613dcaec83e12a8a0eec35e852f092a059c1919543056246d4ab0823522f244ac840815f019a0ba203bc011045a04a4468856f0ffa00340a38241065a0d7439086bb2416067403b856b00762484074943b0b8e429c1f68fae80ef04a410181bd03162482033c56b0076171c853821d189d015632580e32c2e310a017c33500ed008e69183d11acd00866f9854f1ae900360068021002210aa010c021001a008c2fc86011101008e011800d004200441168801064a05d2011c00d004202a494b84ff00d250d494b88d900ce5154008886f12661402006c011004200bc2438021001a00bc1ab8022805f00bc006802100aa05540598a49184a2954313814a80ab015461b802f00aa030c181800d0042309407d866b01e250cc2598c4d0f9e240c60340f1804231f40cf40c38186587402a802f004231f45fd866d033d030e02a802f00e50156017800d00420154059c0c319fd01561ab89f70a9a277a017c02f00aa003401080b3186e0084006802f00aa02cc523899b0c962954618862703de19ac15c87990e82572c31487930f3e27ac2cd83c70d2e3132059c35713ee33fc06185450aa2259a017c00d004233fc0598055001a00840788c31186e19ac2a2802f28660e5408984b3188a31341ef87d50daa0f0c24c8695053900be02a800d01e230c461b85450cd6266c010864b18fa00bc1e086ef0daa1f0426687510f7218a462287a1180e166c1e38c4d09ee4f5c256812302b610749a983e70c0a0b0a078c357018627bc2a289f6816700340108cff00aa003407880b3286612cc3e7879d0b7502ce02a802101e2303463e80b281e30e0c10e94812b8101de0718c4880ab0034645802100aa00345be8cff00ee266c61b8a55180e2fec3258625189901de1ab80c302a625c202ac00d004233fc006961d004231f402a80fd00f20a2411686c70892041c451889f17f630dc6248c0704e603c43dc8261189a1c1c8d184ad052642b431180771ea503c613985850a5a1e7439487af0b3a241c1e485dd0d4a087c10983c7084211ec76b9301084a05cc0db875b051e0da40788686820f0d5c10e89b514121614139868d211a1bec080806f2ad6098207ec055001a03d629480a080ab008402a822d02e903b6091961d0686113421f88da80ab5874006802118fa015467f80b381860fdc60c405592aa0d5c4fb854f13a500be63e819506ae030c4c9400d8022008402a80fd00aa003401782ad016500be010805501fa00ba065c21d01d502ce0108627027d015601080b3005e0904006814700420cb402a9393060e078cae080cb184a228c44f8b6d06b629545fd8419043e084c390866d079a1a0c08389da8197570406180ed063a28ec1628bb280ab00bc006802100aa50cc31393950cce1f3c3b780cb0dde03b423c802c81db030c23a8bb28197238c07a8a9f157208741e14055805e00340108307033100be0108055001a032c313893301da30ac0178c3081db008400680cb0c4e24cc076943301f6030c33584f481db003401080cb1266189c02a8cd101da27545dc40ed801a24cc06140cb80aa189c0658c37185629542a889d5032a5704623821101d9032e31380cb14762f145dc855113aa5704336866904222e545ea80ed812e05d2065c4cf01961f3c06186670caa2aac2a88db2801b03b4010800d01fb18042fc848706aa2b8a075c64b0375003607580ed0406008407e8183027e31f41ca9033286a))))) (q (q (q (ReplayFast.packedGroup 6 0x5962e38faa82b7004402690ed0122037e0d5815a812b03ec06f809482b758740ff83e302b504560068013022a059401081a38cc60044185822d08d2077a0d0c187018204ac2e680ed049209aa0b2c16515662a4421b80970d41059608a80f5029505866178dd5199e2eec2c186f482b312442b9414b8b8e14a4258815f22e9045633083410c8a04540a58155844e039e2c78405086a039a0a5c661068219146a48a9100f7052c03d882e8297163ca1988db087e089a08ac6610b1e0d04322874d002214a427884f3049604bc40981ad076a352443c85c5280218342b940fb859e037e718818b01bd039e1ee83c4819313141d9401f861e50ea009c0110026007cb24886f00970bc4b26401f801a004c4a9801300d250d400688e10cda012c4a38011113a17e400f404b802601a4a1a80a90022003444e892b129623dc0258201121a15341e98164803f0324495801f003a23dc8e087d3121a153454e40c9923219642fc85831256192c33682ff00ce249494b890d0a9a0552033c6590a8a0fca025c91912a624ac056809f003e192c47b84b9095a15944929297121a0f8c29083d300cd00b610e81148027004c016814b001a0324025961b2726171c30882350a4245f2025c011009503260a5867b002200340a4939301f603240738383180a30a449c8c4281cf2f3c5cf80e7176d052e008800d2866012e0a5801102920a3433c824102b20df444d8c35180a012c62541598cf2339c66a8cb311be012a0a5cc2306fa3312025c3d3009505260a48b6b06fe2fe20a4c38306fa2e4a09fc05b1b32308c5d88cc50b060c9a07ecc0519662e7c53f821d02221632073c3d301f900b60068013005a4e4c6e180e7027e052c6d2413f884e4e4c00890ed0122013410186c7126a02bc818861910c6046c191828a81cf00b400693931b8613ec0a38241065a0d7438f924b0d861a2c00980110c96169419d943b0712039c6d281070bf21f1c393813f180a32cc0b295af26520fec7ef92391fa210143fe413f8bf22a72092c1f30686045c202812481cf00448768091009a02bc047c0e7105d00b6006814704820cb41ae87230dce004c01681470a42171c06480fb1c7e023c0a4402d805a0034009866128661d346e180251b4a04fc0a5c107029317e454e8d2e827f024402682030102141c0e1402d801a051c120832d06ba1c8c373801300220584064814b0a42016c2e38e3f01f600b409f8d15127236c207dc5c7029203ea016c05b02b22a74695802d1a11052e0a3808f8aaa153404785210b8e0244101907c819314842e38da11af2340c6cc80c902950586009800d028e0904196835d0e461b9c008864b2866148402d8da502c2370c3a087711a5e4f041e98c2902cb370c0454161828e1554048854d040630d45e1808f043a1734828402589620f94290802482b3192c6918bcf1d1a0f4c300811e81fb160c25f937b23e61dcc3ba80fd189d00b62a6802d0bf212fc32c8159180d010602081da82b72314225835f23ed05662c181d882ab12fca248842829714846c68d031af236641f784ad13c245948c59174829343ac6d0413f9a2630cc6d78bc1043a2ada07ec7a101f9047e111862d0c5e1b7c2d04107801a384207ec64b0b36167c33783150dc103ee7028d2b0a4237048a980c987de36a48b2408b8c96144418e822280ef04b418e86c480831e340204067895a453a025c67b095a1b2c4818e930ea21e4c3dc95d1083e15fc311803701920734a4c40338c961f043a087a10ee2012c47a80328097312c9fc8da0806736649fc8c42805735d41eb8da4804b05b40af914e802700cc006814704820cb41ae87250d3a1c7c92580770026012c012819f0c2208d42e3892d02c613bc0b08f0322aa4204015935e804b0bc4ada811f02021984a198107004a0bcc559806702c61972033c391066a004406180579b9e33aa025c04b032a0bc4ada811f04820cb42d286612866041c43084430962057c0ac404b85e256d43f1961b01c213fc01d856b009612c40af80538b8e45da025c28d028e09042d286610abe12c40af80531dea437424f9120802700cc006814704820cb41ae87210eb201dc02580570026184411a9159089204042e380670a5a29cc176916908ee19c48b84013823e50cc083802510c22acc19d839b00261984a82805b020200bc04580c302c616da061c01102b60982045d485011500be00883c7005d022e32385c521f6332c232405780ee00cc025800d032a047c3309433020e218457a844300ad012e0198077001a022c02d81010c96012c8ac813f00cf004431380668097047ca19810702aa00946e1801303fe012c559803b0f8e089c2108781097a14c46ef408b80ee00cc045800d01f62a4402d80110186008c5be81e281f7041c0d080578962057c07d4033806600340a38241065a0d74392869d0e3e492c361807700ae0bc407e814b0b8e184411a8fb1225624b43098f03201e05940a4908081fb56d4120832d0962057c0ca85a50cc250cc100874d032603f40acc56b0076437489082bd047903f62678159135d015e00680330722051c120832d06ba1c843ac8077002203f4224856f028a54140a585c70c2208d4206916900ae14b476b8477078e395c227839f00a9052e33080518e9a014207ec03300ee00340af84b1032a1984a1980fb0e9a) (ReplayFast.packedGroup 6 0x385c0f29653067d00160178011002604dc0288085001a043400280678a56057c2588fa2800b0c04008810d0cc650e409b800500c2163c2958f7f2912019c05082f12b5a0b9a050c64b00b61d0428891fd07a603f2030c011021a04dc02a400586020044086813709f6174c12091dd014216942c7852b27b63e8c7c4948900c20a3428287bf25e60d0c7c68e6107561014155800502723e72030c6632872163ca4493ab1ef201847c491dd27b63e8c2d281eb00220904325805b0e8247f403f880903a611cc19d832d073a0e841048f8f017a4d12050d1dd0d3600440868663287204dc30c935b0142198c428839d041241741a187fd09b203fa050c301012f192c02d87dd0eea0584992813e80ab14ac0b24051801a00bc0128013005e0154028807b8022037a02ac00d002600bc2928011021a04dc02c8f7f00ce2aa4713808500aa05c4421406793ba36340f78aa080ab004c017800d0a4a0044086813700b23dfc5548e2700a2021402a899500ce0e741d184a30da63e3c7d68fa30c3a041a033c3a905e2016c4218da480ab385c31e86410c8a1b3c19f4051805e004c2928085001a192c028856b0076015483d8187060200440d5805b0fba1dd43c48da50a66049c0ab89ec80ab01440f5803b0602192c02a8171012d01560f5827f00b6025a028c525002204dc086856b00763ea2017c085001a01540179033286609b411a82d51c1d00fe14c856e805f01540428013001a0144017803f002200bc2ca8e0f155a0f1c060403f802600440068391066a192c11a87410f3e019c26788cd03064da2017c02f00f619841c88335014200fc1cd943b2b420c3c09240c1825e4d0201fc0112ad200fa03dc5290cb900be0ca8391066a01ec01780a180220bc42828211105e0974a8d80c31892281c0858ad2805f01ec01784cd002213dc00f812e80f7061c008845514f205640ca4051801a01541c88335010a004c008864b0e821e7c03d8051039a019c2ca80a12a8a0cea050c5c723f6493405082f104d1019e6f98e0f189e38446e28ddf1c124c7418a806680a303d408a80510cea218a03dc055001a01ec0ca40a197b6383c70882951c1101ee57a8055001a0cd404283910c961d043cf801300f6061c0af80a105e21414417821104ba546c0618deb140e055c84b40a18cc20cec1a095a1061e08fc1d281bf022e477c043407b872201ec0d9815b0a0a0844a8d85a31ada0f44693407b8142047419d4055810a004c006807b01822df402a4097901237ca03fcc35178608746ed4055812e048419d83a301a2015406d85c71926477c0d7807f26b60e3c9e5834280ab004402d805501b64d042e3810101e20844135870704a9036e01d8df315b6283c4648e1081a319843a683410c8a1acc073834280ab016c02a4097812e10dc0708a69119a568440840c195ea030403d80d10fce50d2068c0c100f60214009800d01a2036c09080e502e2192c3a0879f0022171c4ec821101e24004507826f1bca337c6918625159903960b881210295036e0c384cd01b61414203882e81b7163c33180ed11b64e0c28d8eb081a30034009808500f603040c3812101b6198c0b880110c961d04011879f01a1036e2668663069a03940b883a90412036c130821123ce22cc27b4055878e0152060c07b002603040c5818f2869062e05b818b01c206842058a128183004c03d818b010a003432580c1072a370c0d0866302e21d043cf81a301a300442e380d113b1068e0b8814b8022008a060c01300f6062c008800d0296030409583a90412036c0d1830d0dda171c116826a83470384286414b8316052a0d0c5290609062e267943301c2089a03dc0850026003403d833b072a0e6c1ce818b074a06840d180f4834319842c7874d0682066c32287fd0cfe06f40f9829b08d2100c0dc418b801a004c042833b073a01ec0c5800d06020d3a0c5c6610b1e1d342588187022e15c424693830922125a0c3c56b007612c40af852922e503b62c788db0a36069a072c58f05ee04ac47294f680f7133c03d8095044e15bc073836280f70cec1cd961d1b86192c0b887c70e4e01ec0a580c10b864c7c072813d03160c8a072d61d01da03947a5820f034101ee1ce83892c3a133c330834105f601ec059817306ce33aa042c00d010a05320acd43b06de0cea0a7c187126a056405d839b029d056600891fb040a01f40c584a4829f1b1c49a83a92ad2081425c814f260206d4233414f886620420a6c2431b490286ad086610b8a43ec0ac80a0823b57b424a848f0143464c29d4085801a0214a434051822a028400885cd04ca014208ac01105de0284028c4cd00a2130c380883b080a0f149ec941880a3198c0284085822a06ec0098011001a073416b81cf029a0bc428c882f0b2a04741ca943507520774042826a829b198c0068d4d073e50e4144822d071a252410e814f04e63e0c0a68fc4839f14a42df899503c249340e841cdac3a03d433186c7039a020443196350ffa0cf20e6c6c72c3a06740088241051208b40e38611046a171c895826b2152443c15d870724aa3da20e3c6c70cc6587413080a10e0e46fc92681bf038602940c58701024906ee0068020836713e47da83b51041056e008822d119e06540ad8261249a417c161415b830e0bdc17783a302561d3cab48574822b004c006811502b5)) (q (ReplayFast.packedGroup 6 0x183c3e7403b800a016401d80610cc21d345308af52866019c27280b31f8e064c490849a80cf0eb44908d4280c336dc2a885451bee518c6e98ac9008237f404a84cf14c100eea058db7007650cc5b3809b179a17f4030403b9b6e171c01d8bcd0a4217f41c18e3f00c32754701403b895a2f342fe8383007637dc2e383ef1c06275404d8e39061a0bb202cc00500a1015e25d8d5e80a327fc1ab8e028097122c249403b9b6e15946e9401f8cd6374a006cac9187e04446ca400580220034002801f04562274435821b11ee24ac056809f12a6174425c84ad214100c626281f8804746f43c88f50803f0034627801f004606741468051028e0014006820300c2012c02b830d272650d481983952c3658740c4856b27aa0e44026803b05b60a9c15481c30202206c018821b06322d7402c8b468063426485390531e9217240e5861b0cc200c493d909c80b3192c7b780eb093212ac10d898d1645015e006817f00a2007c011804b04060014006805721da013403480812062086c08080670a9a33546ed868d0e3216143d080591bd5019e66280670d1a1c642c287a11b3a01662d183c71189015e028801f0046012c00680610406001402b8b5d19ce086c1be91cb01d64fdc0584057801a014402b837d19d5015e00680050406018402b821b239603ac080903102d9015e3258b3116120df4307867d01161ee438e83c707ae2c8c36c88fd2061012eb1b8129000a00342e8815f096256547d3831d214100d68c884d2804700340bf8b7d001a008c048801f006a192c02b87410ee21f043d0804b157e2a8429b8a7e809700340488057000a2d8410d80eb02223692011c00d003e00d4028817f02d6008a01acdc32c365412011c00d00464f8432580eb025a472c0808633078e2b6c5be84131dae00ec67585cb1bbd008e002800d04362d8200fc01f001a313a00fc02300a2012c00f800d00c200146ec805b028e0cb402c814d006901a65a3854d166101866e1961d060100d68b5819d0c9603ac3e0812d239600d436485870b12160c0308e110f721bf416f869f0c460a9406280750d4e060412b406186ba21944348b310e4204243414059801a2f6a025c02300a200340348091000a37640a3832d00964e4c819806104da0162034d37d291901666ec805b00b22f6a030c6311b8a36942e08ada80b3192c07587c1277e1b2434f8a2502222cc2025c0911bb2016c32581491b8603ac02c951b0f8204b4364858100ba4efc34f804b276a08a2025c0910f821a54364869f05be012a02ecbb1022228e2011c00d0046313a016c5d12129008e5be800500a205a4011800d029200140288147065a01645ed8dd9005a052402d822f0ba20172016c949073e00b415082df15ad008e002805102d200340a48005045e01445ed80231bb2174402d805d15662a4426781550231017671780cb01c604041e38ed7082615ac01d90a6804717245ed8dd9045e052402d805d0202008c5598a91028a0462011ce2f0292016c32580e30f82008c1e387a1058e158c281405d9c5e3e140758ab3152245640a940599bb2016c1ae886510d22d1c5728b09144a1c84336855101c603ac0968035020a161c2c4868280a301440068c4f001a0d4c5074051800a00345b0404b84da54ec3104033859a420a017d1a50c662352009c25909610016006800500d2004ca1a88e11256012c008889d103a24f444289530c020df433687ef00ba192c079890d252e24942a280e30c1e03ac09680350f26040c0ab85870b121b6c9eb83da800b00440068c4f000a00341be833b072a33aa00fc00d296900160288005005e0214009800d00b20bc424e83912a0a00cca1980610422007c6d2864b0e821e7c46581010022047c14f83c700ee587c08789d080ef020436e952700fe070405c86d0803f0844325874123fa004400f80670c961d048fe87dd0eea0044288932527ba0f1cb0f807f185d019e611858d198901861788f8700a900ce002800d00a25414042864b07221d043cf805905e200bc0098011006601841e38011020201ec500807700fe019c058407f8102549c52f81c080f7308c6d096191b3101866d2801100660f5c07882111f0e35d202cc051000a00bc04280130022003402c8da5141e043c627405982263394a5b864b0e8247f43ee8775002201fc02c93a900c1007e008801f0265018602a84eb264a0f4c687814f1a1101666118cc5075e2ec2028c02f0022004c09b800d021a014414682f100c214ac2d28241065a3e247c782bd047a4a1c388856100b23dfa028c005005e0214009800d00a250cc008852b066a043409b80a104520a247c64051801a004c0304005805e004c006800500a201ec02a4051805e004c006805100a9019eb0c961e80ab14ac0b683e502be12c48a74051800a02140178051001a004c00881ab00b6019c02a8da500ef28042c1830102ba138c03b8c4e80cf50cc2c781ff0a5621441ce8523033647ec4728615001e1fc202ac085005e0144002800d0022004c0d58301012e198c1698055002204ca002c051005e004c008800d026e001408680c1017a019c1ce961b09aa198c7189653068102f6060961b05e2004408684d5026e198c05e83a923ba49b4295815f1f450306008810d026e0304a1980548183004408684d5026e198c0338e17017a1d0c38540bd9c62) (q (ReplayFast.packedGroup 6 0x15ec3c9876f09d6308c00d8bb0803f30d45e1801b8632007a005c8090a223632000c00104be075400591b7028e067485290e30036097c1d19142803745d40e5808e80170044178806903aa000412f800b08da46dc0a3819d02c60e8c19d80391a6e0054067809100b212b484d9087117a0b24841401587d60a8a005c20303aa097c40091b705e2004409581e703ca2bd40de8163099645d402c90a480070bbc17b81d5004e0bc400a4001874601a40ea8147033a090400d846d092212540058037018e00cc0e581f10dfe1b9c3718001000600a4930873f059a0fa403d90088067002c01b801b092a1244101806903aa009c0a3819d046604c40b381290a4213ec03f81c91fce105c7f1400b80361254248846d04060bbc03481d5004e0bc40a3819d02ce05bcb0181290a4213ec0058ef91dda3b640418065059a06dc62a90828017580c0678033039248bc37386e324c205040a1800b0e7e00ec199823280770b2c1668eb6806739d473f8e6f00ca00ca00dc20305de0bdc03481d5004e051c0ce82f1048207ec41b80a9038a0794021816f2c06148427d801b00be01fc04180cf245e1b8c03c8e75007639ba03cc6e724c2050c03c83331d11020e76c8e771d1e1a040bd8ec706c20a1203fc2410dfe031c001802903e21b9c37192610f9201ec7f3803b1ffd01ee20b8fcb04b63fea02fc23300be1bfc063800303e21b9c03d9261082e0fa47fe407ba01201e4822405f9df239fc03d8e968037080c17782f7106e05bc0fd852109f6075401382f103ca06f408d80a9008607140a3819d04824094abc85a510c2236c40d83ab0b9a006c03f808500be020c739407f81163aca02fc471245e49441ff401b8dfe031c001802903e2006c37392a90e923f3c7e592d11f990056248883703f6079404e8015010d010e013820305e20bdc248812b03ca05bc04e932304ed009e101814705e20bdc120806d091a04ac0f381e5013a001c7bb807f008605bc03480432c1a0b6401382531246017a03fc20300da123409581e503ce06f404e8f7705e200440a38241000a01fc12f91b702c6025489d90db200a4104046909e812b4294265805997ca0244256805918c902466538045193901fe0ce820300da123409581c503ce079404e8f77028e090403f808b010639bc7358e67011f1e54921922e8107023c7408e891d0a48bc04186e6811f01e49178e9d011a3a6a045cebf1db239dc0468e8e80ff080c036848d02560bc40f381e5013a3ddc0a3807f1d66096c77b407f833a021412d807e810b3abc7568e691d060fc474c407f8b9a099a03dd22f00f31b943a286e724c203bc397817d09f601de296856a80bb01745b54075840a02ea031c20300c501a600288f080cf079c3f8405997be08745b8405787ba0f14202948a80a320141bb40418b0a463c3c2879f271d00d632783850f8100b63038364803f0e0c327867d0e3a0c8417d8375075209b4446400da8e61caa002c00d000a2512006c011001900662ac85d6801b003400289411c05003602b80050032014400f920b001a4e4c7008c3f14a236546b08d1d19ba0df42a9401f801a015c0ba8211000a2a2402880192726219c04d85b3006a17ec5288cd91a32364456282ff017e1a62006c01900a200b4006808105e24e4c00f400d800a380400280570032014462988f92726026c2d980350be237f400c805118a6001447c805700b200149c98c3f1b2a347466e8ac9001a0104315865309ce37dc3b6833b02b2464c39383891c6256bc0bc8dd2808348848e98559097a130470b8dd2806b1bbc6ca8ac9001a0b1200fc20327aa218c04784c92a86135407d40198032019c00284b1004a148400f86550cce34743e7876f1b2a1afc6b0401f87ca36b46bb8d07253a34f200cc0051c02019c0168051003204a409a800505e2080c9ea920d072a00d42f095d907c2204caa283bb0d7a1ccc2518323008219842e24019800a38040028db700a200b417895b500ce006433094330e9a064c059806880330bc4120937b000a2a2400c801f1ac229446f18e031bee24fc4a18ac903da1d7a00cd5b5000a02cc020961b1f8e03841f0801880cf0144016806701020bc410184b527a9019e0168051000a0bc4ada806700ea50cc03494330cc21d340c9919301a901d647c8e031b6e00346ca93952b39019e016805100ce01d433094330e9a182c034c0051c06378c6db865500d101d60028e010083378c6db8df71a3a01046fe406785e256d4b0d80670cc21d3417940678fc200140cf856f06862fb40cb8e170ab238047018de3159234749ca95aa80a300140284061aba657bc033402d800a3474016806080a3014461f40698cce1f3c3c18db715923374ad88dd280cf36a42314061800a3802024c58b0e6900ee1668688805b00ec0168355000a30fa016cdf30076001425682410ba208bc5e5821705be4284024802c807700ec02cc0051bc500ee002803b16a1015e0028e028077001461f8005007601842a285510a9a153c02c8af500ae08040344057800a015c033835712d627a44eb822d038d016601d800500b24564034cd7f015e23e2033c0051ba2364c56380790399018601d940b095a0014030943316ce026c213937506760a14ad082fb07122f3466e85fd22ae23fca9d8dfc80c300149c98e03179a37dc66e921d0bfa) (ReplayFast.packedGroup 6 0x7e00f806d013e02a405580ad106e02da00fc013022600ac00f816f016e05dc24a83f48057505c1bd83790c86589a00fc0130226007c01181bf037a206c3fd834306f6039c0ae86d700ce26540bb803901a6179407b850b03a1008e0fe8074803f057c0b681768027008c00f8013024a00dc09e802b005a02d4012402d806e04f40bb808504f612340df8805281a0de2015c15b02ce0212011c01f00260434062810f0042041c067864b0cd6008c0788585084650d4082801101da0bf4016804d020600ac26087b500f21d8c3cf8771063e4dfa016c18b0212023c0644023803e00b4140809b06f1007e0168185003e0a048fc803c803f05840b98013021a043c08380cf01e2007c02680bc803f0434081802b0081004e0838125010204fc08780110172004c0b9801f0386008c026815125fe0422011c0f10086037a00fc125027e004c0c48173017200b408381eb040a0e9c431802306e60254084865f0fe9004e04080110a8e070401b813d013a080c1d2801f14620ddc009831101c204ca016c02d02c2051c0868081027e151c0e08011025e184410183a500c258cc1bb4147805a05840a080cf0892043c062814701e204bc0b4820b08420634015402d805a03c40a3c0cf027e04342ff8141024a043c06281470f721e7486482110569051e14081470c3e18143d9413f8502020443183a302a900b60a080cf0ba605f4086810f025e1844008802d01da1dcc030810300861c0c01c406182820134030813f029905f62118168817b02f408441698ba6033c0a08583021e031409785da82cf059c0b48836818b031408740b782c205f2025c0b7014e02b40254195868e046a0c9c0ed022203f2068c08f01a203fc3488191898a04220c7c17302ed063605a81768317041c2ad8108824315142a48120830f02d406d418382e205f2020c4c1008101a61ea8068830314b426f417f8a5a15c2042c53d010905f629f808482ef15040424175885e02120b8c437010905be21e808482db10fc042416b886602120b4c5670109059e2b4808482cb06440424161831a02120afc4db0109057626e808482b71354042409b90b6026a0acc593033100f642d803c82af197c15f405789a2015a0aad4c90361054e90d846e82a312b4034400d8b0a08741b582ff0019053e25881391c7905362e391688297041c2a880fc829313c427b816304c103fe17f82fd01fd051e18883ca8287020c08d40bd81e201a41e881f7010a133c0c680bc819f033c7014043819e010a068c0cf01a1030e06780c2811f033c047405d819e01720a0c0cf1c11048e06781228057033c0154021819e0082012c0cf004901560678054827f033c1ac4139819e057a09bc0cf02d904d6067815080b7033c02d4131819e370a097c0cf046904b606784568257033ca824127819e0e42092c0cf12b104860678d54823f033c55f411d819e308a08dc0cf16c104660678bb0822f033c5eb4115819e2f0a087c0cf1c2104360678d748217033c6754109819e3712083c0cf1be504160678caa8207033c6d240ff819e317a07ec0cf15b503ee0678bb681eb033c57240f3802258dc01d40f1819e383a077c0cf17b503b60678c4e81d71004216955681cf4ee404240b5899e0212052c58f2c8e029405a82830c2903962b68084819f001406740e39dae0212070c3dd0905037e0c4813281b714ec04240c7a6d6021205cc081010a031c0c68037027a151c05d83a5085e1ce2021ce030086369405c81010222501456d40b98be619a400d8da51be6036c3d187a10eea4c9427393a9010a12f46e28935006a2b6c04080c701721e2a06dcda5122201a206ac23100d1034661b8a5317f256c461440cf819e0934a2940cf849a18ea065c3d100d1031e0fe93f0818b12a403440c3870600445774027804e2682060c3d300d102fe09485ce8137026c2c78e18817b29e4a4540b9831a00dc09e883681670f3c034408b81164022058c0450071020e0088082815f06943964083800a020c1a383551955020e1208083189d02166ef801118620014a5240398072021450740a188621aa42f3409b8502195a048c09108c501160228147007101ae035806d015602b43f94097876a0f82026c011241600ee01d804d141d025604080131cb102460368370811f17646e2401d803a5762046c4c52571022e7ea85a71fed007600e892d25f102161a58011133501fe325807e81070014324407b8aae01ea03cc54900f1017e329805e801f1834007407f8be61dfa03dc60302ed01e62fa951e80e7193c1c185fd0fb901962c2833680bf19646e24059835a0d0a026c039008b0d241a880438022313a01ec8e52b4d00ee002844480730044002803928262f9a01cc039000a0d5c6554039800a26b201bc27d072e0de2001c653000500ce493856a805314b4223401b800a00440a680730696006a013c0050089007e13d855d289d006e644854d1931005e01e8065002d002e1d2881a8007196c65540018036097c013800105de0bdc101806903aa15641788011000a200400182e5078e0e8c00f802924161d3c0b38101023600cc24a8fe1050a002c022832e80670b0c2e34029947e04a4290401fa0de3a9c20b90768037080c03481d50002000c20a8eab20fa46dc0b183a320b641547e08f810c6a418a005d3bd00b60134180800b003e)))) (q (q (ReplayFast.packedGroup 6 0xba00fc0110002189c0a58003000e007402d80cf003e041c076810f01de08740a8943122d603c43c9800f0af2062c00a401f8002006e067814b002203b408680ef018a03f410e80710196230200bc18b0061000e00180b080270e1402240038006004c0978001029603c4334814302820044067940b024e005c07682f10f5600d40224017829619a4313951b004e0a5401188fe8007050c0098011000e1844097801b0892033ca0581270b8e00140018063025203b47d8831d0b9a42a2001c12f000e00740a0805f01e2162c334814b27da000c3ee87990f8e0be4498951b0f121ea40348421041a03442d48017016a03a4026401b802604bc30884b10272171c8bc4015803a02d40b88033003d004e002800700360074009840d0b8e001c00e8015031601dc0204015800e007405a805702e2041400f8033092a17ac35180148083048c8b3401f82e2061a00dc1390962001c00e8013081a171c09191608027001c00e8593002605642f384e9000e007424484950272171c0c3818b22ed004e0038013003a10d40b68077031604e40294013886a12c2003c007003e042c0098385008a006a009c0130296193c02880470cfa1c740218005005a006c0098313008200ba021c0130296193c02880470e821dc4009831300824c94081402f8642084401b401b808e00bc009814b0c9e0c4c0288627022a010c7ac801a808f00bc07781030c6218bc33586730026052c1898041006e08443bb402f808e040c00980fd00920a3402183830026052c327810f022200bc03986ad0eea47f49ee402f8c620c8438d8775005e041a024c01f021500ee02480ee805f004c189804a803f033c009814b06fa19b4028802f0205006e0098313023201749d480fa8027007c009810b0286007c189801b000a018c01d401b8c9e007c08780130262050c1be801b00a2033c3e3872705e20904146805500c204dc1f2813909623dbc1018215155a419c066928508a20ea200fc313003e000402c80618262033c00d80510c9e1f043d085a30182040a02cc001019e087408c81310626007c028801b005f0304017405782e2060c0bb86410611014608785f9019d013e0a88106809b143c0bb401982961f743cb86db02961f743b38101016a13dc1e38139116a114c0d48421023e006406d4045802603f201bd1d101da0114002828105620bc401b404581da0014022404b8212040c02093a8808b04141a48039019e004c0a580fd021e03c42f8812b006a1e842c2808302360bc49c783c70182040c05a814880870004087800502960114003864f0626189c07785fd0e8247f4021810505fa01261908047843a033a022c043000e03bc083866901e218bc337866b0626189c0a5801d020603f40a884e7107e1dcc2ac876501ca0434059807a8087001c00e83130083064c081402d85fa0412012c0f10256019200ec0b1058e00740128041028a0f1c08082f1002203b428f804d02960844067964d125a04d42d187a50e3a00b4a4991ca80830074008822a804b0044116801d8162147c012849902720b1c00e84b700b10096008802500762254629402589620094008803b096e314a012c025016100b6076802b870a03f2012c0250a3e00ac0ab85c6804b133485080b12416147c16386f90296025c1e38637019e05042c18e3d0276235418c80ec803f31f40008626801712f405a855b0a8a07e2001c14101e204bc0244001800e004c189822d004a000c00f80070706002c0c580cf0c0200040b980470206061403b8013005a087408990a70b8e1ba400780a500fa02fc29490a2807b011401e4025800a0414003800b00260d24012803d91a200e2005c0110076482c0054037832a0412015c4cd2749008e08a8151022d002e0058000803f004c077400b820e06240b9800700224ef400d80130226000c335802d00b603bc087810300e60e0c2608789008a14d401c8421040611342f6903d07520b6c0a88f6e800f0044076400382c2007a000d4350026044c00f866b005a00040538007001606f4463800f0282000c0118377074600ac05881290dae206400d844d01d6171c1e380cf0b9a016c131901705f2030c07a402b8026044c007802d0cca010c226834308b20ee40504023801e05043358013005a191417d863f0c861fec02580a106120f1c1ee80cf00b6160c28e812d0ba9002e10180b0800f029c0098113086210ec00588c68003004c089802b003e00b40ce8023037e06f4080800108423ddc00380a300fa035c069817f0242024c22083bd006e0dec2f1803d03161e1c11d803911a248449de812d023204741c181f8807b0d8427d804f0282011409c808b02f6075c747902d258a407a01bc013005a044c0158023037e00047bb800701a6007c03e8441077a028c0bf8421037a040499c818b0f0e08ec01c88d10205001e003808700a20c440484001802600b4089802b004606f40df801f006e05fc051808907323d5404385e910360c442748057026602bc00083a8806f004c089802b005a008c0de81bf003e00dc06c80d701a600f402087e108b603e40c083b9077e148406a40418026044c01587f306da00b402080438dae02c2020c459089a13a42f385b121a209a408d403d802600b4089802b004606fc01b80d7075100de009802d022600ac01180bb100a07a2016c06b0225) (ReplayFast.packedGroup 4 0x1c005800f801e0052005c01101da193c00081310f8e1e3c33e87310e82001407f8007016a03c42c294730422086c08d82f1056209b42ef810b0842063c3604001800a000c0088007003a00040a5801f01da002c44a8017002600640118037030e08444ca91b908c6033c09383c70049008e09580f1000e193c000814b003a023c06781270b0a00b40c8919a8033001c0018001003e002c44a8017002604ac00880ed051a052c1b0801d084243ec00c83ab09a206b401f856f02d6058c0c5960301e2193c067812700461f1c0fc82210f1e09d200cc421000e000c000801f0016225400b8013025603c400880ed0296007400c81750316009c06793b304da1212013c0070002052c10887e1004703c43278007019e049c2c2874128f207e200cc007112a1fec00e80290b56031c0b28342802f163c140815301ba1fea005c01101da00040158023003e000c2c780990842001c000801101da193c0a5801d021e294408480170022007c0768005000e0074327802300d6000c2c780992b4e043c528810505fa041c2108109001604340b680190ff63cdc0a740238022007c076800501e204ac6fc80230027004400f801301d9008e327800102961f1c3c08007003a0424083810f021a00b400c818b0fbd0066000814b0c9e19f438e80070032)) (q (ReplayFast.packedGroup 3 0x1c00794b70262193c33e871d01c6040401d400d8012002c00d40098016001c01e8013000e0004008800b18fa0014001800f01e203b40878007016a0074a4580cf089219dc1e3819d009e001c00e808f01fe01fc2c2938f0f361c9c08484c70f3a1ee43c780b50c46187c077810502160b8416e860904e2003444c838b0011004e00380b5003a522c1e380010022002c63e80030026033c556800f01e1004e003803d0017000400880ed0026002c1be810a8027052c01080f3000d002e0018007001604d400781268017033c00880ed0c9e0004098800b021a04e4065810f116a4734041806f04224ff408d400b8006) (q (ReplayFast.packedGroup 1 0x54497f808d02e605e401c89a301f90006000810a8007000400280030022001c0058c7d0012052c006800f01e203b407f8013078e2ab406740138296) (ReplayFast.packedGroup 0 0xe00740848001000e0074001818b000a041c08781050a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34139 : (runProg 6 (evenMask 217) (s34139,get4 s34139 0) p34139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h63 h64 h66 h75 h81 h83 h94 h96 h100 h114 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s34139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R (R Z7279 u44 44) u75 75),(R u1 Z4 1)⟩,⟨Z795,(R Z4896 u124 124),Z795,Z795⟩,⟨Z1802,(R Z5358 u100 100),Z1802,Z1802⟩,⟨(R u62 Z2790 62),(R (R (R (R Z5861 u63 63) u114 114) u120 120) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,(R Z4244 u120 120),(R Z7488 u52 52),Z293⟩,⟨Z1058,(R (R (R Z5001 u63 63) u100 100) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R Z5467 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R Z4550 u63 63) u127 127),Z7677,Z440⟩,⟨(R u57 Z1248 57),Z5104,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R (R Z5669 u100 100) u120 120),Z2209,Z2209⟩,⟨Z3519,(R Z6881 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z4766 u124 124),Z625,Z625⟩,⟨(R u62 Z1510 62),(R Z5220 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,(R Z5766 u124 124),Z2507,Z2507⟩,⟨Z3733,(R Z7080 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4046 u63 63) u127 127),(R (R Z7328 u44 44) u83 83),(R u65 Z32 65)⟩,⟨Z884,Z4916,Z884,Z884⟩,⟨Z1871,(R Z5379 u120 120),Z1871,Z1871⟩,⟨(R (R Z2900 u52 52) u64 64),Z6047,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4310 u63 63) u127 127),(R Z7559 u52 52),(R u71 Z319 71)⟩,⟨Z1098,(R Z5019 u124 124),Z1098,Z1098⟩,⟨Z2035,(R (R (R Z5498 u63 63) u114 114) u127 127),Z2035,Z2035⟩,⟨Z3359,Z6786,Z3359,Z3359⟩⟩,⟨⟨Z472,(R Z4628 u114 114),Z7724,Z472⟩,⟨Z1313,(R Z5145 u120 120),Z1313,Z1313⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5699 u100 100) u120 120),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3582,(R Z6899 u52 52),Z3582,Z3582⟩⟩,⟨⟨Z654,Z4803,Z654,Z654⟩,⟨(R u96 Z1640 96),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,(R (R Z5786 u120 120) u124 124),Z2585,Z2585⟩,⟨Z3780,Z7158,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4117 u63 63) u127 127),(R Z7388 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,Z4941,Z970,Z970⟩,⟨Z1919,(R Z5409 u120 120),Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4348 u114 114),(R Z7605 u83 83),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5541 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3418,(R (R Z6814 u44 44) u83 83),Z3418,Z3418⟩⟩,⟨⟨Z515,(R (R (R Z4690 u63 63) u114 114) u127 127),Z7790,Z515⟩,⟨(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R Z5172 u112 112) u114 114),(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5725 u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3627,Z6941,Z3627,Z3627⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4845 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5293 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u83 83),(R (R Z5814 u120 120) u124 124),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3833,(R (R Z7200 u52 52) u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4178 u120 120),Z7455,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1017 u83 83) u92 92),(R Z4959 u112 112),(R (R Z1017 u83 83) u92 92),(R (R Z1017 u83 83) u92 92)⟩,⟨Z1963,(R (R Z5430 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u121 Z3059 121),(R Z6744 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4416 u124 124),(R (R Z7627 u44 44) u83 83),(R u71 Z368 71)⟩,⟨Z1198,Z5064,Z1198,Z1198⟩,⟨Z2136,(R (R Z5580 u63 63) u127 127),Z2136,Z2136⟩,⟨Z3467,Z6857,Z3467,Z3467⟩⟩,⟨⟨Z585,(R Z4739 u100 100),(R Z7825 u52 52),Z585⟩,⟨Z1447,(R (R (R Z5192 u63 63) u124 124) u127 127),Z1447,Z1447⟩,⟨Z2412,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2412,Z2412⟩,⟨Z3672,(R Z7023 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z740 71),(R Z4870 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z5318,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2758,(R (R (R Z5841 u112 112) u114 114) u124 124),Z2758,Z2758⟩,⟨Z3875,(R Z7242 u75 75),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R Z7286 u75 75),(R u1 Z11 1)⟩,⟨(R Z806 u112 112),(R (R Z4900 u63 63) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1813 u100 100),Z5363,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2828,(R (R (R Z5868 u63 63) u124 124) u127 127),Z2828,Z2828⟩⟩,⟨⟨Z297,(R (R Z4252 u63 63) u127 127),Z7506,Z297⟩,⟨(R Z1074 u81 81),(R Z5006 u114 114),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u71 Z2013 71),(R (R Z5472 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z6770,Z3323,Z3323⟩⟩,⟨⟨Z450,(R Z4578 u120 120),(R (R Z7683 u44 44) u52 52),Z450⟩,⟨(R u121 Z1268 121),(R Z5113 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z5678 u100 100) u124 124),Z2220,Z2220⟩,⟨Z3531,Z6886,Z3531,Z3531⟩⟩,⟨⟨Z631,Z4774,Z631,Z631⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z5770 u112 112),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3739,(R (R Z7103 u44 44) u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R Z7341 u52 52),(R u1 Z38 1)⟩,⟨(R (R (R Z913 u66 66) u81 81) u114 114),Z4921,(R (R (R Z913 u66 66) u81 81) u114 114),(R (R (R Z913 u66 66) u81 81) u114 114)⟩,⟨Z1895,(R Z5388 u124 124),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6245,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4322 u100 100),(R Z7566 u52 52),(R u71 Z324 71)⟩,⟨Z1105,(R Z5027 u124 124),Z1105,Z1105⟩,⟨Z2042,(R (R (R Z5507 u63 63) u120 120) u127 127),Z2042,Z2042⟩,⟨Z3376,Z6790,Z3376,Z3376⟩⟩,⟨⟨Z479,(R (R Z4648 u63 63) u127 127),(R Z7730 u52 52),Z479⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5151 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z5704 u63 63) u100 100) u127 127),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3591,(R Z6906 u75 75),Z3591,Z3591⟩⟩,⟨⟨Z663,(R Z4810 u120 120),Z663,Z663⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5266 u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2634 u52 52),(R Z5794 u124 124),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3786,(R Z7167 u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z162,Z4126,(R (R Z7393 u44 44) u52 52),Z162⟩,⟨(R u28 Z975 28),(R Z4945 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,(R (R Z5414 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6723,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4358 u120 120),(R Z7612 u83 83),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R (R Z5558 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3427,(R Z6827 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z547,(R (R Z4706 u63 63) u127 127),(R Z7801 u52 52),Z547⟩,⟨(R u28 Z1397 28),(R (R (R Z5177 u63 63) u112 112) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2356 62),(R Z5730 u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3645,Z6956,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,(R (R Z5300 u114 114) u120 120),Z1715,Z1715⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z5818 u112 112),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3841,(R Z7206 u75 75),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4183 u124 124),(R Z7466 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1021 u83 83) u92 92),(R Z4972 u112 112),(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6750 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,(R Z4474 u100 100),Z7637,Z387⟩,⟨(R Z1208 u32 32),Z5077,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2161,(R (R (R Z5585 u63 63) u120 120) u127 127),Z2161,Z2161⟩,⟨Z3472,(R Z6865 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R Z594 u75 75),(R Z4744 u112 112),(R Z7832 u52 52),(R Z594 u75 75)⟩,⟨Z1472,(R Z5205 u120 120),Z1472,Z1472⟩,⟨Z2440,(R (R Z5746 u63 63) u127 127),Z2440,Z2440⟩,⟨Z3679,(R Z7036 u52 52),Z3679,Z3679⟩⟩,⟨⟨(R Z754 u75 75),(R Z4877 u114 114),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1768,(R (R Z5326 u63 63) u127 127),Z1768,Z1768⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5847 u112 112) u120 120),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3879,(R (R Z7261 u44 44) u75 75),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u114 114),(R Z7294 u83 83),(R u1 Z15 1)⟩,⟨Z864,Z4906,Z864,Z864⟩,⟨Z1817,(R Z5367 u114 114),Z1817,Z1817⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4266 u100 100),Z7517,(R u7 Z305 7)⟩,⟨Z1078,(R Z5010 u124 124),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R (R Z5480 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3327,(R Z6775 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z459,(R (R Z4588 u63 63) u127 127),Z7699,Z459⟩,⟨(R u121 Z1280 121),(R (R Z5132 u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,(R (R (R Z5686 u63 63) u100 100) u127 127),Z2232,Z2232⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩,⟨⟨Z644,(R Z4782 u124 124),Z644,Z644⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5232 u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2547 121),(R (R Z5776 u114 114) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,Z7139,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4074 u100 100),Z7364,(R u1 Z42 1)⟩,⟨Z924,Z4927,Z924,Z924⟩,⟨Z1900,(R (R Z5396 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u57 Z2944 57),Z6469,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4332,(R Z7582 u83 83),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5032,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5529 u100 100) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3385,Z6800,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u66 66),(R Z4680 u114 114),Z7776,(R Z488 u66 66)⟩,⟨(R u28 Z1346 28),(R Z5155 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2316,Z5709,Z2316,Z2316⟩,⟨Z3596,(R (R Z6915 u52 52) u75 75),Z3596,Z3596⟩⟩,⟨⟨Z677,(R Z4820 u114 114),Z677,Z677⟩,⟨(R u1 Z1672 1),(R Z5275 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R (R Z5800 u112 112) u124 124),Z2644,Z2644⟩,⟨Z3805,(R Z7172 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z166,(R Z4142 u100 100),(R Z7407 u44 44),Z166⟩,⟨Z982,(R Z4949 u120 120),Z982,Z982⟩,⟨Z1937,(R Z5419 u100 100),Z1937,Z1937⟩,⟨Z3018,(R Z6727 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4366 u63 63) u127 127),(R Z7618 u83 83),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5051 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R (R Z5565 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,(R Z6837 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4722 u120 120) u124 124),(R Z7810 u52 52),(R u28 Z552 28)⟩,⟨(R u28 Z1404 28),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2364 62),(R Z5734 u112 112),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3653,Z6976,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R (R Z5306 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R (R Z5826 u114 114) u124 124),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124)⟩,⟨Z3860,(R (R Z7220 u75 75) u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z267,Z4194,(R Z7472 u52 52),Z267⟩,⟨Z1028,(R Z4977 u124 124),Z1028,Z1028⟩,⟨(R u7 Z1984 7),(R Z5457 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3182 62),(R Z6756 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4498 u100 100),Z7654,(R u1 Z401 1)⟩,⟨(R u96 Z1219 96),(R (R Z5087 u63 63) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5656 u100 100) u112 112),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3498,(R Z6872 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4750 u63 63) u127 127),(R Z7842 u52 52),(R Z598 u92 92)⟩,⟨Z1487,(R Z5210 u100 100),Z1487,Z1487⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z5750 u120 120) u124 124),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3710,(R Z7048 u75 75),Z3710,Z3710⟩⟩,⟨⟨(R Z779 u32 32),(R Z4885 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1776,(R Z5334 u114 114),Z1776,Z1776⟩,⟨(R u62 Z2774 62),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3974,(R Z7267 u75 75),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4038 u120 120),Z7314,(R u65 Z25 65)⟩,⟨Z877,Z4912,Z877,Z877⟩,⟨Z1831,(R (R Z5372 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R Z2876 u120 120) u127 127),Z6007,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4306 u124 124),Z7536,(R u7 Z315 7)⟩,⟨Z1084,(R Z5015 u114 114),Z1084,Z1084⟩,⟨Z2030,(R (R (R Z5493 u63 63) u112 112) u127 127),Z2030,Z2030⟩,⟨Z3351,Z6779,Z3351,Z3351⟩⟩,⟨⟨Z466,(R Z4616 u124 124),Z7718,Z466⟩,⟨(R u28 Z1299 28),Z5138,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2239 u75 75),(R (R (R Z5695 u100 100) u114 114) u120 120),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨Z650,(R Z4797 u124 124),Z650,Z650⟩,⟨(R u96 Z1582 96),(R (R Z5252 u100 100) u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2579,(R Z5781 u124 124),Z2579,Z2579⟩,⟨Z3763,Z7147,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,Z7380,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z4935 u124 124),Z940,Z940⟩,⟨Z1908,(R Z5404 u114 114),Z1908,Z1908⟩,⟨(R u57 Z2948 57),(R Z6647 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R Z7599 u83 83),(R u71 Z332 71)⟩,⟨Z1129,(R Z5037 u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5536 u114 114),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3412,(R Z6810 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z499,(R (R Z4686 u114 114) u124 124),Z7781,Z499⟩,⟨Z1358,(R Z5162 u120 120),Z1358,Z1358⟩,⟨Z2336,(R Z5715 u124 124),Z2336,Z2336⟩,⟨Z3610,(R Z6928 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z689,(R Z4839 u100 100),Z689,Z689⟩,⟨(R u65 Z1694 65),(R (R Z5284 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z5808 u120 120),Z2656,Z2656⟩,⟨Z3827,(R Z7196 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4166 u114 114),(R (R Z7419 u44 44) u83 83),(R (R Z190 u66 66) u100 100)⟩,⟨Z1008,(R Z4954 u100 100),Z1008,Z1008⟩,⟨Z1950,(R Z5424 u112 112),Z1950,Z1950⟩,⟨(R u57 Z3032 57),Z6733,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4392,(R Z7622 u83 83),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R (R Z5574 u114 114) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3447,Z6851,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4732 u63 63) u124 124) u127 127),Z7820,(R u28 Z560 28)⟩,⟨(R u28 Z1414 28),(R Z5187 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2401,(R Z5738 u114 114),Z2401,Z2401⟩,⟨Z3663,Z6987,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),Z4864,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1732,Z1732⟩,⟨Z2738,(R Z5833 u124 124),Z2738,Z2738⟩,⟨Z3866,(R (R (R Z7225 u52 52) u75 75) u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z271,Z4214,(R Z7481 u52 52),Z271⟩,⟨Z1047,(R Z4994 u100 100),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5462 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3192 62),(R (R Z6760 u44 44) u75 75),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4509 u63 63) u100 100) u127 127),Z7673,(R u65 Z422 65)⟩,⟨(R Z1231 u120 120),(R Z5096 u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5661 u100 100) u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩,⟨⟨Z609,Z4758,(R Z7848 u52 52),Z609⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5215 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5759 u124 124),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3716,(R Z7064 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R Z784 u32 32),(R Z4890 u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1788,(R Z5338 u124 124),Z1788,Z1788⟩,⟨(R u62 Z2783 62),(R (R Z5857 u114 114) u120 120),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3982,(R (R Z7274 u44 44) u75 75),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R (R Z7281 u52 52) u75 75),(R u1 Z5 1)⟩,⟨(R u96 Z796 96),(R (R Z4897 u63 63) u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1803,(R (R Z5360 u100 100) u120 120),Z1803,Z1803⟩,⟨(R u62 Z2792 62),(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4246 u124 124),(R Z7492 u83 83),(R Z294 u66 66)⟩,⟨Z1064,Z5002,Z1064,Z1064⟩,⟨(R u71 Z2007 71),Z5468,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩,⟨⟨Z443,Z4560,Z7679,Z443⟩,⟨(R u57 Z1250 57),Z5105,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R (R Z5670 u100 100) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3521,(R Z6883 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z626,(R (R Z4767 u63 63) u127 127),Z626,Z626⟩,⟨(R u62 Z1518 62),(R (R Z5221 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2509 57),(R (R Z5767 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z7083,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4047 u63 63) u127 127),(R (R Z7330 u52 52) u83 83),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z885,(R Z4918 u120 120),Z885,Z885⟩,⟨Z1879,(R Z5380 u124 124),Z1879,Z1879⟩,⟨(R (R Z2904 u52 52) u64 64),Z6083,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4311 u63 63) u127 127),(R Z7561 u44 44),(R u71 Z320 71)⟩,⟨Z1101,(R (R Z5020 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2036,(R (R Z5502 u63 63) u127 127),Z2036,Z2036⟩,⟨Z3372,Z6787,Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z4642 u124 124),(R Z7725 u52 52),Z473⟩,⟨Z1322,(R Z5146 u124 124),Z1322,Z1322⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z5700 u100 100) u124 124),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3583,Z6900,Z3583,Z3583⟩⟩,⟨⟨Z655,(R Z4806 u112 112),Z655,Z655⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5262 u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2586 u52 52),(R (R (R Z5787 u63 63) u120 120) u127 127),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3782,(R Z7163 u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4118 u63 63) u127 127),(R Z7390 u52 52),Z141⟩,⟨Z971,Z4942,Z971,Z971⟩,⟨Z1920,(R Z5410 u124 124),Z1920,Z1920⟩,⟨(R u121 Z2962 121),(R Z6714 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R Z7606 u83 83),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5043 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z5546,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3422,(R (R Z6816 u52 52) u83 83),Z3422,Z3422⟩⟩,⟨⟨Z518,(R (R (R Z4691 u63 63) u114 114) u127 127),(R (R Z7792 u44 44) u52 52),Z518⟩,⟨(R (R (R Z1392 u75 75) u83 83) u92 92),(R Z5174 u112 112),(R (R (R Z1392 u75 75) u83 83) u92 92),(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,⟨(R Z2347 u125 125),(R Z5726 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3632,(R Z6944 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4846 u100 100) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5296 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u83 83),(R (R (R Z5815 u63 63) u120 120) u127 127),(R Z2664 u83 83),(R Z2664 u83 83)⟩,⟨Z3835,(R (R Z7202 u75 75) u83 83),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4180 u120 120),(R Z7459 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1018 u83 83) u92 92),(R (R Z4965 u63 63) u127 127),(R (R Z1018 u83 83) u92 92),(R (R Z1018 u83 83) u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5445 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3060 121),(R Z6746 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4418 u63 63) u127 127),(R (R (R Z7628 u44 44) u52 52) u83 83),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R Z5070 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R Z5582 u124 124),Z2145,Z2145⟩,⟨Z3469,Z6858,Z3469,Z3469⟩⟩,⟨⟨Z587,Z4740,(R Z7827 u44 44),Z587⟩,⟨Z1461,Z5194,Z1461,Z1461⟩,⟨Z2423,Z5743,Z2423,Z2423⟩,⟨Z3674,(R Z7029 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z745 71),Z4872,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5319,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2761,(R (R (R (R Z5842 u63 63) u112 112) u114 114) u127 127),Z2761,Z2761⟩,⟨Z3876,(R Z7258 u75 75),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4014,(R (R Z7287 u44 44) u75 75),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4901 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z5364,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,(R (R Z5869 u120 120) u124 124),Z2829,Z2829⟩⟩,⟨⟨(R Z298 u66 66),Z4254,Z7507,(R Z298 u66 66)⟩,⟨(R Z1075 u81 81),Z5007,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u71 Z2016 71),Z5473,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z6772,Z3324,Z3324⟩⟩,⟨⟨Z452,(R Z4582 u124 124),(R Z7685 u52 52),Z452⟩,⟨(R u121 Z1271 121),(R (R Z5114 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R (R (R Z5679 u63 63) u100 100) u127 127),Z2221,Z2221⟩,⟨Z3534,Z6887,Z3534,Z3534⟩⟩,⟨⟨Z632,(R Z4778 u114 114),Z632,Z632⟩,⟨Z1565,Z5227,Z1565,Z1565⟩,⟨(R u57 Z2518 57),(R (R Z5771 u112 112) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z7112,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,Z7347,(R u1 Z39 1)⟩,⟨(R (R (R Z914 u66 66) u81 81) u114 114),Z4923,(R (R (R Z914 u66 66) u81 81) u114 114),(R (R (R Z914 u66 66) u81 81) u114 114)⟩,⟨Z1897,(R (R Z5389 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6269,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4324 u100 100),(R Z7572 u83 83),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5028 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2044,(R (R (R Z5508 u63 63) u124 124) u127 127),Z2044,Z2044⟩,⟨Z3378,(R Z6791 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z482,(R (R Z4668 u112 112) u124 124),(R Z7732 u52 52),Z482⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5152,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5705 u100 100) u120 120) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3593,(R Z6909 u75 75),Z3593,Z3593⟩⟩,⟨⟨Z664,(R Z4811 u124 124),Z664,Z664⟩,⟨Z1659,(R (R Z5267 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R (R Z5795 u63 63) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3789,(R (R Z7168 u44 44) u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,Z4130,(R Z7395 u52 52),Z163⟩,⟨Z976,(R Z4946 u114 114),Z976,Z976⟩,⟨Z1925,(R (R Z5415 u120 120) u124 124),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6724,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4360 u120 120),(R Z7613 u83 83),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5048 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R Z5560 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3428,Z6833,Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4712 u120 120),Z7803,Z548⟩,⟨(R u28 Z1398 28),(R Z5179 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2358 62),(R (R Z5731 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3647,(R Z6965 u83 83),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R Z4852 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,(R (R Z5301 u114 114) u124 124),Z1717,Z1717⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),(R Z5819 u112 112),(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩,⟨Z3854,(R Z7208 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4184 u124 124),Z7468,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1022 u92 92),(R Z4973 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5454,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6751 u75 75) u83 83),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4478 u100 100),Z7638,(R u1 Z389 1)⟩,⟨Z1209,Z5083,Z1209,Z1209⟩,⟨(R Z2162 u44 44),(R (R (R Z5586 u63 63) u124 124) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3473,(R Z6867 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z4745 u114 114),Z7834,(R (R Z595 u75 75) u92 92)⟩,⟨Z1473,(R Z5206 u124 124),Z1473,Z1473⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z5747 u120 120),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3691,(R Z7038 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z758,Z4879,Z758,Z758⟩,⟨Z1770,Z5331,Z1770,Z1770⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z5848 u112 112) u124 124),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3881,(R (R Z7263 u52 52) u75 75),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4028 u114 114),Z7301,(R u1 Z16 1)⟩,⟨Z871,(R Z4909 u100 100),Z871,Z871⟩,⟨Z1819,Z5368,Z1819,Z1819⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z5963 u75 75),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4274,(R Z7518 u44 44),(R u7 Z309 7)⟩,⟨Z1079,(R (R Z5011 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5486 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩,⟨⟨Z461,(R Z4598 u114 114),Z7712,Z461⟩,⟨Z1288,(R (R Z5135 u100 100) u120 120),Z1288,Z1288⟩,⟨Z2236,(R (R Z5688 u100 100) u112 112),Z2236,Z2236⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨Z646,(R (R Z4783 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1579 u63 63),(R Z5233 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R (R Z5777 u114 114) u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3759,(R Z7143 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,Z7371,(R u1 Z43 1)⟩,⟨Z926,(R Z4931 u114 114),Z926,Z926⟩,⟨Z1902,(R Z5398 u112 112),Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6471,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R Z7583 u83 83),(R u71 Z329 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5034 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5530 u100 100) u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3386,Z6801,Z3386,Z3386⟩⟩,⟨⟨(R Z490 u66 66),(R (R Z4682 u114 114) u120 120),Z7777,(R Z490 u66 66)⟩,⟨(R u28 Z1347 28),(R (R Z5156 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2318,(R Z5710 u112 112),Z2318,Z2318⟩,⟨Z3606,(R Z6919 u83 83),Z3606,Z3606⟩⟩,⟨⟨Z679,Z4822,Z679,Z679⟩,⟨Z1680,(R (R Z5276 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2645,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2645,Z2645⟩,⟨Z3806,(R Z7173 u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z184,Z4148,Z7408,Z184⟩,⟨(R u28 Z984 28),(R Z4950 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1945,Z5420,Z1945,Z1945⟩,⟨(R u57 Z3020 57),(R Z6729 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4368 u63 63) u127 127),(R (R Z7619 u44 44) u83 83),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5052 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z5566 u112 112) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,Z6848,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4724 u120 120) u124 124),(R (R Z7813 u44 44) u52 52),(R u28 Z554 28)⟩,⟨(R u28 Z1408 28),(R Z5184 u120 120),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2365 62),(R (R Z5735 u112 112) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3654,Z6977,Z3654,Z3654⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4858 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5308 u124 124),Z1726,Z1726⟩,⟨Z2719,(R (R (R Z5827 u63 63) u114 114) u127 127),Z2719,Z2719⟩,⟨Z3861,(R (R Z7221 u75 75) u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z268,Z4198,Z7474,Z268⟩,⟨Z1032,(R (R Z4978 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5459,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3183 62),(R Z6757 u75 75),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4502 u100 100) u120 120),(R Z7665 u52 52),(R u1 Z405 1)⟩,⟨Z1220,Z5088,Z1220,Z1220⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5658 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3500,(R Z6874 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4751,(R Z7843 u44 44),Z599⟩,⟨Z1490,Z5211,Z1490,Z1490⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3712,(R (R Z7049 u44 44) u75 75),Z3712,Z3712⟩⟩,⟨⟨Z780,(R (R Z4886 u112 112) u120 120),Z780,Z780⟩,⟨Z1777,Z5335,Z1777,Z1777⟩,⟨(R u62 Z2777 62),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3976,(R (R Z7270 u52 52) u75 75),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4042 u124 124),(R Z7316 u44 44),(R u65 Z27 65)⟩,⟨Z879,Z4913,Z879,Z879⟩,⟨(R (R Z1839 u44 44) u52 52),Z5374,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2877 u127 127),(R Z6013 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4307 u124 124),(R Z7537 u52 52),(R u7 Z316 7)⟩,⟨Z1086,Z5016,Z1086,Z1086⟩,⟨Z2031,(R Z5494 u114 114),Z2031,Z2031⟩,⟨Z3353,(R Z6780 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z467,(R (R Z4617 u63 63) u127 127),(R Z7721 u52 52),Z467⟩,⟨(R u28 Z1300 28),(R Z5141 u112 112),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2240 u75 75),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3569,Z6896,Z3569,Z3569⟩⟩,⟨⟨Z651,(R (R Z4798 u63 63) u127 127),Z651,Z651⟩,⟨(R u96 Z1584 96),(R Z5254 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2581 u52 52),(R (R Z5782 u63 63) u127 127),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3775,Z7153,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4110 u120 120),Z7383,(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R (R Z4936 u63 63) u127 127),Z941,Z941⟩,⟨Z1909,(R (R Z5405 u114 114) u120 120),Z1909,Z1909⟩,⟨(R u121 Z2955 121),Z6679,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4342 u112 112),(R Z7600 u83 83),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5038 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5537,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3413,(R Z6811 u83 83),Z3413,Z3413⟩⟩,⟨⟨Z503,(R (R Z4687 u114 114) u124 124),(R Z7787 u44 44),Z503⟩,⟨(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R Z5164 u63 63) u127 127),(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5716 u63 63) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3611,(R Z6933 u83 83),Z3611,Z3611⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4842 u100 100) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5290 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,(R (R Z5810 u63 63) u127 127),Z2660,Z2660⟩,⟨Z3828,(R Z7197 u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4168 u114 114),(R (R Z7421 u52 52) u83 83),(R (R Z191 u66 66) u100 100)⟩,⟨Z1009,Z4955,Z1009,Z1009⟩,⟨Z1951,(R Z5425 u114 114),Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4398 u114 114),(R (R Z7623 u44 44) u83 83),(R u71 Z365 71)⟩,⟨Z1182,(R (R (R Z5056 u63 63) u124 124) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5575 u114 114) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,(R Z6852 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u28 Z563 28),Z4733,(R Z7821 u52 52),(R u28 Z563 28)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5189 u63 63) u127 127),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2402,(R Z5739 u114 114),Z2402,Z2402⟩,⟨Z3665,(R Z6988 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z728,(R Z4865 u120 120),Z728,Z728⟩,⟨Z1734,(R (R (R Z5312 u63 63) u124 124) u127 127),Z1734,Z1734⟩,⟨Z2740,(R (R Z5834 u63 63) u127 127),Z2740,Z2740⟩,⟨Z3868,(R Z7227 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z287,Z4218,(R Z7483 u44 44),Z287⟩,⟨Z1049,(R (R Z4995 u100 100) u112 112),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3193 62),(R Z6761 u75 75),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7674 u44 44),(R u65 Z430 65)⟩,⟨Z1235,(R Z5099 u120 120),Z1235,Z1235⟩,⟨Z2189,(R (R (R Z5662 u63 63) u100 100) u127 127),Z2189,Z2189⟩,⟨Z3506,(R Z6878 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4762 u114 114),(R (R Z7849 u44 44) u52 52),Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5216 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5760 u63 63) u127 127),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3718,(R Z7069 u83 83),Z3718,Z3718⟩⟩,⟨⟨Z785,(R (R Z4891 u114 114) u120 120),Z785,Z785⟩,⟨Z1789,(R (R Z5339 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u62 Z2786 62),(R (R Z5858 u114 114) u124 124),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3986,(R (R Z7276 u52 52) u75 75),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u100 100),(R (R Z7283 u44 44) u75 75),(R u1 Z6 1)⟩,⟨(R u96 Z798 96),(R Z4898 u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1805,(R (R Z5361 u100 100) u124 124),Z1805,Z1805⟩,⟨Z2825,(R (R Z5866 u120 120) u124 124),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u66 66),(R Z4248 u124 124),(R Z7495 u83 83),(R Z295 u66 66)⟩,⟨(R Z1070 u81 81),Z5004,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u71 Z2010 71),Z5469,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3320,(R Z6766 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z446,(R Z4568 u114 114),(R Z7680 u52 52),Z446⟩,⟨(R u57 Z1251 57),(R Z5108 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3522,(R Z6884 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z628,Z4769,Z628,Z628⟩,⟨(R u62 Z1519 62),(R Z5223 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),(R (R Z5768 u112 112) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,(R Z7093 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4048 u63 63) u127 127),Z7337,(R u1 Z36 1)⟩,⟨Z901,(R Z4919 u124 124),Z901,Z901⟩,⟨Z1893,(R (R Z5381 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R Z6095 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4312 u63 63) u127 127),(R (R Z7562 u44 44) u52 52),(R u71 Z321 71)⟩,⟨Z1102,(R Z5023 u114 114),Z1102,Z1102⟩,⟨Z2038,(R (R Z5505 u63 63) u127 127),Z2038,Z2038⟩,⟨Z3373,Z6788,Z3373,Z3373⟩⟩,⟨⟨Z476,(R Z4644 u124 124),(R Z7727 u44 44),Z476⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5147 u63 63) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3585,(R Z6903 u75 75),Z3585,Z3585⟩⟩,⟨⟨Z657,(R Z4807 u114 114),Z657,Z657⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5264,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2613,(R (R (R Z5788 u63 63) u124 124) u127 127),Z2613,Z2613⟩,⟨Z3783,Z7164,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4119 u63 63) u127 127),Z7391,Z156⟩,⟨(R u28 Z972 28),Z4943,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1921,(R (R Z5411 u63 63) u127 127),Z1921,Z1921⟩,⟨(R u121 Z2963 121),Z6715,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4352,(R Z7607 u83 83),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5044 u114 114) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5549 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z6823,Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R (R Z4692 u63 63) u114 114) u127 127),(R Z7796 u52 52),Z519⟩,⟨(R (R Z1393 u75 75) u83 83),(R (R Z5175 u112 112) u120 120),(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨(R u62 Z2351 62),Z5727,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3642,Z6954,Z3642,Z3642⟩⟩,⟨⟨Z705,(R (R Z4847 u100 100) u124 124),Z705,Z705⟩,⟨Z1706,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1706,Z1706⟩,⟨(R Z2665 u83 83),(R (R (R Z5816 u63 63) u124 124) u127 127),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3837,(R Z7203 u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4181 u124 124),Z7461,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1019 u83 83),(R Z4967 u100 100),(R Z1019 u83 83),(R Z1019 u83 83)⟩,⟨(R Z1973 u118 118),(R (R Z5448 u100 100) u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z6748 u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4420 u63 63) u127 127),(R (R Z7630 u52 52) u83 83),(R u71 Z370 71)⟩,⟨Z1205,(R Z5071 u124 124),Z1205,Z1205⟩,⟨(R Z2157 u44 44),(R (R Z5583 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3470,(R Z6859 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z590,Z4741,(R (R Z7828 u44 44) u52 52),Z590⟩,⟨Z1469,Z5197,Z1469,Z1469⟩,⟨(R Z2426 u63 63),(R Z5744 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3675,(R Z7031 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z746 71),(R Z4874 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),(R Z5320 u112 112),(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,⟨Z2764,(R (R Z5845 u112 112) u124 124),Z2764,Z2764⟩,⟨Z3877,(R Z7259 u75 75),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4020,(R (R (R Z7288 u44 44) u52 52) u75 75),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z5365,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2863,(R (R (R Z5870 u63 63) u120 120) u127 127),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z302 7),Z4256,(R Z7508 u44 44),(R u7 Z302 7)⟩,⟨Z1076,Z5008,Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5474 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z6773,Z3325,Z3325⟩⟩,⟨⟨Z453,(R Z4584 u124 124),Z7686,Z453⟩,⟨(R u121 Z1274 121),(R Z5127 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,(R (R Z5684 u100 100) u120 120),Z2223,Z2223⟩,⟨Z3545,(R Z6888 u83 83),Z3545,Z3545⟩⟩,⟨⟨Z635,Z4780,Z635,Z635⟩,⟨(R Z1574 u32 32),(R Z5229 u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2521 57),(R (R Z5772 u112 112) u124 124),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3756,(R Z7114 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,Z7348,(R u1 Z40 1)⟩,⟨(R (R (R Z915 u66 66) u81 81) u114 114),(R Z4925 u100 100),(R (R (R Z915 u66 66) u81 81) u114 114),(R (R (R Z915 u66 66) u81 81) u114 114)⟩,⟨Z1898,(R Z5390 u112 112),Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z6271,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4329,(R Z7573 u83 83),(R u71 Z326 71)⟩,⟨Z1114,(R Z5029 u112 112),Z1114,Z1114⟩,⟨Z2047,(R Z5521 u100 100),Z2047,Z2047⟩,⟨Z3382,(R Z6793 u83 83),Z3382,Z3382⟩⟩,⟨⟨Z485,(R (R (R Z4670 u63 63) u112 112) u127 127),Z7769,Z485⟩,⟨Z1341,Z5153,Z1341,Z1341⟩,⟨Z2295,(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3594,(R Z6911 u75 75),Z3594,Z3594⟩⟩,⟨⟨Z667,(R (R Z4812 u63 63) u127 127),Z667,Z667⟩,⟨(R u1 Z1663 1),(R Z5271 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R (R Z5796 u112 112) u114 114),Z2640,Z2640⟩,⟨Z3801,(R Z7169 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,Z4132,(R Z7397 u52 52),Z164⟩,⟨(R u28 Z978 28),Z4947,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1928,(R (R (R Z5416 u63 63) u120 120) u127 127),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6725,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4362 u124 124),(R (R Z7614 u44 44) u83 83),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5049 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3430,Z6834,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z549 28),(R Z4716 u124 124),(R Z7806 u52 52),(R u28 Z549 28)⟩,⟨(R u28 Z1402 28),(R (R Z5180 u114 114) u120 120),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2360 62),(R (R Z5732 u112 112) u114 114),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3649,(R (R Z6969 u52 52) u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R Z4853 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1720,Z1720⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z5821 u112 112) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z3858,(R Z7209 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4186 u63 63) u127 127),Z7469,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4975,Z1023,Z1023⟩,⟨Z1977,Z5455,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6752 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4482 u100 100),(R Z7639 u44 44),(R u1 Z392 1)⟩,⟨(R u96 Z1210 96),(R Z5085 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2166,(R Z5653 u100 100),Z2166,Z2166⟩,⟨Z3491,Z6869,Z3491,Z3491⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4748 u120 120),(R Z7835 u52 52),(R (R Z596 u75 75) u92 92)⟩,⟨Z1484,(R (R Z5207 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2449 u112 112),(R Z5748 u124 124),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3707,(R Z7046 u75 75),Z3707,Z3707⟩⟩,⟨⟨Z762,(R Z4881 u124 124),Z762,Z762⟩,⟨Z1771,Z5332,Z1771,Z1771⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z5849 u63 63) u112 112) u127 127),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z3927 u100 100),(R Z7265 u75 75),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4030,Z7304,(R u1 Z17 1)⟩,⟨Z873,Z4910,Z873,Z873⟩,⟨Z1822,(R Z5370 u120 120),Z1822,Z1822⟩,⟨(R Z2874 u120 120),Z5971,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4292 u114 114),(R Z7520 u52 52),(R u7 Z312 7)⟩,⟨Z1081,Z5013,Z1081,Z1081⟩,⟨(R u71 Z2023 71),(R (R Z5487 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z6777 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z462,(R Z4610 u120 120),(R Z7714 u44 44),Z462⟩,⟨(R u28 Z1290 28),(R (R Z5136 u100 100) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2237 u75 75),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3564,Z6893,Z3564,Z3564⟩⟩,⟨⟨Z647,Z4791,Z647,Z647⟩,⟨(R u96 Z1580 96),(R (R Z5234 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2556 u81 81) u114 114),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z2556 u81 81) u114 114),(R (R Z2556 u81 81) u114 114)⟩,⟨Z3760,Z7145,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,Z7377,(R u1 Z44 1)⟩,⟨Z935,Z4933,Z935,Z935⟩,⟨Z1903,(R (R Z5401 u112 112) u124 124),Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z6583,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4336,(R (R Z7584 u44 44) u83 83),(R u71 Z330 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5035 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5531 u63 63) u100 100) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3388,(R Z6804 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4684 u114 114) u120 120),(R Z7778 u44 44),(R Z491 u66 66)⟩,⟨(R u28 Z1349 28),(R Z5159 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2320,Z5712,Z2320,Z2320⟩,⟨Z3608,Z6926,Z3608,Z3608⟩⟩,⟨⟨Z680,(R (R Z4825 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5279 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R (R Z5805 u114 114) u124 124),Z2647,Z2647⟩,⟨Z3823,(R Z7182 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4150,(R Z7409 u52 52),(R Z188 u66 66)⟩,⟨(R u28 Z987 28),(R (R Z4951 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1948,Z5421,Z1948,Z1948⟩,⟨(R u57 Z3021 57),(R Z6731 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4374 u100 100),(R Z7620 u83 83),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z5053 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R (R Z5570 u112 112) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3445,Z6849,Z3445,Z3445⟩⟩,⟨⟨Z557,(R (R (R Z4726 u63 63) u120 120) u127 127),(R Z7817 u52 52),Z557⟩,⟨(R u28 Z1409 28),(R Z5185 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2367 62),(R (R Z5736 u112 112) u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3656,(R Z6978 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z722 7),(R Z4861 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1728,(R (R Z5309 u63 63) u127 127),Z1728,Z1728⟩,⟨Z2731,(R Z5830 u124 124),Z2731,Z2731⟩,⟨Z3862,(R (R Z7222 u75 75) u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z269,Z4200,(R Z7477 u52 52),Z269⟩,⟨Z1044,(R Z4991 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5460,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3190 62),(R Z6758 u75 75),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4506 u100 100) u124 124),Z7667,(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z5090 u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2186 u122 122),(R Z5659 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3501,Z6875,Z3501,Z3501⟩⟩,⟨⟨Z602,Z4754,(R (R Z7844 u44 44) u52 52),Z602⟩,⟨(R (R Z1495 u94 94) u125 125),Z5212,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),(R (R (R Z5752 u63 63) u124 124) u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3713,(R Z7055 u83 83),Z3713,Z3713⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4887 u112 112) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1782,Z5336,Z1782,Z1782⟩,⟨(R u62 Z2780 62),(R (R Z5854 u114 114) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3978,(R Z7272 u75 75),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u124 124),(R Z7326 u83 83),(R u65 Z28 65)⟩,⟨Z882,(R Z4914 u112 112),Z882,Z882⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5375 u112 112),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2888,Z6029,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),(R Z4308 u124 124),Z7543,(R u7 Z317 7)⟩,⟨Z1087,Z5017,Z1087,Z1087⟩,⟨Z2032,(R (R Z5496 u114 114) u120 120),Z2032,Z2032⟩,⟨Z3355,Z6784,Z3355,Z3355⟩⟩,⟨⟨Z469,(R (R Z4618 u63 63) u127 127),Z7722,Z469⟩,⟨(R u28 Z1302 28),(R Z5142 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u75 75),(R (R (R (R Z5697 u63 63) u100 100) u114 114) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3570,(R Z6897 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z652,(R Z4801 u100 100),Z652,Z652⟩,⟨(R u96 Z1585 96),(R (R Z5255 u100 100) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2582 u52 52),(R Z5784 u124 124),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3776,(R Z7154 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4114 u124 124),(R Z7384 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4937,Z942,Z942⟩,⟨Z1911,(R (R Z5406 u114 114) u124 124),Z1911,Z1911⟩,⟨(R u121 Z2956 121),(R Z6683 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4343 u112 112),(R (R Z7601 u44 44) u83 83),Z334⟩,⟨(R u7 Z1135 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨Z3415,(R Z6812 u83 83),Z3415,Z3415⟩⟩,⟨⟨Z512,(R (R Z4688 u114 114) u124 124),Z7788,Z512⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5165 u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5719 u114 114),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3613,Z6939,Z3613,Z3613⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4843 u100 100) u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5291 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u83 83),(R Z5812 u124 124),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3829,(R (R Z7198 u44 44) u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,Z4172,Z7428,Z194⟩,⟨Z1012,Z4956,Z1012,Z1012⟩,⟨Z1954,Z5427,Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4414 u124 124),(R Z7624 u83 83),(R u71 Z366 71)⟩,⟨Z1186,Z5058,Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,(R Z6854 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z568 u44 44),Z4736,Z7822,(R Z568 u44 44)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5190 u120 120) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2403,(R (R Z5740 u114 114) u120 120),Z2403,Z2403⟩,⟨Z3666,Z7003,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z733 71),(R Z4866 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5313,Z1743,Z1743⟩,⟨Z2741,(R (R (R Z5836 u63 63) u120 120) u127 127),Z2741,Z2741⟩,⟨Z3873,(R Z7232 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z288,(R Z4230 u114 114),(R (R Z7484 u44 44) u52 52),Z288⟩,⟨Z1051,(R Z4997 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5465,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6762 u52 52) u75 75),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4512 u63 63) u100 100) u127 127),Z7675,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5101 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5664 u100 100),Z2204,Z2204⟩,⟨Z3509,(R (R Z6879 u44 44) u52 52),Z3509,Z3509⟩⟩,⟨⟨Z621,Z4764,(R (R Z7851 u44 44) u52 52),Z621⟩,⟨(R u62 Z1507 62),Z5218,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5761 u112 112),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3719,Z7076,Z3719,Z3719⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z4892 u114 114) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1790,(R Z5352 u100 100),Z1790,Z1790⟩,⟨(R u62 Z2787 62),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3988,(R Z7277 u75 75),Z3988,Z3988⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4004 u100 100),(R (R Z7285 u52 52) u75 75),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),(R Z4899 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1808,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1808,Z1808⟩,⟨Z2826,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2826,Z2826⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4250 u63 63) u127 127),(R (R Z7499 u52 52) u83 83),(R Z296 u66 66)⟩,⟨(R Z1072 u81 81),(R Z5005 u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u71 Z2012 71),(R Z5470 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,Z6767,Z3321,Z3321⟩⟩,⟨⟨Z447,Z4576,(R Z7682 u44 44),Z447⟩,⟨(R u121 Z1265 121),(R Z5109 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R (R Z5674 u100 100) u114 114),Z2217,Z2217⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩,⟨⟨Z629,(R Z4772 u100 100),Z629,Z629⟩,⟨(R u62 Z1520 62),Z5224,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2515 57),(R Z5769 u112 112),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,(R Z7101 u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4050,(R Z7339 u44 44),(R u1 Z37 1)⟩,⟨(R (R Z911 u66 66) u81 81),(R (R Z4920 u63 63) u127 127),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1894,(R Z5387 u120 120),Z1894,Z1894⟩,⟨(R u57 Z2938 57),(R Z6155 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4314,(R Z7564 u52 52),(R u71 Z322 71)⟩,⟨Z1103,Z5025,Z1103,Z1103⟩,⟨Z2041,(R (R Z5506 u120 120) u124 124),Z2041,Z2041⟩,⟨Z3375,(R Z6789 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z478,(R (R Z4646 u63 63) u127 127),(R (R Z7728 u44 44) u52 52),Z478⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5150 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5703 u100 100) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3589,(R Z6905 u75 75),Z3589,Z3589⟩⟩,⟨⟨Z658,Z4809,Z658,Z658⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5265 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2632,(R Z5789 u112 112),Z2632,Z2632⟩,⟨Z3784,(R Z7165 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4120 u63 63) u127 127),(R Z7392 u44 44),Z161⟩,⟨Z973,Z4944,Z973,Z973⟩,⟨Z1923,(R Z5412 u120 120),Z1923,Z1923⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6716,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4356,(R (R Z7608 u44 44) u83 83),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5045 u114 114) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R (R Z5550 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,Z6824,Z3425,Z3425⟩⟩,⟨⟨Z546,(R Z4704 u124 124),(R Z7799 u44 44),Z546⟩,⟨(R u28 Z1396 28),(R (R Z5176 u112 112) u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2354 62),(R Z5729 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3644,(R Z6955 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5299 u114 114),Z1712,Z1712⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R Z5817 u112 112) u114 114),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124)⟩,⟨Z3840,(R Z7204 u75 75),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4182 u124 124),Z7463,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1020 u83 83) u92 92),Z4969,(R (R Z1020 u83 83) u92 92),(R (R Z1020 u83 83) u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5452 u100 100) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6749 u75 75),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z386,(R Z4470 u100 100),(R (R Z7632 u52 52) u83 83),Z386⟩,⟨(R Z1207 u32 32),(R (R Z5072 u63 63) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u44 44),(R (R Z5584 u120 120) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3471,(R Z6861 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4743,(R Z7830 u52 52),(R (R Z593 u75 75) u92 92)⟩,⟨Z1470,(R Z5202 u114 114),Z1470,Z1470⟩,⟨Z2438,(R Z5745 u124 124),Z2438,Z2438⟩,⟨Z3677,(R (R Z7032 u44 44) u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4875 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5325 u124 124),Z1765,Z1765⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z5846 u63 63) u112 112) u127 127),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3878,(R Z7260 u75 75),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u112 112),(R (R Z7292 u52 52) u75 75),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),(R Z5366 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2864,(R (R (R Z5871 u63 63) u124 124) u127 127),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),Z4260,Z7516,(R u7 Z304 7)⟩,⟨Z1077,(R Z5009 u120 120),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5475 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z6774,Z3326,Z3326⟩⟩,⟨⟨Z456,(R (R Z4586 u63 63) u127 127),(R Z7687 u52 52),Z456⟩,⟨(R u121 Z1277 121),(R Z5128 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R (R Z5685 u100 100) u124 124),Z2226,Z2226⟩,⟨Z3546,Z6889,Z3546,Z3546⟩⟩,⟨⟨Z641,(R Z4781 u120 120),Z641,Z641⟩,⟨(R (R Z1577 u32 32) u63 63),Z5231,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2544 121),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3757,(R Z7124 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4066,(R Z7349 u44 44),(R u1 Z41 1)⟩,⟨(R (R Z916 u66 66) u114 114),Z4926,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨Z1899,(R Z5395 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2943 57),(R Z6395 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R (R Z7576 u52 52) u83 83),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R Z5030 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,(R (R Z5526 u100 100) u114 114),Z2052,Z2052⟩,⟨Z3384,Z6797,Z3384,Z3384⟩⟩,⟨⟨(R Z487 u66 66),(R (R (R Z4672 u63 63) u112 112) u127 127),Z7771,(R Z487 u66 66)⟩,⟨(R u28 Z1344 28),(R Z5154 u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2310,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z2310,Z2310⟩,⟨Z3595,(R Z6912 u75 75),Z3595,Z3595⟩⟩,⟨⟨Z675,Z4816,Z675,Z675⟩,⟨(R u1 Z1666 1),Z5273,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z5797 u112 112),Z2642,Z2642⟩,⟨Z3803,(R Z7170 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z165,Z4134,Z7405,Z165⟩,⟨(R u28 Z981 28),Z4948,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6726,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4364 u124 124),(R (R Z7616 u52 52) u83 83),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5564 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3437,(R Z6835 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z551,(R (R Z4720 u63 63) u127 127),(R Z7808 u44 44),Z551⟩,⟨(R u28 Z1403 28),(R (R Z5181 u114 114) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2362 62),(R Z5733 u112 112),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3651,Z6974,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R Z4856 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5305 u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z5822 u63 63) u112 112) u127 127),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3859,(R Z7210 u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,Z4192,(R Z7470 u44 44),Z247⟩,⟨Z1025,(R Z4976 u120 120),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5456,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),(R Z6755 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4490 u100 100) u114 114),(R Z7641 u52 52),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R Z5086 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2177,(R Z5655 u100 100),Z2177,Z2177⟩,⟨Z3495,(R Z6870 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4749 u124 124),(R Z7840 u52 52),(R (R Z597 u75 75) u92 92)⟩,⟨Z1485,Z5208,Z1485,Z1485⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z5749 u63 63) u127 127),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3708,(R Z7047 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z771,(R (R Z4882 u63 63) u127 127),Z771,Z771⟩,⟨Z1773,(R Z5333 u112 112),Z1773,Z1773⟩,⟨(R Z2771 u125 125),(R (R (R Z5850 u112 112) u120 120) u124 124),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z3966 u124 124),(R Z7266 u75 75),(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R Z7305 u52 52),(R u1 Z18 1)⟩,⟨Z875,Z4911,Z875,Z875⟩,⟨Z1825,(R Z5371 u124 124),Z1825,Z1825⟩,⟨(R (R Z2875 u120 120) u127 127),Z6005,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4302 u120 120),Z7533,(R u7 Z314 7)⟩,⟨Z1082,(R Z5014 u112 112),Z1082,Z1082⟩,⟨Z2024,(R (R Z5488 u112 112) u114 114),Z2024,Z2024⟩,⟨Z3337,Z6778,Z3337,Z3337⟩⟩,⟨⟨Z464,(R Z4614 u124 124),(R Z7716 u52 52),Z464⟩,⟨(R u28 Z1291 28),(R (R (R Z5137 u63 63) u100 100) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2238 u75 75),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3566,Z6894,Z3566,Z3566⟩⟩,⟨⟨Z649,(R Z4796 u120 120),Z649,Z649⟩,⟨(R u96 Z1581 96),(R Z5250 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2570,(R Z5780 u120 120),Z2570,Z2570⟩,⟨Z3762,Z7146,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4098 u114 114),(R Z7379 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z4934 u120 120),Z938,Z938⟩,⟨Z1905,(R (R (R Z5402 u63 63) u112 112) u127 127),Z1905,Z1905⟩,⟨(R u57 Z2947 57),Z6611,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4338,(R (R Z7586 u52 52) u83 83),(R u71 Z331 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5036 u112 112) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5535 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3390,(R Z6809 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R Z492 u66 66),(R (R Z4685 u114 114) u124 124),(R Z7780 u52 52),(R Z492 u66 66)⟩,⟨(R u28 Z1350 28),Z5160,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2334,(R Z5714 u120 120),Z2334,Z2334⟩,⟨Z3609,Z6927,Z3609,Z3609⟩⟩,⟨⟨Z683,(R Z4838 u100 100),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5283 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2651,Z2651⟩,⟨Z3826,(R Z7194 u75 75),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4154,(R Z7417 u83 83),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z993 u52 52),Z4952,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1949,Z5422,Z1949,Z1949⟩,⟨(R u57 Z3022 57),Z6732,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4382,(R (R Z7621 u52 52) u83 83),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z5054 u120 120) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5571 u63 63) u112 112) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,Z6850,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4730 u63 63) u124 124) u127 127),Z7818,(R u28 Z558 28)⟩,⟨(R u28 Z1410 28),(R (R Z5186 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2368 62),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3658,Z6986,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z723 7),(R Z4862 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R (R Z5310 u120 120) u124 124),Z1729,Z1729⟩,⟨Z2735,(R (R Z5831 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3863,(R (R (R Z7223 u44 44) u75 75) u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z270,(R Z4206 u100 100),(R Z7479 u44 44),Z270⟩,⟨Z1046,(R Z4992 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5461 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),(R Z6759 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4508 u100 100) u124 124),(R Z7671 u52 52),(R u65 Z421 65)⟩,⟨(R u96 Z1225 96),Z5091,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5660 u100 100) u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3503,(R Z6876 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z605,(R Z4756 u100 100),(R Z7846 u52 52),Z605⟩,⟨(R (R Z1496 u94 94) u125 125),Z5213,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2463,(R Z5755 u114 114),Z2463,Z2463⟩,⟨Z3715,Z7062,Z3715,Z3715⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4888 u63 63) u112 112) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1787,(R Z5337 u120 120),Z1787,Z1787⟩,⟨(R u62 Z2781 62),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3980,(R Z7273 u75 75),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4045 u63 63) u127 127),(R Z7327 u83 83),(R u65 Z30 65)⟩,⟨Z883,(R Z4915 u114 114),Z883,Z883⟩,⟨(R (R Z1844 u44 44) u52 52),Z5377,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6031,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4309 u63 63) u127 127),(R Z7557 u44 44),(R u71 Z318 71)⟩,⟨Z1088,(R Z5018 u120 120),Z1088,Z1088⟩,⟨Z2033,(R (R Z5497 u114 114) u124 124),Z2033,Z2033⟩,⟨Z3357,Z6785,Z3357,Z3357⟩⟩,⟨⟨Z470,(R (R Z4620 u63 63) u127 127),(R Z7723 u44 44),Z470⟩,⟨Z1305,Z5144,Z1305,Z1305⟩,⟨Z2272,(R Z5698 u100 100),Z2272,Z2272⟩,⟨Z3581,Z6898,Z3581,Z3581⟩⟩,⟨⟨Z653,Z4802,Z653,Z653⟩,⟨(R Z1605 u127 127),(R (R Z5256 u100 100) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2584 u52 52),(R (R Z5785 u63 63) u127 127),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3778,(R Z7156 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4116 u124 124),(R Z7386 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z4938,Z943,Z943⟩,⟨Z1914,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R (R Z6695 u44 44) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4346 u114 114),(R (R Z7603 u52 52) u83 83),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5040 u112 112) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5540 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3417,(R Z6813 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z514,(R (R (R Z4689 u63 63) u114 114) u127 127),(R Z7789 u52 52),Z514⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5166 u114 114),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5724 u63 63) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3620,Z6940,Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4844 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5292 u112 112) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u83 83),(R (R Z5813 u63 63) u127 127),(R Z2662 u83 83),(R Z2662 u83 83)⟩,⟨Z3830,(R Z7199 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4176,Z7438,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,Z4957,Z1015,Z1015⟩,⟨Z1957,(R Z5429 u124 124),Z1957,Z1957⟩,⟨(R u121 Z3058 121),Z6743,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4415 u124 124),(R (R Z7625 u52 52) u83 83),(R u71 Z367 71)⟩,⟨Z1195,(R Z5061 u100 100),Z1195,Z1195⟩,⟨Z2131,(R Z5579 u124 124),Z2131,Z2131⟩,⟨Z3458,Z6855,Z3458,Z3458⟩⟩,⟨⟨Z583,Z4737,(R Z7823 u44 44),Z583⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R (R Z5191 u63 63) u120 120) u127 127),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2408,(R (R Z5741 u114 114) u124 124),Z2408,Z2408⟩,⟨Z3670,(R Z7020 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4867 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5315 u100 100),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2744,(R (R (R Z5837 u63 63) u124 124) u127 127),Z2744,Z2744⟩,⟨Z3874,(R Z7233 u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z289,(R Z4242 u120 120),(R Z7486 u52 52),Z289⟩,⟨Z1053,(R (R Z5000 u100 100) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5466 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z6763 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R Z436 u75 75),(R Z4548 u124 124),(R Z7676 u52 52),(R Z436 u75 75)⟩,⟨(R u57 Z1242 57),(R Z5103 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5666 u100 100) u114 114),Z2207,Z2207⟩,⟨Z3517,(R Z6880 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z623,(R Z4765 u120 120),(R Z7852 u52 52),Z623⟩,⟨(R u62 Z1509 62),(R Z5219 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5762 u114 114),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3722,(R Z7078 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4893 u63 63) u114 114) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1791,(R (R Z5356 u100 100) u112 112),Z1791,Z1791⟩,⟨(R u62 Z2789 62),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3990,(R Z7278 u75 75),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34139 ok34139)
