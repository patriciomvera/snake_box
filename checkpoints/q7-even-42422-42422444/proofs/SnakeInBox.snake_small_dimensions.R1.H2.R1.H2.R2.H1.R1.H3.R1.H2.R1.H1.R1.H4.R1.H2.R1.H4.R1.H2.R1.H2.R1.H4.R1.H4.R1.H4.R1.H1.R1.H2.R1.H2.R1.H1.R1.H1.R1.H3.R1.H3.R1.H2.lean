import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25784 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1035920281325846568) (lf 155659) (lf 155659)) (node (lf 11611234469) (lf 1026943868396666976) (lf 11611234469) (lf 11611234469)) (lf 5973401625) (lf 3293463)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 855758701897170952) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15369789603) (lf 3318163)) (node (node (lf 981886983818403986) (lf 1026920778652483638) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125358554316997) (lf 6493992586751244533782) (lf 125358554316997) (lf 125358554316997)) (lf 109412288167125515646877738) (lf 100065759117336)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (node (lf 6510223439) (lf 7674737351848366751806) (lf 6510223439) (lf 6510223439)) (lf 2023651) (lf 8486529180390187106332))) (node (node (node (lf 581639) (lf 8486322023603420708908) (lf 581639) (lf 581639)) (node (lf 26941055115281) (lf 1053968764695822438) (lf 26941055115281) (lf 26941055115281)) (lf 12765696389844703002650) (lf 3195179)) (node (node (lf 47832447000599) (lf 8265105214304626065460) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 6493920523659648335884) (lf 34638576050203) (lf 34638576050203)) (lf 125909249589412) (lf 3162479)) (node (node (lf 1319063) (lf 954865383637680186) (lf 1319063) (lf 1319063)) (node (lf 663623) (lf 8191210137324945391642) (lf 663623) (lf 663623)) (lf 7315693645) (lf 954846691940007960)) (node (node (lf 126456052383911) (lf 8486529206778466173004) (lf 126456052383911) (lf 126456052383911)) (node (lf 5839151123) (lf 999910174259609674) (lf 5839151123) (lf 5839151123)) (lf 8523800679) (lf 774711502937882664))) (node (node (node (lf 13691486349) (lf 8633995055385167888428) (lf 13691486349) (lf 13691486349)) (node (lf 12282405043) (lf 936836691275677728) (lf 12282405043) (lf 12282405043)) (lf 69825498701911) (lf 3309881)) (node (node (lf 1253401) (lf 1035926878395613236) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 7231844329804901122060) (lf 34638576148527) (lf 34638576148527)) (lf 135805189808295) (lf 3441021)) (node (node (lf 10805813401) (lf 126457528238156) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 7231979450987862016036) (lf 58829979639883) (lf 58829979639883)) (lf 140203907735783) (lf 1143997876692516888)) (node (node (lf 97318121824421) (lf 981901275053113428) (lf 97318121824421) (lf 97318121824421)) (lf 12544308434414017740820) (lf 1007723) (lf 8633913988392851816488))) (node (node (node (lf 1812127763) (lf 8634103141776224976940) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 5682263782215928414216) (lf 99517816152213) (lf 99517816152213)) (lf 53332690018337) (lf 3490125)) (node (node (lf 720660063086346376) (lf 139650191573046) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 6125012668180596998164) (lf 15235342531) (lf 15235342531)) (lf 8121098341) (lf 14227767303)) (node (node (lf 12013887651) (lf 126458199326806) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 855777393594843178) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16175186096) (lf 117658213859356)) (node (node (lf 129205167022243) (lf 8486529212276024311894) (lf 129205167022243) (lf 129205167022243)) (lf 103367511432038389123694614) (lf 3195139) (lf 8265096200508301541416)))) (node (node (node (node (lf 1335443) (lf 1080956277599633448) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 1053965466160939104) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287332377) (lf 3490077)) (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623157) (lf 7674737322161552801800) (lf 8120623157) (lf 8120623157)) (lf 15772442819) (lf 3440993)) (node (node (lf 15944730714125) (lf 1053942376416755766) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 7305766419586253045782) (lf 56630687948871) (lf 56630687948871)) (lf 130857656139978) (lf 112160387203096)) (node (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096337) (lf 936853182003937342) (lf 7584096337) (lf 7584096337)) (lf 1859763) (lf 1035913684256079900))) (node (node (node (lf 1245321) (lf 9371783753541599313964) (lf 1245321) (lf 1245321)) (node (lf 11215841098488869093392) (lf 1144042956669255786) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610245001371) (lf 3457325)) (node (node (lf 10256777044238822162438) (lf 8265123228703135580212) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325099) (lf 7453151215494289850380) (lf 12819325099) (lf 12819325099)) (lf 6913024039) (lf 3408241)) (node (node (lf 1564827) (lf 9371927876426256826426) (lf 1564827) (lf 1564827)) (node (lf 581641) (lf 738678305724858400) (lf 581641) (lf 581641)) (lf 62129856929895) (lf 963853891194765336)) (node (node (lf 2751782949) (lf 9371972922318135263308) (lf 2751782949) (lf 2751782949)) (lf 14295916739) (lf 7986798647) (lf 8486313014205142695976))) (node (node (node (lf 385041) (lf 8486457131592242069548) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 104461457096766) (lf 12550856883) (lf 12550856883)) (lf 123710025195735) (lf 3473723)) (node (node (lf 1677910025) (lf 1144013269855305780) (lf 1677910025) (lf 1677910025)) (node (lf 12819325111) (lf 765688908372852748) (lf 12819325111) (lf 12819325111)) (lf 1108012517094375590) (lf 3359103)) (node (node (lf 123156108116120) (lf 117661971955796) (lf 123156108116120) (lf 123156108116120)) (node (lf 129207314784459) (lf 792724799788285990) (lf 129207314784459) (lf 129207314784459)) (lf 139654084813034) (lf 8486258964412544385052)) (node (node (lf 792726454291169416) (lf 8486529211176512684116) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295908500) (lf 2089087) (lf 117659019165736))) (node (node (node (lf 14161191059) (lf 9371981911925203976236) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 5903633718300100444168) (lf 4228309031) (lf 4228309031)) (lf 1585320401054597152) (lf 3490133)) (node (node (lf 87971199090824) (lf 8265096208204882935862) (lf 87971199090824) (lf 87971199090824)) (node (lf 1613893) (lf 7231844334202947633172) (lf 1613893) (lf 1613893)) (lf 827433) (lf 6198808653873847435288)) (node (node (lf 29140078338083) (lf 125358956118106) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912724033677) (lf 891806190613872682) (lf 114912724033677) (lf 114912724033677)) (lf 958563) (lf 126454307012636)) (node (node (lf 1053944578930204834) (lf 1080981566367072342) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1108007568553951382) (lf 3227913) (lf 8486466136592473571368)))) (node (node (node (node (lf 872488965) (lf 7527082324569524437036) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 8855473108646722584676) (lf 7449485359) (lf 7449485359)) (lf 8120967257) (lf 3244321)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557105689) (lf 8191291192222633558024) (lf 3557105689) (lf 3557105689)) (lf 7315693667) (lf 3375461)) (node (node (lf 1279039888305586188) (lf 123157785346106) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15436669122) (lf 999881586957287446) (lf 15436669122) (lf 15436669122)) (lf 1071985919098699946) (lf 126454038577176)) (node (node (lf 88859811120685952352403462) (lf 17046683768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15034097868) (lf 7674737355146901635140) (lf 15034097868) (lf 15034097868)) (lf 958565) (lf 1144000075715772444))) (node (node (node (lf 221195) (lf 123156845821996) (lf 221195) (lf 221195)) (node (lf 11879678120) (lf 738667312957390860) (lf 11879678120) (lf 11879678120)) (lf 122060489179290) (lf 3309873)) (node (node (lf 12282175639) (lf 8412724202890844700724) (lf 12282175639) (lf 12282175639)) (node (lf 1532085) (lf 8781316788803793485836) (lf 1532085) (lf 1532085)) (lf 56631493189671) (lf 3506547)) (node (node (lf 1827007) (lf 1026922977675739194) (lf 1827007) (lf 1827007)) (node (lf 5973254153) (lf 7305766425083811184672) (lf 5973254153) (lf 5973254153)) (lf 69826572574767) (lf 9371927857734559154200)) (node (node (lf 3288670247) (lf 1053954471044661324) (lf 3288670247) (lf 3288670247)) (lf 14430134419) (lf 17114783927) (lf 100066832859176))) (node (node (node (lf 2214731789) (lf 8412697176895033917484) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 108859906261062) (lf 12550824083) (lf 12550824083)) (lf 15101321431) (lf 3244351)) (node (node (lf 1677893641) (lf 117659958689846) (lf 1677893641) (lf 1677893641)) (node (lf 139650796044470) (lf 8191210129628363997196) (lf 139650796044470) (lf 139650796044470)) (lf 843877) (lf 3473791)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 128657491853515) (lf 882796792335859750) (lf 128657491853515) (lf 128657491853515)) (lf 7584211053) (lf 8633850931400998748188)) (node (node (lf 96768365985928) (lf 9371972926716181774420) (lf 96768365985928) (lf 96768365985928)) (lf 1761367) (lf 14093884496544902398014) (lf 126455112319016))) (node (node (node (lf 14161240211) (lf 1080958476622889004) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 720650713075810312) (lf 100617327796375) (lf 100617327796375)) (lf 15101198496) (lf 3424599)) (node (node (lf 10537361555) (lf 8412679167994082541622) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 7231979442191768993812) (lf 55531042086981) (lf 55531042086981)) (lf 991273) (lf 92369177608216)) (node (node (lf 55528894341157) (lf 126458870415456) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362968211596) (lf 855780692129726512) (lf 114362968211596) (lf 114362968211596)) (lf 974899) (lf 139648446742556)) (node (node (lf 26941055131661) (lf 1026940569861783642) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348821) (lf 3162383) (lf 8486511172588747358248)))) (node (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 9371999957110039068772) (lf 4228243495) (lf 4228243495)) (lf 1794139) (lf 3260711)) (node (node (lf 954862087250813074) (lf 8265096207105371308084) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1405152774043533336) (lf 5903624713299868942348) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 107598678076771388835266596) (lf 3539301)) (node (node (lf 88521223348365) (lf 12483231802) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 8191093043734633545754) (lf 5436399685) (lf 5436399685)) (lf 7315742765) (lf 7822338305145354944536)) (node (node (lf 127005875298467) (lf 963882478497087564) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 936857580050448454) (lf 1728595) (lf 1728595)) (lf 8523817079) (lf 94569274638376))) (node (node (node (lf 42334217805837) (lf 131952938975276) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 82471224541206) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 3506485)) (node (node (lf 14429642899) (lf 8634103146174271488052) (lf 14429642899) (lf 14429642899)) (node (lf 1482909) (lf 6125012663782550487052) (lf 1482909) (lf 1482909)) (lf 127008828350631) (lf 3219847)) (node (node (lf 53328528777233) (lf 1080966173204283450) (lf 53328528777233) (lf 53328528777233)) (node (lf 729097) (lf 747687704002871332) (lf 729097) (lf 729097)) (lf 110620845065368920025317422) (lf 1026904285978066968)) (node (node (lf 2751766537) (lf 8265105231896812109908) (lf 2751766537) (lf 2751766537)) (lf 1744981) (lf 1144050110474928310) (lf 8633895973994342301736))) (node (node (node (lf 3288604689) (lf 8486511174787770613804) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 5460866824533992112136) (lf 3557072917) (lf 3557072917)) (lf 17114587355) (lf 3547567)) (node (node (lf 5972893705) (lf 126456051843126) (lf 5972893705) (lf 5972893705)) (node (lf 14161584323) (lf 999876089399148556) (lf 14161584323) (lf 14161584323)) (lf 7584145449) (lf 10200743947)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (node (lf 59928551710733) (lf 999890383050309670) (lf 59928551710733) (lf 59928551710733)) (lf 7583965233) (lf 819740902141902876)) (node (node (lf 90067113590792198824411146) (lf 1080980466855444564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232641372183) (lf 140204243271902) (lf 139649252048936))) (node (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 792708307113869320) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181492323) (lf 3440987)) (node (node (lf 12550627475) (lf 8412724203990356328502) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 999880487445659668) (lf 125908377247941) (lf 125908377247941)) (lf 61030076801099) (lf 94568200896536)) (node (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 7453367415764194721854) (lf 7449731147) (lf 7449731147)) (lf 811091) (lf 8634058096983858167836)) (node (node (lf 11068532857727317475340) (lf 1080983765390327898) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6510288983) (lf 3293455) (lf 8855464068462118993960))))) (node (node (node (node (node (lf 286731) (lf 9371981909726180720680) (lf 286731) (lf 286731)) (node (lf 11879686309) (lf 9371972933313251541088) (lf 11879686309) (lf 11879686309)) (lf 66526426882073) (lf 3326231)) (node (node (lf 46732801122309) (lf 119858847760436) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 8781505937789120135176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772475619) (lf 3342687)) (node (node (lf 1286173) (lf 9371972910223507357750) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8191093041535610290198) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 8412535036313332006936)) (node (node (lf 810742502202319010) (lf 128658296356966) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6510223437) (lf 891817185730150462) (lf 6510223437) (lf 6510223437)) (lf 2023635) (lf 8634103132980131954716))) (node (node (node (lf 2751668233) (lf 8633895976193365557292) (lf 2751668233) (lf 2751668233)) (node (lf 62125695672361) (lf 1080990362460094566) (lf 62125695672361) (lf 62125695672361)) (lf 12765696389844702937114) (lf 3244331)) (node (node (lf 10256632912558071889926) (lf 8412679166894570913844) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909034) (lf 7010429357724455305228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 125909249589412) (lf 3285391)) (node (node (lf 1564833) (lf 963872582892437562) (lf 1564833) (lf 1564833)) (node (lf 5436399625) (lf 8781505947684724785178) (lf 5436399625) (lf 5436399625)) (lf 7315693613) (lf 8043744270026546003992)) (node (node (lf 126456052375714) (lf 8634103159368411021388) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107586627) (lf 999913472794493008) (lf 6107586627) (lf 6107586627)) (lf 8523800663) (lf 9371720700947792756776))) (node (node (node (lf 13691617421) (lf 8855355984270085161004) (lf 13691617421) (lf 13691617421)) (node (lf 12550840499) (lf 87968782680096) (lf 12550840499) (lf 12550840499)) (lf 69825364451415) (lf 3359035)) (node (node (lf 1677910037) (lf 1053941276905127988) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 720652912099065868) (lf 69823216705591) (lf 69823216705591)) (lf 1108016365720846534) (lf 3473789)) (node (node (lf 15100813469) (lf 128656551526476) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 7674755351953225105444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485287) (lf 6346436651858344083484)) (node (node (lf 92919941079177) (lf 8412724220483030745172) (lf 92919941079177) (lf 92919941079177)) (lf 12544308436063486509076) (lf 1007707) (lf 837761897721184296))) (node (node (node (lf 10134659219) (lf 8855464070661142249516) (lf 10134659219) (lf 10134659219)) (node (lf 12148056213) (lf 5903624711100845686792) (lf 12148056213) (lf 12148056213)) (lf 53332689952801) (lf 3375445)) (node (node (lf 87971199107220) (lf 8412634131997808754742) (lf 87971199107220) (lf 87971199107220)) (node (lf 14161633475) (lf 7231817312605183361044) (lf 14161633475) (lf 14161633475)) (lf 925797) (lf 14227767307)) (node (node (lf 15235113123) (lf 128657222615126) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8781505956480817807402) (lf 114912724082885) (lf 114912724082885)) (lf 132507124760752) (lf 119857237147676)) (node (node (lf 102266125508770) (lf 1026938370838528086) (lf 102266125508770) (lf 102266125508770)) (lf 118211661586583) (lf 3227907) (lf 8486457129393218813992)))) (node (node (node (node (lf 1597587) (lf 1144006672785539112) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1080987063925211232) (lf 3288719403) (lf 3288719403)) (lf 8120901717) (lf 3522845)) (node (node (lf 117108525670547) (lf 128654940913716) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691323417) (lf 891787498916200456) (lf 3691323417) (lf 3691323417)) (lf 15772442787) (lf 3490145)) (node (node (lf 18143888187405) (lf 1080963974181027894) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 855766398478565398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857656139946) (lf 116558433779736)) (node (node (lf 88859811084653856798556166) (lf 15704457322) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223377) (lf 8781587032269226901566) (lf 6510223377) (lf 6510223377)) (lf 1728691) (lf 1053928082765594652))) (node (node (node (lf 1376393) (lf 112161729380396) (lf 1376393) (lf 1376393)) (node (lf 11216124826914795094032) (lf 1144046255204139120) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 120410684874907) (lf 3178801)) (node (node (lf 10268893331) (lf 8412697181293080428596) (lf 10268893331) (lf 10268893331)) (node (lf 12550824107) (lf 7674512144379207122956) (lf 12550824107) (lf 12550824107)) (lf 7449927751) (lf 3482023)) (node (node (lf 1826971) (lf 8412724206189379584058) (lf 1826971) (lf 1826971)) (node (lf 663621) (lf 765699903489130528) (lf 663621) (lf 663621)) (lf 69826572574827) (lf 9371909843336049639448)) (node (node (lf 22542605918217) (lf 8634112166567665778764) (lf 22542605918217) (lf 22542605918217)) (lf 14295916691) (lf 7986667575) (lf 8855247895680004816936))) (node (node (node (lf 385035) (lf 954857687056285740) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 999903578733396030) (lf 12282388643) (lf 12282388643)) (lf 140202833862875) (lf 3506491)) (node (node (lf 48929945346057) (lf 837769594302578742) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200551866551) (lf 792710506137124876) (lf 140200551866551) (lf 140200551866551)) (lf 1108016365720617126) (lf 3383707)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 7231979452087373643814) (lf 129207314768067) (lf 129207314768067)) (lf 139654084813030) (lf 8633832917002489233436)) (node (node (lf 96768366002340) (lf 8634103163766457532500) (lf 96768366002340) (lf 96768366002340)) (lf 117112082825364) (lf 69826438225983) (lf 119858042454056))) (node (node (node (lf 10403111059) (lf 8855491092258906521644) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 7010438362724686807048) (lf 4228309015) (lf 4228309015)) (lf 15101313232) (lf 3539285)) (node (node (lf 1269787) (lf 8412670160794827784246) (lf 1269787) (lf 1269787)) (node (lf 5704884293) (lf 720657310145576980) (lf 5704884293) (lf 5704884293)) (lf 991345) (lf 85772107743256)) (node (node (lf 29140078370853) (lf 14630715482) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362968260804) (lf 7674755355251759988778) (lf 114362968260804) (lf 114362968260804)) (lf 958547) (lf 128653330300956)) (node (node (lf 128655344099490) (lf 1144031961552978006) (lf 128655344099490) (lf 128655344099490)) (lf 1108003719927611542) (lf 3293449) (lf 963862687287787560)))) (node (node (node (node (lf 2483101701) (lf 8412526040109193527340) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1035953266674679908) (lf 3154468903) (lf 3154468903)) (lf 6510288921) (lf 3277089)) (node (node (lf 117110136348821) (lf 8412634130898297126964) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606761) (lf 999873890375893000) (lf 8120606761) (lf 8120606761)) (lf 6778806341) (lf 3424613)) (node (node (lf 88521223397517) (lf 125356808634426) (lf 88521223397517) (lf 88521223397517)) (node (lf 126458200121538) (lf 6125039693076896153626) (lf 126458200121538) (lf 126458200121538)) (lf 7584194667) (lf 131951596797976)) (node (node (lf 100616656707747) (lf 8486457149184428113996) (lf 100616656707747) (lf 100616656707747)) (node (lf 16107839692) (lf 891820484265033796) (lf 16107839692) (lf 16107839692)) (lf 958549) (lf 6641602578033813061672))) (node (node (node (lf 352267) (lf 125355869110316) (lf 352267) (lf 352267)) (node (lf 131953275011240) (lf 855760903269236748) (lf 131953275011240) (lf 131953275011240)) (lf 120410617757850) (lf 3375413)) (node (node (lf 14429659287) (lf 8634085131775761973300) (lf 14429659287) (lf 14429659287)) (node (lf 1532077) (lf 6051207673089068548108) (lf 1532077) (lf 1532077)) (lf 61029808136231) (lf 3252619)) (node (node (lf 999903581619568790) (lf 1035930176930496570) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 565257) (lf 855771896036704288) (lf 565257) (lf 565257)) (lf 69826438324327) (lf 1008889887468552216)) (node (node (lf 2751782921) (lf 1080976068808933452) (lf 2751782921) (lf 2751782921)) (lf 14698569923) (lf 16577781975) (lf 7527091329569755938856))) (node (node (node (lf 2214731785) (lf 8634058105779951190060) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 114357464399952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 17114603743) (lf 3277119)) (node (node (lf 5972893717) (lf 119858981978166) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 8781505939988143390732) (lf 5033746499) (lf 5033746499)) (lf 6913040425) (lf 3506559)) (node (node (lf 11208532131) (lf 128657088397396) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995074) (lf 891803991590617126) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584211025) (lf 98966515908636)) (node (node (lf 1400875) (lf 8634112170965712289876) (lf 1400875) (lf 1400875)) (lf 52232775721031) (lf 14093884496544365527102) (lf 128654135607336))) (node (node (node (lf 7748434236364146507923) (lf 1144008871808794668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 738665111585325064) (lf 105015642742935) (lf 105015642742935)) (lf 1859683) (lf 3490135)) (node (node (lf 14698127515) (lf 963870383869182006) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289283) (lf 855765298966937620) (lf 117111747289283) (lf 117111747289283)) (lf 1925227) (lf 7895963151853741735960)) (node (node (lf 95119098552483) (lf 128657893703776) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 882802289893998640) (lf 6376005711) (lf 6376005711)) (lf 1007715) (lf 954848890963263516)) (node (node (lf 24741897609229) (lf 1035947769116541018) (lf 24741897609229) (lf 24741897609229)) (lf 5973401685) (lf 3211535) (lf 8634085125178692206632)))) (node (node (node (node (lf 73735) (lf 7527091331768779194412) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1080989262948466788) (lf 7449468967) (lf 7449468967)) (lf 52232909905995) (lf 3309863)) (node (node (lf 954862087519248530) (lf 8412670159695316156468) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1405189058061565976) (lf 6051198665889813790732) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 125909316706469) (lf 3359083)) (node (node (lf 10805813389) (lf 8412634134196832010298) (lf 10805813389) (lf 10805813389)) (node (lf 5973270597) (lf 765696604954247194) (lf 5973270597) (lf 5973270597)) (lf 7584194661) (lf 918817894920978456)) (node (node (lf 100066833784994) (lf 981896877006602316) (lf 100066833784994) (lf 100066833784994)) (node (lf 5839167571) (lf 8191291226307494019142) (lf 5839167571) (lf 5839167571)) (lf 8121147495) (lf 8043555127638289121320))) (node (node (node (lf 80999653353768227677749252) (lf 11543707692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 891797396467007514) (lf 3691421747) (lf 3691421747)) (lf 53332690034767) (lf 3522869)) (node (node (lf 118209782145171) (lf 1026919679140855860) (lf 118209782145171) (lf 118209782145171)) (node (lf 1417373) (lf 7231817308207136849932) (lf 1417373) (lf 1417373)) (lf 135805726941383) (lf 3375485)) (node (node (lf 1297054836503805968) (lf 1144016568390189114) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1663051) (lf 8191102056431446442020) (lf 1663051) (lf 1663051)) (lf 110621361578709332299202606) (lf 1035911485232824344)) (node (node (lf 3288670217) (lf 8486466160781729382484) (lf 3288670217) (lf 3288670217)) (lf 46734814781461) (lf 991351) (lf 819747499211669544))) (node (node (node (lf 5436088337) (lf 8634085127377715462188) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 5682227753418909384712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 17114587351) (lf 3211591)) (node (node (lf 84122774184073) (lf 128655075131446) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235326147) (lf 5903633724897170210836) (lf 15235326147) (lf 15235326147)) (lf 991335) (lf 11274616843)) (node (node (lf 11476983971) (lf 119861129461846) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 792726998811541546) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13577312605488510795824) (lf 102265050841116)) (node (node (lf 90068884478223274941366282) (lf 1144030862041350228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 103367511432038939215151174) (lf 140204243271870) (lf 8486421100596199784488))) (node (node (node (lf 46731190542357) (lf 837768494790950964) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7231979435594699227144) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15504023779) (lf 3473755)) (node (node (lf 14698111123) (lf 1008906380142968886) (lf 14698111123) (lf 14698111123)) (node (lf 116561924366530) (lf 6272586621870053474326) (lf 116561924366530) (lf 116561924366530)) (lf 61030076604459) (lf 774702706844860440)) (node (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 7674728344649111994430) (lf 7449731143) (lf 7449731143)) (lf 811059) (lf 981870488727535644)) (node (node (lf 11068532859376786243596) (lf 1144034160576233562) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 66526963769431) (lf 3162391) (lf 1026913082071089192))))) (node (node (node (node (node (lf 286739) (lf 1053934679835361320) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 8634112177562782056544) (lf 97318390243469) (lf 97318390243469)) (lf 6510288981) (lf 3440925)) (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421737) (lf 7305793433487435923464) (lf 3691421737) (lf 3691421737)) (lf 15504007363) (lf 3375457)) (node (node (lf 18143888236565) (lf 8634112154473037873206) (lf 18143888236565) (lf 18143888236565)) (node (lf 6912925767) (lf 747680007421476886) (lf 6912925767) (lf 6912925767)) (lf 131407411765419) (lf 819738703118647320)) (node (node (lf 1026915284316102818) (lf 131956831289446) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7583965261) (lf 8191246185913173721150) (lf 7583965261) (lf 7583965261)) (lf 2023603) (lf 1026906485001322524))) (node (node (node (lf 79790579942186610048679940) (lf 819749698234925100) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695672337) (lf 1144040757646000230) (lf 62125695672337) (lf 62125695672337)) (lf 12765696388194831515674) (lf 3326251)) (node (node (lf 10256777027746147745798) (lf 963869284357554228) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957909018) (lf 7231790286609372577804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369535652) (lf 3309935)) (node (node (lf 1826977) (lf 8634058113476532584506) (lf 1826977) (lf 1826977)) (node (lf 729159) (lf 882790195266093082) (lf 729159) (lf 729159)) (lf 7315497005) (lf 8265105198911463276568)) (node (node (lf 1384489) (lf 8855464088253328293964) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 1071978764487606360) (lf 14430150867) (lf 14430150867)) (lf 8523800631) (lf 6862999535715749363752))) (node (node (node (lf 112161730035853) (lf 918828890037256236) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170915) (lf 855777395541000234) (lf 12148170915) (lf 12148170915)) (lf 12913153249393756520526) (lf 3391803)) (node (node (lf 18143619768329) (lf 9371999930721760002100) (lf 18143619768329) (lf 18143619768329)) (node (lf 1432179320012849198) (lf 738667310608580620) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1108016365720846502) (lf 3506557)) (node (node (lf 15100813465) (lf 13691191372) (lf 15100813465) (lf 15100813465)) (node (lf 120410282221763) (lf 8191291207615796346916) (lf 120410282221763) (lf 120410282221763)) (lf 1144046262788374758) (lf 6715371533333206204444)) (node (node (lf 97318121824393) (lf 1008922872817385556) (lf 97318121824393) (lf 97318121824393)) (lf 117112149942421) (lf 1007675) (lf 112161460944936))) (node (node (node (lf 10403094675) (lf 1026915281094344748) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 7010429355525432049672) (lf 99517749035156) (lf 99517749035156)) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 84122707067016) (lf 8633995060882726027318) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235375299) (lf 693635712381304852) (lf 15235375299) (lf 15235375299)) (lf 991333) (lf 983047)) (node (node (lf 8338730055520019054755) (lf 14362280022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7305793452179133595690) (lf 114912724082829) (lf 114912724082829)) (lf 16174940336) (lf 123155772080156)) (node (node (lf 128654404575394) (lf 1035945570093285462) (lf 128654404575394) (lf 128654404575394)) (lf 1108007568553951430) (lf 3318163) (lf 954855488033030184)))) (node (node (node (node (lf 1597603) (lf 6715425585324827770924) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1144037459111116896) (lf 3288719399) (lf 3288719399)) (lf 5973385241) (lf 3178785)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623145) (lf 8191246156226359771144) (lf 8120623145) (lf 8120623145)) (lf 8634112179769926238370) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 1144014369366933558) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023044291) (lf 8191210135125922136086) (lf 127008023044291) (lf 127008023044291)) (lf 130857655943338) (lf 117657945423896)) (node (node (lf 88859811120682653817520134) (lf 139653681234026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353741) (lf 999903577189843006) (lf 132506252353741) (lf 132506252353741)) (lf 135255098540210) (lf 9371999917527620468764))) (node (node (node (lf 11275534473) (lf 116559775957036) (lf 11275534473) (lf 11275534473)) (node (lf 11216124826914660876304) (lf 720652914045222924) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 122060489244874) (lf 3244337)) (node (node (lf 100615582834835) (lf 8634058110177997701172) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550758555) (lf 666609716570521612) (lf 12550758555) (lf 12550758555)) (lf 7449927719) (lf 3359091)) (node (node (lf 1564823) (lf 1008908579166224442) (lf 1564823) (lf 1564823)) (node (lf 5436383241) (lf 792721501253402656) (lf 5436383241) (lf 5436383241)) (lf 69826572574823) (lf 8265123213309972791320)) (node (node (lf 3288670247) (lf 1035940072535146572) (lf 3288670247) (lf 3288670247)) (lf 14698602707) (lf 17114783975) (lf 810740299956912168))) (node (node (node (lf 9961593105863934033926) (lf 8486466138791496826924) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12282388627) (lf 1071961172771455038) (lf 12282388627) (lf 12282388627)) (lf 15101321435) (lf 3522875)) (node (node (lf 5972893719) (lf 112162400469046) (lf 5972893719) (lf 5972893719)) (node (lf 17114325179) (lf 7231979437793722482700) (lf 17114325179) (lf 17114325179)) (lf 9076870067985174806694) (lf 3408255)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 7305766428382346068006) (lf 119860459299010) (lf 119860459299010)) (lf 139654017663206) (lf 756690507358601244)) (node (node (lf 92919873962120) (lf 8855464092651374805076) (lf 92919873962120) (lf 92919873962120)) (lf 117112082825364) (lf 14093884496544902529118) (lf 123156577386536))) (node (node (node (lf 14161207443) (lf 1053936878858616876) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 675614716802023432) (lf 3691307031) (lf 3691307031)) (lf 15101313184) (lf 3359063)) (node (node (lf 32437539397651) (lf 8486457137089800208438) (lf 32437539397651) (lf 32437539397651)) (node (lf 6778626117) (lf 7231862348601457147924) (lf 6778626117) (lf 6778626117)) (lf 8121098281) (lf 8855139800492854706200)) (node (node (lf 55528357437477) (lf 139652607492186) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260748) (lf 999892582073565226) (lf 114362968260748) (lf 114362968260748)) (lf 974947) (lf 131951865233436)) (node (node (lf 1417261) (lf 1008926171352268890) (lf 1417261) (lf 1417261)) (lf 1108007568553853078) (lf 3178765) (lf 8486484150990983086120)))) (node (node (node (node (lf 4630585349) (lf 8633886968994110799916) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 8855491123045232099428) (lf 4228243499) (lf 4228243499)) (lf 66526963769369) (lf 3211559)) (node (node (lf 810733705035423890) (lf 8633995059783214399540) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120606745) (lf 5534689831825006821388) (lf 8120606745) (lf 8120606745)) (lf 7315693637) (lf 3457381)) (node (node (lf 10805813403) (lf 126456320278586) (lf 10805813403) (lf 10805813403)) (node (lf 15436792007) (lf 7231844337501482516506) (lf 15436792007) (lf 15436792007)) (lf 7315742821) (lf 10201530392)) (node (node (lf 127004935774371) (lf 8855392030659290234956) (lf 127004935774371) (lf 127004935774371)) (node (lf 131956429430988) (lf 936856480538820676) (lf 131956429430988) (lf 131956429430988)) (lf 958517) (lf 6715389554328785485864))) (node (node (node (lf 614411) (lf 126455380754476) (lf 614411) (lf 614411)) (node (lf 16107577516) (lf 936825696562053132) (lf 16107577516) (lf 16107577516)) (lf 999919527894007962) (lf 3424565)) (node (node (lf 118209782161559) (lf 1008905280631341108) (lf 118209782161559) (lf 118209782161559)) (node (lf 1532061) (lf 6272568601973985820684) (lf 1532061) (lf 1532061)) (lf 131407143526599) (lf 3449251)) (node (node (lf 1318945) (lf 1053944575440011322) (lf 1318945) (lf 1318945)) (node (lf 729169) (lf 8781505950983259668512) (lf 729169) (lf 729169)) (lf 69826438291535) (lf 9371954879332323426328)) (node (node (lf 335911) (lf 1144026463994839116) (lf 335911) (lf 335911)) (lf 14698569875) (lf 16577781943) (lf 8264961092519480180776))) (node (node (node (lf 3288473609) (lf 981879284820557868) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 999913474338046032) (lf 1482805) (lf 1482805)) (lf 140202699612375) (lf 3309887)) (node (node (lf 2214797321) (lf 123157516910646) (lf 2214797321) (lf 2214797321)) (node (lf 13356277955) (lf 882782498684698636) (lf 13356277955) (lf 13356277955)) (lf 8121098343) (lf 3539327)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (node (lf 128657491845314) (lf 8191246172719034187814) (lf 128657491845314) (lf 128657491845314)) (lf 7584210993) (lf 810733702887145500)) (node (node (lf 58827831877675) (lf 1035944470581657684) (lf 58827831877675) (lf 58827831877675)) (lf 52232775720983) (lf 140204310388959) (lf 131952670539816))) (node (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 6494001586253917896712) (lf 135802505322663) (lf 135802505322663)) (lf 6913040483) (lf 3359067)) (node (node (lf 120407060603027) (lf 9371909859828724056118) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 8191210134026410508308) (lf 125907840311491) (lf 125907840311491)) (lf 61030211084331) (lf 8486258962213521129496)) (node (node (lf 99517145063587) (lf 15033368672) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 999895880608448560) (lf 7449747535) (lf 7449747535)) (lf 1007699) (lf 8043744272225569259548)) (node (node (lf 26941055082509) (lf 1053962167626055770) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882133) (lf 3244303) (lf 1008898683561574440)))) (node (node (node (node (lf 188423) (lf 7896026213243641315372) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 9372026978707803340900) (lf 7449600047) (lf 7449600047)) (lf 52232909840411) (lf 3326247)) (node (node (lf 954862087519273109) (lf 954862085102796852) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1405189058061467672) (lf 6124985642184786214924) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 15369781444) (lf 3391851)) (node (node (lf 720662262378037388) (lf 9371864826031473524794) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581701) (lf 7231979445490303877146) (lf 581701) (lf 581701)) (lf 7584194637) (lf 8265096191712208519192)) (node (node (lf 126455112851618) (lf 8412724216084984234060) (lf 126455112851618) (lf 126455112851618)) (node (lf 6107603027) (lf 999907975236354118) (lf 6107603027) (lf 6107603027)) (lf 8121147479) (lf 8264916056523206393896))) (node (node (node (lf 81000833945388945089052676) (lf 139649520484396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 936833392740794394) (lf 3959857203) (lf 3959857203)) (lf 69825498701915) (lf 3227961)) (node (node (lf 14429905047) (lf 9371972909123995729972) (lf 14429905047) (lf 14429905047)) (node (lf 102266662387868) (lf 693631314334793740) (lf 102266662387868) (lf 102266662387868)) (lf 135805726941351) (lf 3391869)) (node (node (lf 10625756950164750401552) (lf 116561923440716) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 58829174317131) (lf 765702102512386084) (lf 58829174317131) (lf 58829174317131)) (lf 132507192090855) (lf 1053925883742339096)) (node (node (lf 401449) (lf 963886876543598676) (lf 401449) (lf 401449)) (lf 12544308436063486623812) (lf 991321) (lf 102265856147496))) (node (node (node (lf 1204243) (lf 1008900882584829996) (lf 1204243) (lf 1204243)) (node (lf 12148170917) (lf 5903588682303826657288) (lf 12148170917) (lf 12148170917)) (lf 1144037465621479638) (lf 3195211)) (node (node (lf 88520954929289) (lf 131953610063926) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624729795) (lf 7010438369321756573716) (lf 13624729795) (lf 13624729795)) (lf 8121016361) (lf 12080021515)) (node (node (lf 12013854883) (lf 123159664394326) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 7231979454286396899370) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507191877809) (lf 9371783744745506291740)) (node (node (lf 129204227498147) (lf 981902374564741206) (lf 129204227498147) (lf 129204227498147)) (lf 103367511432038939215151126) (lf 140204243140798) (lf 918826691014000680))) (node (node (node (lf 46732801155093) (lf 112162266251316) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 7305766411889671651336) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15772459235) (lf 3490139)) (node (node (lf 14698373275) (lf 8634103147273783115830) (lf 14698373275) (lf 14698373275)) (node (lf 125358017388738) (lf 720658409657204758) (lf 125358017388738) (lf 125358017388738)) (lf 109412288176133265261609034) (lf 98966247473176)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449862223) (lf 882809986475393086) (lf 7449862223) (lf 7449862223)) (lf 679987) (lf 8634085118581622439964)) (node (node (lf 97318390292645) (lf 8486529217773582450784) (lf 97318390292645) (lf 97318390292645)) (lf 53332287348761) (lf 3227927) (lf 8634112146776456478760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371999924124690235432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 1035951067651424352) (lf 11611185293) (lf 11611185293)) (lf 66526963769429) (lf 3473693)) (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421721) (lf 882780299661443080) (lf 3691421721) (lf 3691421721)) (lf 15504007331) (lf 3408225)) (node (node (lf 18143888236557) (lf 1035927977907241014) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 6494019608349008805910) (lf 56630687883331) (lf 56630687883331)) (lf 129207851638955) (lf 837753101628162072)) (node (node (lf 1026919682631049378) (lf 15436021862) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192781) (lf 8781541996272953114686) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 8634112140179386712092))) (node (node (node (lf 11275534473) (lf 837764096744439852) (lf 11275534473) (lf 11275534473)) (node (lf 62125695639569) (lf 1080992561483350122) (lf 62125695639569) (lf 62125695639569)) (lf 122610245066955) (lf 3375405)) (node (node (lf 10256777044238889312262) (lf 9371909858729212428340) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11585104749883086422042) (lf 7305577262904345001996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1892455) (lf 3342703)) (node (node (lf 1269911) (lf 981886981401952314) (lf 1269911) (lf 1269911)) (node (lf 5973270537) (lf 999883785980543002) (lf 5973270537) (lf 5973270537)) (lf 1957999) (lf 8486466127796380549144)) (node (node (lf 26940786663461) (lf 1026932873280389196) (lf 26940786663461) (lf 26940786663461)) (lf 14698586323) (lf 7986798679) (lf 98967321215016))) (node (node (node (lf 112161730035853) (lf 8412670155297269645356) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170899) (lf 936853183950094398) (lf 12148170899) (lf 12148170899)) (lf 12913288357382577635406) (lf 3440955)) (node (node (lf 2214797335) (lf 1080962874669400116) (lf 2214797335) (lf 2214797335)) (node (lf 1432213954964668462) (lf 7305676342096147333132) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 1071983720075411622) (lf 3539325)) (node (node (lf 123705863938201) (lf 139651667968076) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206375243971) (lf 999889283538681892) (lf 129206375243971) (lf 129206375243971)) (lf 131957436268774) (lf 92369446043676)) (node (node (lf 97318121808009) (lf 9371954912317672259668) (lf 97318121808009) (lf 97318121808009)) (lf 14295908548) (lf 208915397509228) (lf 116559507521576))) (node (node (node (lf 12013707411) (lf 1035922480349102124) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 666607517547266056) (lf 1499191) (lf 1499191)) (lf 1585320401457315872) (lf 3424597)) (node (node (lf 87971199107208) (lf 918834387595395126) (lf 87971199107208) (lf 87971199107208)) (node (lf 8338874188302428700867) (lf 6125039689778361270292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8120999977) (lf 983051)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 882798991359115306) (lf 112713566560397) (lf 112713566560397)) (lf 974965) (lf 125354795368476)) (node (node (lf 128655344107691) (lf 1053959968602800214) (lf 128655344107691) (lf 128655344107691)) (lf 999917328870719638) (lf 3178761) (lf 8265105207707556298792)))) (node (node (node (node (lf 13020446866) (lf 98967589650476) (lf 13020446866) (lf 13020446866)) (node (lf 4228259887) (lf 8634112179761805312100) (lf 4228259887) (lf 4228259887)) (lf 66526426865689) (lf 3211553)) (node (node (lf 117108525703317) (lf 12080578612) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120623129) (lf 936823495189987336) (lf 8120623129) (lf 8120623129)) (lf 1876069) (lf 3539297)) (node (node (lf 1279038238836817932) (lf 116560715481146) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14362927298) (lf 882787996242837526) (lf 14362927298) (lf 14362927298)) (lf 129207784521898) (lf 125354526933016)) (node (node (lf 88859811120685952419553286) (lf 16107110512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131956429430988) (lf 1071961172301512766) (lf 131956429430988) (lf 131956429430988)) (lf 991349) (lf 1080949680529866780))) (node (node (node (lf 106507) (lf 117659287601196) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 720652914447876108) (lf 132503030833321) (lf 132503030833321)) (lf 122060489244826) (lf 3260721)) (node (node (lf 118207768879251) (lf 9371927873127721943092) (lf 118207768879251) (lf 118207768879251)) (node (lf 855786745484361882) (lf 8191020978444014092300) (lf 855786745484361882) (lf 855786745484361882)) (lf 61029808365607) (lf 3424627)) (node (node (lf 1826967) (lf 8855464078357723643962) (lf 1826967) (lf 1826967)) (node (lf 729157) (lf 7231979448788838760480) (lf 729157) (lf 729157)) (lf 69826572574799) (lf 981868289704280088)) (node (node (lf 26940786663433) (lf 8855491109851092566092) (lf 26940786663433) (lf 26940786663433)) (lf 14430134467) (lf 17114783959) (lf 9371756729744811786280))) (node (node (node (lf 1140957193) (lf 963864886311043116) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 107760394633284) (lf 12550824099) (lf 12550824099)) (lf 140202833862871) (lf 3162431)) (node (node (lf 2214797333) (lf 116560447045686) (lf 2214797333) (lf 2214797333)) (node (lf 17114325175) (lf 855760900920426508) (lf 17114325175) (lf 17114325175)) (lf 8121016421) (lf 3441023)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (node (lf 128656552321218) (lf 855775194571587622) (lf 128656552321218) (lf 128656552321218)) (lf 1974385) (lf 94568469331996)) (node (node (lf 96768366002312) (lf 1026937271326900308) (lf 96768366002312) (lf 96768366002312)) (lf 14295793812) (lf 14093884496544902529086) (lf 125355600674856))) (node (node (node (lf 12013756563) (lf 9371999926323713490988) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 5903651732698609958920) (lf 34638307581975) (lf 34638307581975)) (lf 123709957996704) (lf 3408215)) (node (node (lf 50031738724379) (lf 954863184614424630) (lf 50031738724379) (lf 50031738724379)) (node (lf 6778691653) (lf 7305649324896429572116) (lf 6778691653) (lf 6778691653)) (lf 925737) (lf 702645112806801432)) (node (node (lf 29140078338053) (lf 125359358771296) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713499443340) (lf 7305766433879904206896) (lf 112713499443340) (lf 112713499443340)) (lf 974931) (lf 10469965852)) (node (node (lf 26941055131685) (lf 8486529214475047567450) (lf 26941055131685) (lf 26941055131685)) (lf 9076798001593970114710) (lf 3195149) (lf 8634058103580927934504)))) (node (node (node (node (lf 1409392645) (lf 810742498980167724) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1053967665184194660) (lf 7449468971) (lf 7449468971)) (lf 8120901657) (lf 3227943)) (node (node (lf 954848893111279762) (lf 918833288083767348) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8120508441) (lf 5682263784414951669772) (lf 8120508441) (lf 8120508441)) (lf 59930162274341) (lf 3506533)) (node (node (lf 10537361557) (lf 128655343566906) (lf 10537361557) (lf 10537361557)) (node (lf 126458200121538) (lf 720660608680460314) (lf 126458200121538) (lf 126458200121538)) (lf 7315742797) (lf 139648178307096)) (node (node (lf 127005875314855) (lf 954875279242330188) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107962577) (lf 999906875724726340) (lf 16107962577) (lf 16107962577)) (lf 2023543) (lf 6862963506918730334248))) (node (node (node (lf 1155085) (lf 128654404042796) (lf 1155085) (lf 1155085)) (node (lf 131953275011240) (lf 936831193717538838) (lf 131953275011240) (lf 131953275011240)) (lf 1826911) (lf 3473717)) (node (node (lf 12282159251) (lf 9371954894725486215220) (lf 12282159251) (lf 12282159251)) (node (lf 1482925) (lf 6493929530858903093260) (lf 1482925) (lf 1482925)) (lf 131407143526567) (lf 3187075)) (node (node (lf 53328528777241) (lf 9371999934020294885434) (lf 53328528777241) (lf 53328528777241)) (node (lf 663561) (lf 999887084515426336) (lf 663561) (lf 663561)) (lf 69826438291503) (lf 8855464059666025971736)) (node (node (lf 26940786647049) (lf 8043744303011894837332) (lf 26940786647049) (lf 26940786647049)) (lf 8043744303020015894674) (lf 16577650871) (lf 8486322021404397453352))) (node (node (node (lf 5435957257) (lf 8412724198492798189612) (lf 5435957257) (lf 5435957257)) (node (lf 3557187605) (lf 130849736343640) (lf 3557187605) (lf 3557187605)) (lf 14967070935) (lf 3350935)) (node (node (lf 5972959257) (lf 125356540198966) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 891789697939456012) (lf 13624713411) (lf 13624713411)) (lf 925799) (lf 10200743943)) (node (node (lf 12013838499) (lf 14228062292) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 936839987864404006) (lf 1679437) (lf 1679437)) (lf 7584194641) (lf 100066027552796)) (node (node (lf 58827831861283) (lf 1053958869091172436) (lf 58827831861283) (lf 58827831861283)) (lf 48934106488855) (lf 140204310257855) (lf 11275272232))) (node (node (node (lf 29139004465171) (lf 819754096281436212) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 747672310840082440) (lf 135801968320663) (lf 135801968320663)) (lf 7181475939) (lf 3391835)) (node (node (lf 120409073885339) (lf 981884782378696758) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 891794095985967124) (lf 125908377182403) (lf 125908377182403)) (lf 59930564976683) (lf 756688308335345688)) (node (node (lf 125905424130211) (lf 139653010145376) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302214727) (lf 7305793463174249873470) (lf 5302214727) (lf 5302214727)) (lf 1007667) (lf 963856090218020892)) (node (node (lf 11068532859376786292772) (lf 9371999951612480929882) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 48934106603545) (lf 3260687) (lf 8486529186987256873000)))) (node (node (node (node (lf 319495) (lf 8412535047308448284716) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1144039658134372452) (lf 1450033) (lf 1450033)) (lf 12765696389844703002698) (lf 3162411)) (node (node (lf 1237015) (lf 8043744285419708792884) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 6272559594774731063308) (lf 1531963) (lf 1531963)) (lf 15369781412) (lf 3457387)) (node (node (lf 1319067) (lf 8412670162993851039802) (lf 1319067) (lf 1319067)) (node (lf 4765294601) (lf 855768597501820954) (lf 4765294601) (lf 4765294601)) (lf 7584194605) (lf 8486457120597125791768)) (node (node (lf 1035927981128999074) (lf 1008918474770874444) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107619411) (lf 1071965570348023878) (lf 6107619411) (lf 6107619411)) (lf 8121147447) (lf 8486276985408123666472))) (node (node (node (lf 11544002701) (lf 8412634126500250615852) (lf 11544002701) (lf 11544002701)) (node (lf 3959873587) (lf 855771897982861344) (lf 3959873587) (lf 3959873587)) (lf 53332690001999) (lf 3277113)) (node (node (lf 963870386017198226) (lf 8855473082258443518004) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564735) (lf 6125039685380314759180) (lf 1564735) (lf 1564735)) (lf 131407143297191) (lf 3416479)) (node (node (lf 1297089471455625232) (lf 125358016593996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 58829979623499) (lf 792723700276658212) (lf 58829979623499) (lf 58829979623499)) (lf 140203907735787) (lf 1080947481506611224)) (node (node (lf 335881) (lf 8265123246295321624660) (lf 335881) (lf 335881)) (lf 12544308436063486623764) (lf 1040507) (lf 8043618178033072422952))) (node (node (node (lf 1543675923) (lf 8486529189186280128556) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 5534689829625983565832) (lf 12148170901) (lf 12148170901)) (lf 1843297) (lf 3457357)) (node (node (lf 88520954912905) (lf 12214796342) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161600707) (lf 675621313871790100) (lf 14161600707) (lf 14161600707)) (lf 843817) (lf 12214255627)) (node (node (lf 15235080355) (lf 125358687682646) (lf 15235080355) (lf 15235080355)) (node (lf 12249124496039062568972) (lf 7674701312056231444522) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175186128) (lf 116558702215196)) (node (node (lf 129205167038635) (lf 1008923972329013334) (lf 129205167038635) (lf 129205167038635)) (lf 103367511432038939215052822) (lf 140203706269886) (lf 7896161319033439420456))) (node (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986125593821334) (lf 7674701293364533772296) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369789635) (lf 3211615)) (node (node (lf 120409073868947) (lf 8855464076158700388406) (lf 120409073868947) (lf 120409073868947)) (node (lf 125358554259650) (lf 6272631657866327261206) (lf 125358554259650) (lf 125358554259650)) (lf 109412288176133265261609002) (lf 810731503863889944)) (node (node (lf 125906229469349) (lf 15301804132) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 8781532989073698357310) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586) (lf 1008892086491807772)) (node (node (lf 11879686315) (lf 8634103170363527299168) (lf 11879686315) (lf 11879686315)) (lf 8120901719) (lf 3277079) (lf 8855473075661373751336))))))
set_option maxRecDepth 524288 in
private def p25784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fc0074c93874e10b2648c1290bb9323e34f86b0991b19f42114c8b88fa127a644c6bb047a190c1534c878cbe19ea642c23d054d320e0aa81e499030e7421246078cbe181a63fc35106aa0b5c1b84c7d8906142232ac20f0bf219541624c7b8b5e176a63cc26b014531de1d68449085931561ea80a88977122c62a44b5896a12ec2c64c7585c20b7c2c64c738572025a638c6c705f531be1d283c68c1f11f424e413d8a7e143201ec13d007a17bc3074c6d8d8e0bfa635cc5f054531a616a830e98cf11f42874c6584da31642ff818e98c709b462c4c61847a0a8a62fc6430d75317616a82fa98b7003417e4c4f97b6061261dc2d5062d30c65ed8186984316bc2ec4c1f8a361a82600cbdd03b5197632e85ff18b12eae339857e97530b5417e495d86d2010a365c2d505fd1b1e16d82d90b191b160128c2118b11b0e2d7844f0bb11afe36485cc8d7b1b04140c68b08c9081e33086c08237046c103427984f2161414046b78b7a0a7235ac01f183d18c600f86308d6716fc61845ed80a217b21f3c3e707d1076601981d88d5f083c11546ab92ba2ea230ac2130c291a9e2e28c3a8a0316fc60040258036009227fc5c10a0113f62e084fe8933170427e44238b86108a20fc5c3083d076e2c884988313007c0c4403b8066076a017c02f00750c2e010830a831b007c0c64191803e06420c5c01f0315063e00f818e8153007405440a5803a0292053c01d014d00f6017803c8d4b0e1c5d5425b8b2a096a1e1c59307850f062c983c0877f164c1df4343806a0d0a2e6c5bf0b990a8e2e282a2884b170c21244218b861082153c5c5054d0a962e282a4877b164c1de45cf8b7e173a2e9c5bf0ba51a8e35a86ae8ce31ad433846938d6a1a4a350c6bf0d79001e35980068c7b1acc31e468d8d6e313a32cc6b70d41193632c864c8c77196431d460b8cb2182a345c68d0d1519f6346867c8ce71a3433946698d1a19a2330c68d0cc1182634686088d3f1aac34f465f8d56197a34ac6ab0d29178e36585e28d371b2c34d46578cae1a9a341c6570d051a0634086a48c831a04320463f8d4618fa309c6a30c25171e36385c68d831b142e346bd8d7a171a35dc6bb0b8d1ac636185c68d5b1b042e3457f8d6215fa2f1c6ad0afd001e2f180068cbb007c32e4c5980c2028e00e80a29893170c62445d18b7e174262bc2dd061d3156244800e98a7046c01f46298d5618a2103c207007d3116107822980b208a206ec0dd0051307629f85de8cab1a0432a45fd80ca003a2fac0ad00e517c60a98184809b006c026801b0be217d435b86b30bce17f401280a3034a099c0cd46b9988a04fa318c631009919761098c1c8cb7196c35c865c984f013461380a489f313e45e04c51803603140524c4f8be2013260fcc1f031530961b480408c6318c40c746538d46194a611c04d184604fa2f0c007009a30942f04c4d825a09ea625c155030517ce2f9804c83b30a840ec4c49873e10e421049ef93de0cfc4d04c4782520a0a322c6bf0c89311661486109887081401f4c418d9a19de35f86768bf317e40264c3f8ce61a3436946658d7e199261ec12d04fd17462d184410ba130ee11f82c3054930e642a8443109d18860ed804d184a188230fc6b70c3d185e35986168bd31acc2f44c37803a013461380a88c871b2c32145ef8d7217ba5e0c57f0b8e2f043564c318ba21b262e38bc10d911856019801f02a230c40ed8615186b1ae431046318c62185a2f6c107009a00f42f886b70bd930ce2fa804c986305440c54c2f818200a2616c0610bed30ae613804c8bef17dc0264c298d6617f260dc0591835309e2fe86318d6617d22fbc5f717be028a2f2c5e50c61046608c803e8bf71adc2fd4c19803a004c02980c5004a013460c85e6984b1ae42f9413b82760134611cc190c1917fe2ff86a30c3130862fd86b70bcd186e2f2861a8d3b1b3435f869c983f186c02685e50bf130760a88188983708a4026862b18331adc2f84c1782a6066a60ac1530339304e006818298230dfc1b54c0f8a82176a0aec15d02be1632606c13708cd302e05a827e981303bc0864c078b322fe2602c5a7060a0f6a601cbdb001d30062d285d097ff119433286bf0d0d2ff61d28bfb811e0f225fcc5bf0ba12fde1fc8305173d1abe357857e8c0b1814333c6b50ccd2fd633e868d0c9519d6365867497e710842bf86790d6a1aba5f8c3db0cc619b6365866c8c6b1ad431a4bef8012002c2464bed82c607925f5c5ab07fa02841ee4be98b260fcc1cd83bc97cf002c17d420182aa08040f14be585ba0d52547c06301292a265448a8f06422a2a544c335064a2a22327c6b70c9d2f8e18885b3061d2f8606f802897bf1a8c2ff4bdd8b8e1a4c35a86c097b7055c0ac858c87cf16cc18883e697b321c4159893897af01a41db426180160b6416d809b04c216325eac83b056624625e9c1c700550fb61f6858307cd2f460bf84a4979f0fa41f385b317992f2e16b8bca979b0b541884bcb86c60d325e4c17b001d2f1e2e1833f0a2e2f1620f8bc38b8e19d45e0c6cb0d752efe0ad81e2977b07dc5ddc5c70c521aac3614bb98b16160c0cb827e976f170c19f8424976b12fc5d74bb38d961b225d8c3a90756003a5d7c15b03452eb62e18439073e107a5d5c51d06b525761ff841112b92ea64b283f912e92e9e1c28389133d) (q (ReplayFast.packedGroup 6 0x379e2d184430d65379604485f49b4b36943b345fd878e0f2416b85fc9bc7163c2c888ba9bc32fd41534ddf8cee329a6eec2930fb1376e14488ce9bb30a244694dd7875e003a6c7c3c3077a09641dd4cc5832e131a2b5ccc50ad215ac27f867b0849331635d8cc50cea363a6eac2e505ae12726e9c16302aa127a6e8c2e90945373e352839d080e3262112c22506a9044665581109b9b101464d86a49b9705f42524dc9871233d26e3cbc30d4937162d0852d0b99370e164827c936f10f422089b68d4b0e743524dc1877a0f6c18c84649b7f2f5c2c64dbd801e09446ddc3b10b1936e64fd8a2513d60c1421c8b9c9b6f282421e89f48ac70e3463f41ff83fe158a6dac2ef17d136ce3318bb31b5d36c62c78593113936be2968cfe9b5b136c4fe4c2b803a30aa662c5c1198936ae2898a1a9b531f3c149897e8fa70a4c3e94da785de33e26d2c1370e1d36662c88d989b4725fc6d0c28911ad367e0ad81ea9b3b019404d4d9b84f216e26ccc5c10a2a11dc6624c898b8a322264ec593010232726cbc98b0512236a6caca270a36285a6c9c5bf0b8223120c5c20b0315005e028801697db16245f64abd8a2a2af235ac3290d6933b62898cec83b308540ec46af80b21aba67cc51519f1351e2898d469b230d441a783a705ae0f326c7c579084936362ca85c50d61362e0b881f881ef03dc6ba4d89849209ea6c3c07d1a3d2fb615782b317d936162c484c89b07162c13f4c178382305a58bc1ef18892b0e22a8ce6957b0bc467c4a67957a2b0c58b45ff8bfe29b40618a669b03169c2ce85a3144935fe2ff80cd14bf034c52f4a8989c6135c2758a128bdb2a2419485ec9afb02043674d7b89de13ac3fd4189829a08640c44d7980c6036c04b4d7782aa06126bac3a7085d35ce2c686c71ae3121c0074d6f82b607926b6c15303452b7e53380c915bd35ae1fb83fd0806271201ec39d0779005e00b803c99eb33d42344d69876e163255ec10b020a2af2052c3d9014900f6085803c9acf12746b2c5870799341623d849c950b0c941978a848d6b0ccc19c8b9282a3054435a4adb8b6e34122f6c33706722e6210dc47b093d00661bd821b006200642f64a6f8b0e16041f544cb88f6128a263c4cb0b02131a531c57d0ae20f6a530c5990b9929761a4850894b7296c5318a59020e298252dca5b14ba04245374a5b8216041452d41ab87360ef20d3c1a7035629e2534c0cd14d117fe06a80d101922b6a054c1910bfe02a26b1c515178130d65fc828185021b4a5d5c47b09911a0615b81848caf169c5d58c048c4b0e6c60284650cda1a12283c5050a0e130a30ec5870b1605922fcc00d07972ec41e545f385ae0d3229cc5b10bb512ce0ae819a844f00742fc4225875e0886172858c83170084259803509f6054411086b50316185430e82250cae14e2110c2210076189461a86570be6089c29c42218446088434085389ac3140c6afc2e5069d3576358869f0931356e325867d084119ee34f867a9ab331fc1b64bf38b8608fc0778bf29aaf15042d685d89aab0e946a9c5b70b190eee2bc83bb03b535461008c669a9f0d241b74cdf99be12726a6c5250072352e358865f06c135262db83e48d4b10f420f4207840e1a926a3c52908f2126257dc1d501422bea6a2c5a908f22f02607c5ad181d350e2c9823f1a830b0c6354d3f857e31aa68dc5171a3534f61c386bc9a7733d42334d3982e2096a69bcbb30b9d34d61618b629a6715fc698c669077934be334857e9a5b0bf41e64d2b8a4e173a694c53d0ac1349e29382bf0bb5349617f836e8c6f1a5431b46818d0217e264ecc9d0b8d348e19f841e9a430e741df4d1f87360fdc1df4d178586345a68ec5c51961346e23b81d5067e13fa68cc63b0cd5345e21b85008c931a7c3244d1588f61632647cc8f09f9344e36485ce9637075458d4c6b8b8a31aa688c51d0d81343e21e8420959f2c7c5998107159d343665883bc9a17113c2364ac382122b0a684c15303820672683c56d0af20f6a682c0b5074a0f1c5e683ea9a0716fc28c85330d421b3467f4c6b8a320754635465b82c2058c2c643438cee1a1c233430b80860aec02042d386ee0b4c185865b0685309e0308c269a032cbc0838b1c99ff16842e741fd83fa33f60aa81e299f7002c6788bb1012d33e623b81da81972ab40658a94988331042104cf7897e068a67ac68b0d8133ce02f8061152d309e00e8c2699e31214677c5b50b1930ae61580a68c0f181c0874ced8cfa1b4c33d869f0a5612642b685cc96c707542958b62960b09ac5824ceb87360fc41df46cf87361b3a674c68b0da51b3e1f885d1077e199c3674ce7875a10ba672c5870939338e1d383c699c30b74188436786ce337e16b82fa99bb160424f4cdb8b12128a66cc43d08cd335e1d383c899ab0e9c1e64cd3874e0be41e64cd182fe0992667c0b50b6e0fba666c2411969332e2db827c99930e941e54cc7977607e2662c6b10d3e13fa661c587093a0b6417d4cc182ee003a65fc3a5079132f6120826499770d242194cb985f2128a65bc38d08e132d62db80b504f932ce1df8cb18cd21b02657c47d0a1132b61a4842c995718243604ca98cca1104653c68708c9329617483c6994716dc05a83e8994312040074c9f887a108a64ec60b021d326e1ce8c998cf2199c1df4c97870e14741ae4c958902) (ReplayFast.packedGroup 6 0x1f3c387819704f6236c15f80b50ba2257a458c515116122e66528cf890a30d4c3c6c3a7078e0b5c17e4783851e21d23b0c4e5110d177e174807507990d4e1a9895306a61e0c712876106be177a34ec5191095177e2ef876110261e0c3c68595067622e22efc3530f061d8419d878d0a2a11dc4a5895912ae253421e85df12a21a7429388508d3b126434e8a6090a30d4c3b08be505120a4c4678cc50f8d1e361a9894e8f070d4c43f45df91261a74456435386a6177c653477d9a621a5a3bcc39d0ea30e6c4ee45df8bbe1d841af45df8ea20d4c6ff85930676177c2938ca08ee3146443245df859a177a3a8c3531aae1dc22b1c28911b10d4e3b085630ec20d7c3b0885106a60cec159878d056a16fc2c9877d0ef21d443c186a50a462f0a3c6c2b50f192bb6239849c93fb124c5e048c58a4620da45ec52105e2343245cce231ab921463b088510ac7204c15985629167314c63f48518ec20d7c42848ad8a6616842e6486f873a343242dc1971c31214615985c10b261d8419d885110b621bc41d8dc712e921be272886e9157095c5e0486f8b82164c4b78dc71065216e4b5885389ca25a2428c98109ca26421a9c76106be0d4a409c38d06a10d4e081835306761d841598813010221441aa8351001a002c16b81870136216c1c6897b10a605c41778aec90b70d5416b85bf01022f9419d856312f6214c2c9852302e21ab45778aed0c6a199c12d857d06360efa429c08110a6373442d45638ac60d42428c59313ee286443785c302e2148c35686350cce0bbc70348138b260cec4568d93118a22e440a8e090a461aec33a86a5102622ca1a9c76106be214445582b306a61d844fe88131179158e2378c530ac522f604085c10b260cec6e785151aba1ab42938667117a38ca6e7c33b0b82164c500886513e2371e28c8dc693fb21441598353143e20f445ec17105de37ca428c10311560acc1a987610676139445e852706aa0b8c6ea898110a200fc2b14851810217042c98da110a2146435686bb0cce1a6c44984990af237e41df840713f922f63b0835311560acc272835f010217042c9833b0abe0e346d083551302214417185190d761a6c4498df912f122c628c883290a321446e7885691571d841a8435386a6223a409c563071a314c237435389ca17042c9876106760d4c15988130d7619d41af88ab117a1a9471688b09027204c1afcdd506a90d4e2e0859306760d4c70982b31baa0d7a709c2b3102138266c98e129be7020434c8cf89b8311042e647618ec2365e07e82cd085e34562c185dc994f329c4454cc187362592653cdff1b2d178e11d85a90bc532866ae8da29027145428c88128ee3223c44384cf11111d8670d87710ec238041a2895710fe0a4c3e3897399822066650849e8ee31d843b8480f8822270a3b8c9570ed713944a747619c3638b41598e1b1be60ad4700880f0b260d1419d87650ed61dc43a785c10a32101436086b112c61a7c3b08893075a20643b449638d1619cc33485a3073611046e0480f9c3638b440748db849220be2da827e901f203c4ba8df3101e20bc04089910676236c2df85931316146420285c70d821ac431d86690d3e0efc449857d130e388412d48db856620ea417c80f111d206610d85b31805203e1598df3101e0204713881911b625cc28c840b105d236e2038289105e146446d82491a2a315c6538962905f16fc2c985c70d8218ec33483bf078615f41748e0904b520664188407051220641248d1518ae20bc653c44119d62e743328321194d389e2c9898d107a25dc2e085190d820a2433488e119d6092468a8966901f0acc70d8e011be60d142c9833b1b262244407888b0a321ac434f88931112086c2788cc10f4d34561d68d490b6e34546704d0d8b2634326c3c5931b0e1b026f9ce3d1c4e0acc71f82b51c7614542e085930ea61d3c0b886b10d2a37cc67c4e3f856a1e2a71ece2709ca38ee15a87669c4f389c71bc98b1c5f13944bd4d878cd2361a713c5c10566386c71785930676389c4bf85151aba1ab429386930cce38dc0408e329c730e342374e3782e2369a71ac2ef078138ce17783c3080a157c1c6885c9c6303ac15f82ae9c4f38bc71384e51b41389e272824906760acc70d8e2f1c5a17040408593130220cc4b785190d5a1ac414982950cce1a7c3e7870f19d6224c4af8e2712f138be44384e5111d38b61c6846a9c57162c1574e29871a157a713c0b5032e16dc13f4e259bfe233c14489569c47149c2af489b89ca226a110c2e3044138860b3821a9c2b145470a4e1f9baa0d3a449c4790a661262408c5190a2e20421afc893102600e4360866105d60d7a70ecd2b0abd386e1a782e301fa10ba55ec693157938662da8d889c2f385c29185211081385e43085251345385628c8517107d384e2c988151172225429282f11c2300e4360866106bd383e17d84a29c1b255c6edcddb10fd18de31b825a8d331a5c34c863b0cd2381e703825a9c170a4c3e64e0982ce1292703c57d0781381628b8515134d0b96172848c9c070a343d347c585261f12700c3b501fe10ba6ffc2cb1bfb16c42ee4dfb845e1592658ccb1078537e61248cf09bef110469d4df585ba0d3a6f9c2ef0ecd35762e084770a2a35726f8c363078e0ea41d383549bdf16bc2c64ded89e2136c3fb4deb8116003a6f4c69319f1))) (q (q (ReplayFast.packedGroup 6 0x75449d495d857608c44ae4ed78b6e36ea4aec2bb12ba159276ac1e30a1d3b4e23e850f1896127a768c245048e003a767c24b049a003a766c2c30f79392648c82c311bd26de22089dc8e4b26dc3924977886e10b2206c40d1c92104c4e2496d92ee259c21c896c9d4f24d429989329c17382c4424cc59d4e33126eec8911bba26420a0c0f1010a050408e4ecb8b6e0ec4126858c9d932ec4007808b079126e64dc89749d8f0a4c762c4db0fa1271e26d87a8937f26fc20589c69b7336e45064ec3887a397a760c0b504f13ace2c5827a8e2f1c5c4c88295112132262ca8c889cab39544774e519ca2255c20289749ca3102c72849bf93b6101450649b99d763aca4a3c9910e63136c4c4472d928e25da392c9b9088626fa391c7230e5a110c392472b8e6210e43954ebf85f6026412086c69d7b223c3eb82910e290a2e46f87d705161c52169c41d05a53ad60988eb49d7725ac21e897494eb06fc0de81b514e9019e03380690b193ae603682829d2716647494c3d987a09ea75bc8cd119e3984469494792ce251c4b689590872398275ac12f04f13ace4a2896b1cc2255a725c2951c95382e70589749c9b0e0c7264eb1910a220c43e887f087a3982757c3b5085d3ab622880bd07dd3aae441844311010a1643a82849c9b0bac2028b94850b0a1444748759c9a21d2753cea707ea3a9c207870c9d530ecc1a74ea79292100c3854cc5998a25941fb87149d4b0ffc4a44ea3873a398a723c5b3098933164de84010e411e0e66287831c8d3a862d089e49183219c0b888c09d3f0b9c71d4e9d8052073a74dc4d1144538762cc86cd1c393a661ce839b12b53a5e2278d569d2b21c40b888c69cc7398c35d4e938b4616944794bb7873a0e7c4de467b8cf62eda748cda1110d18de0b8863719f1177e2c885de9d1f161c1d48e069d1b16cc2c68d71890a35c2745cdcd001d3a2617983cc9d0f30fc1ee4d738b6635ca742c57d08410a1e143888e9d070c741ed4e8182ea003a470c8910512238273fc23b0b4a1a8a605c5b7181539f6291851510d939ee6ec88829cf304c46ab4abd8b22170455e46918d2233e22bfc5ab047615fa643cc8706b531062d1839f088631045fc4e77847616ac3514e75886e1aca739c56f084133d61c38cf486a70d4c28985190a2a218a391c43d08821c8a70cc43d1c3139c623b84fc9cbf397c72c4e17867e0d6a55ecabd0d59385670a8e168d2319d43484e6f98ea0c5a736c5ab07b939ae1d78bc89cd30a343804e67875e37ba608c33b182134de15f8d370cc539961d7858c9cc719d42104ca9880a32a45f44e6185d60e0c2028bff97fe00f272fc6790cce00f25f5c39f08722faa72ec43707dd396e1758d0c91cb16fc2e08a28912b0eb470348238b821a8240dc2891036149428b88229037239428c881a902b0cac23248119022225440a4e59873a108272bc00d05f533be23d8cee93ef17044fb4e03886e22b2687c39d1a1d1f8e26d87e2881b103472448759c0621d23f1c4f10fc5271e20889c69cab101447d4e5382422f3a728c41112992266208840b113123a620588e89c9f3934142c8df050a1f5a726c29305121ec26bfcd7f0bfd392e14986f09c931ccc20287209c8f0a1c37e4e4385261f1a720ce43080a10447204d6b9c86101420887211ad626f2721ce470816390a723c9b907fe2712722c30f098d390e1f989de9c830fe44de4ddf989210e46ef48af88f214a427e48a79c8222bc21c88a69c83110421e889e8f5713ac27887aa912b149444a4e3f874a37ba71ec41707fe1c9271dc24f04a2003a143ccc5050e237a71bc5c30b8227d2143c2870e2938ce1aa836e9c5f0be4713c2d7069d389612784810b19210642085170a32144c4214c2d803a30b26f8cdf10a32144c4384e239c46145c28c88449c4721b429289b09c4311041fd828114c1386e2da819708f6131270cc44112b5384e4ba828911a938260cc8e07861e13226f9c52b093215b42e749f78b7e170c4fb486f8b8621ba1aec38700720d726f8ca270a3e21b2518c039146130362208c0c935f16fc435c3831a99210642089af0a4a21aa430c1371a75210628e851f108121461ed86710cf10d7e27584e514290d4e1a9851f0a3621821a9ca150a4621aa07bc0f710a238da07bc35f10a2262c42880f71c3e38ba07bcdf110a20d4c07b8e3705f20acc01f83709be337c41a94dcf89021272698c39f083d177e0b885de912715342af485190a20d444498d31111d37362da84870b1934c61a988511a6237341d483549b9b0cec2ca8d5d0a4e0f1c6e3c3630abd364e221843d13bd34c6449885106be25fa449c85106a2224c428858f06760d7c4438d5d0a4e0d4c6f8855e998b0a2414a8700994f0e0c2324b91811e359a449c4e510a20acc44948b3866a0cbc1928b909127224c6ff835f1b41224e4598be506760d7c4c088b10b1e1704358869f11261a843668ca714c225bc21e8968994f149c4bc82931b4233143e748b3902622cc23745df8d5a18d4349825b0bbe076a45cc48102ee127a428c85106a622e417c8ce29173387c428c353056621444478ca7074e14542ca85c1107605c435686931171329e428897e99430a543874aef8b661632428c2b30ec2214445884e50b822bbc716896e95df163c35d8bb309b625e46ab89811b4213c412485b5052a) (ReplayFast.packedGroup 6 0x95e3568667077e343412b82e915da2f0207ac43d0a0102662858bbf099901ae15c82bb013201ac1c6814308e101ae4ae8099117201ac17c80f3093a161c05ccdeb079901ae07a8d0512ba127423f831100d600a405c8e41022b1ad47798a86817322e424e847f001e0c4405c8a6e81eb01ac4ae809911720bd400781150b0e11f423d849b054203d4219854d1b8d258605d8a6e854316042c3800f12c2390422e83130e2e0a84014811292c31cb4469c0bb06220faa396c1a31e7904564ae88b9013201ac17a800f022a0ed407a843306c60a1c7678f1f0e5a0c4c01485ec822b257445c809900d60bd400782871d9e1cb476b8e4102291cb608b85b5032e02ec13f411592ba22e404c806b05ea045400742a18e4626dc14a8eaa822b0bd41438ecf1dae0c4c22e871705d200a42f6837f12c2044e5ce8329152503c614a8888815f3b3c76b406b813201ac042c2f9172101ae4ae88b9022a12742c3858908fe25b44ae8115093a11fc2c485871a0a0ad445c872d03d20264007808501e201ac03980ad015e0c4c08988e11b71044e22e82d11dc23c6470c8b6d164e2e341508efe80d7021424e847f1c6601ac08980e2822b257404c88b905ea04542c3858911a625b6007808501ea251a469c115093616242c3809905ea0ba415a872d1032021407888d3128f02ac03948d38b021624035836701d611ec4a38ee11bb63c647618e7a81e302142c485871c8202bc0788072907b02b413f4367825209f208ac95d093e026417a82b511721cb40078367010a0ba408a88d312da390409a883c92db04740748369038e1592469c085015e05041b4811b0aca071c070483d907a3b3c0568d7301ca070c13f483d9b62234c4fb8f19131a25b441e85191a75234e7708ddb1e32234c23386870cca3c7401e8dd892c325844db48d3887a234c144888286cf0ed407a836708650456042806b022a038a6b9c5830b0a01ca396c09908fa1cb440dc2f909391cb64ae82b5117211f424e849f1df20d9e1b381411e19026615d895d013222e40798ec8822f16d40cb8e0681e711fc17b849c8133257445c8cc30132341423d8c5d05d22f9c66f8eed01e60ad412982871ae6045c3968f491c151cb63968e2313ee1d444ab472d93ee376c40d8e991a1903ce5f382b504a635cc39680f308651cb63968eb11e61383e7528e0b9e52255a04cc2b51e263d2c4ae8e0b1e66383c5f38043013225747058f331e6e383a799c2b51e263ccc7a5c54d0ac13d262058dda822f0ad47898e1f028e330c2198127022e038a799c95d1c160a1c75b81c71e65206e40d88109e33384c4424e0b9e32382a7a3c12b0859258626d895112e232a44b04f399e1a3b1a75bcf3909490a1e3c182869d633ac4709828911a63ada7a2c12904f1383e252849d0382383a7a1c2790382127c7a0c5890b0209f279fc19302c93cf601481cc9e633cc44ba4dcf8b32373a79dc4bd0b193c5e1ce83c0813302640a18f169e73127c2c4858118e13cde17d847f1e66071c24f4f3588f2261a799c14701ce04bc23647518ea23432789c47d1e25317623d819718ba3952783c12301c13b1e2168ebd825610ca72ac5b5099123a64748e5492bb0aec4ae4e65890205e424f4e0f8b12160461e49b79b2626dc4f64e0b8722224a704c4811c1d36ee1248c0a97fb16dc732495d9b762574682821b08f60bdc15c82851e06060c2da8bfd1c11257615c8dbb12ba0be478382f919c925766dd895d1d8e3af47968dbb1bba3b1c75e8bfd1c163cc62df888f107625144b286ab0b2a14941c18f2f88821af2796c08f028e3c5e236812b023936ee6dd82b90436341423d82851e2e055c0c185b503320bd413f80bd1c0d36ee15c8dba9e5731ac4f34e699cd21ec63d8828f0de139a614b8e689e530fcc4b24dbb9d8e36ea793c7c510f93c960c18ee782a6302a763cec71dcd3c8e1208cf083ef07540fb4ea588163a92790c44919cd36ee4c384df0fad24de2e285c1126d24a62e185c5125117e617b85f896b714f428549438a4a14644a14b3d8ba22292565c5b31b752b265df8f1a958b2b145ad8acb03e62cfa562cac503de07d45644ac5958a07c459e4f1f9d9e354a78ec87f007a220a6e3cdc7094922562c188949e37131c7238c56900713c426d88029aa70eb46a94e459c8e391278cc47d056a3c4e789849e9e2f341410d8c1305f53c560aa81e882af055c0c14adf95be03440618a6c9e2711f4788ccdf1df13c3e00481829e1b0b5c0074e0f801a383a785cdd5069921ee43d88169e130b8c1a64f07879a023c78148e9882223a2750cef51cd73b5c7354e9f8b16162474f4db18b2a36c26e7cd811d41257615c895d1b9e1292782c19d18153c0e75e87a79c961bf414b87a69b9f0aec4ae8dcf03053c061828b689dff136c48a4ed99db221ca77ec3d9184d3bee1f68e409df311f477bc50f02aa3b5277ac2411aa53b86770883a91ab146440348d391a610f446a4ef3863a2a2a778c3b501ea2ede1a784328ea32edc3a84eef976e1d444e04db988ba36e2776c53d195d3bae1c885649dd316d4767858c9dc33b844ab4ee789e21e9a772c52503f53b8e34d84fc9d9b3b343d84ee191be24646a1898a9dbf04bc0704e3d882238f276ec2930f913b6e721887e996309fc036858c9187164c658487b90f607544614ed99452)) (q (ReplayFast.packedGroup 6 0xa74012c4db0e21006e00d8a9702562abc38683d9062a2a9a00dcc590c02190435b8aac802b004c0e18cbd032e099c0018a99038a2a8402c8a9b015204b4093827104ee02f40588aa3152e047436b86fd0e1a1bac73786d90e22083c5538309060e306c32a816902de03b2009c01300562962009c0c502422a6406a8013018a048454c8053003604bc5578127152e04b455180a9004a179c2f585e90c3e179400a819b1eaa052c0a98a9f15362c5c7d881d915420df41b981ed04662ac42ae8aaa802b031405480b10de1004e0628013002a2a6c5528153033a066c2da8271016e3eb2062cfaf00062a640628a94826b000c0638a98818b04d404f80e3004d02a60d2802b037e2962024c1a50152048c094813115322a5c55780490062031410b8a5881530694551821d1f5e000c0e28a991542031c2aa805904d608ac316862b1852193c62c82c7152e172c0dc404d86722ab2024c12902622a5c5578031042e2964024804d0152064210bc37d038a2a84108855500b23de4113404d82622abc1be8129152e00c46798a5900a6012477e804d154d06e60958aae8323054c54d40dd8aaa08aa024ca590092085c10e8211153e2a8c5508123025a04a40988a99152a33cc55780c501ba2a6c00981b9004a179c2fd8c51014a0f445538c6906662a9206ecc17059207f2026c031150e01341e8801518d22a92054c12302622a6460c8aae803b09c42c686c700da2ec41db4003800600160d2802a800703740018125155d000e54a80030c0219040918aa304d62ab406686b68007048c551811f19e609ac62a8aac800300741378001186630dc30b800503210006000800301513ede0148a589f6b0e5c555468d841e1a327d9c2b303d53ec6019821518653ebe556833914b13eb6363800e9f5702c413e4151806605427d1c3631c4d3de62f2822a924b0c94556471d8b822492206c40d0816105c208871c95fb2bf425f8ce10622003417081a30a1e0b3c2a647098e1221f414a89449c930e947bc4b01847e31aa57ec4bf19c23e8a538c8d70586244a0d0cfab034129a65348a7101922bf2534c0d914d12ade724899095672acc0f981ef156d2ace55981f116013eae6b681d09f53255c3b78081111d20c64168831080e20ea7d3cecf19953e9605e85b707d13e8e7d184bf062924962e185c512493e8e25f8e730a9a143c2c4815f034602f4665405f80be17da7d0c27d1f3f04a40394c1986fa30627cec2d705fd3b8629e8ee09f3705142364f999f321bc264cc39d1932107a7ccc7cd026e1d1a7cbc5210b221a827cac5210d413e4e17f82d706d93e461958b989737337c1804a9195220ca45cd4a67874a2bba3fbca670fed3e3e28b8d0c9dc7080c10d4d5d8b223572313c1f703aa3b8c3134f8d80720d822f0c39f084103b607685e0957f042455f4f8b838a15826c2c5851b093e2629f81ff0d893e1e0cb822f0395359617c8d6519713e161d98ec69f0712040bc8cb8984311546104f81899a315c2844f7f89ca25f27bec26d0d71228e27288a29dbb3b744b2480f828a11442364755939e101450047358816203a395c77300fa1d52391c7230e561cd27bdc5b505053de618883ee9eef08f40ea82a69eeb16942df82c31a253dce241850a9ee3120c7b7c5430a153db6171842706a93dae165885a9ed30e9c7634f678302086a759c17d093d3a1e17c83c6815f02bc0074e738b5e116c2ee4df38b5a150c2624de5874e092407f8de49a470e945f8c5b7016a0faa5adc5a31d0e2fe258ac3a519452ba60d5839b17e12b9e161823f05452b961cf8d2295c7120c5ad4ae180ca01a42174ab9871a0daa4c4c53d18f9063e134818e8da3042c0828ab88d3f279439d83f713a9063e10c818e8ad3160c75945679312245416188d88933170428985670d3e12646f985690d91159e36886b10ace173a2e6c43d176619d473985cc8ad717042b54ac18b261a8255dcabb021204145604abb9576042c58a44e789ce2a723fbcaad15ca041c57544ed95c6041c57444e795c2041c57344dd9eca137427387f909aa1fda273c4cf09c21ffa26ec4dd09ce13b45084f659eca1fec27188089ecb13bc2748a1a94db031c06a80d714d93d8e32d81e29ec3184c09f4f5f847e0a927aec49b030d3d6e00582fc9eb3031c35cc6b901453d5e105822a9b8f09b46e34f5582b6066a18bc2dd062d12866af84331c4e12827a9c44b085d3d4603180be9e9f2334144887c9e9b02d40734f499e523b3c6054f378332060a799c3c300ea0992798c17f04353ca6242830d09913b9e1208ee71e093c760bf88b917a2127c13282db1dff021c0074d5f8b0e357c2194ef38b1616141f442578736095a776c5bf1a253b8624184c49daf0e5c1b845538d0e1b3423285530b993b2650b8ec38a4226c2758c1830562078a755c1e703c6058c2844e7988fa142a738c53f0ac137ae0be84a28d8b14fc28542078a3a081a008c04f00221b126f1c33b0a11376e0778c489bb308f41524dc784d62d326dcc6450545351604083c299f714fc6574813902631fa613c5151ce124a62df8928926f16fc49b4b918b2a378a576c00d19f52a2e2e08d448bef00742fb418984d20622543c031184d26365f3809692db131c2628485061d008e18280231515257673c8c0e8c0b0e7403d83bf0c0a3022150c44b08dd) (ReplayFast.packedGroup 6 0x24962ca8e7686f7148c6c5418b86f6062a470c5b71d59231622c8d96915f092c6e647d389ca37b23b6ce7b12d504fe063813e8e1b10a41aa46f18a0a320a36cc5831b051b5e2c085891cdd1ae60488cbe883f1194608841e8d6f0e3c52a46af888230d205cc2f901e612742c3848101711a3635d86431ebd195622086548d07147469e46598b2632ca32ac2c30d65194e0778e62831b164c0c6464f8a3e1ab22f2c3a50bca0f1a324cc5d1a0918fe1d481891d1118c617c8d048c5f0e4c235410d81020432316c98b0fa6222a315c88d0c4f2374144898e8c4318845118533144d1886295852d1441187e47089908c3728945158529145118662d983ea8c2f145446246138ece146c3b641fb80722eec0fd460d8a8631f2301c5b1059e09ea2fdcfb3041117ae1a48ec7076a025a2f4c54b0a1100ce019862083eb07d45598ab48bcf3c3c04d45e59ca611b22e5c23d04b50126024827e8ab30904750453b98263b3c7924507875a32b227ec40505de363a25ec4730ada34ac28544b7818a161c65d44a18976143a231c2ef05da265203ec07900fa1d7a222c22f0ac110761fc84390d790df61a48ec686ef301c1b9c6cd0c8a19dc74282a486873d1c08041f5806e2acc57f81f5160d0ce663a830e8667002404b43298b8a1a8206bc1d501ad0c260348dd6860f0244169c3c9058b162c1d483ab1d020992151c4fd0c920a8a14ec2411e463a2a00dcecf1a460e9400d8c0a84df32ac6044253876a0ecc5e442338b66065c7a4422d8a7e31ea115c99b0a4a2152114c43d06861082113c9b714190866544821709ca136c50842179512286c2478a891d35084e00681e284230d2409e420f89160312105c0090309076629f85da83730e941d48116836b02c41248dc28363121418684c2835309046054191848211ec750821a831f0b5c1aa418d80f632ca0c4c00b012905be438885d070e2112088ca2d145e04420b4c517067e321c5724151842605420a6ca6d14d1052e11e851502e23ddc0ea8d8b0212096a09ac3a51d0d03b62928e1081bb149401c8cc681af144c45740d599161282065c1df0a1d03161a4850e815300fc1b740a58b86164c75140a38b12160413d405d8a3e14a423c862680af05f410d405595be033406c8a5e809b157411a404b82a63eb2024c15d033900d623e84a2803f14140f5401b897213042c64013896e3cea002c2b31ade0aba001c5d90b021422000c013153a0124555801b009a29640018a9900022abc097813102562a545518a9719e608641378031000a17dc1c086b8800b0004557812f152a013409a8a588003013452c8c2f00922aac0268a5900062a6423183730036004c54e801f00022a54096812715462a5c10c8031184500060248aab06e6013452c801b124a2a9c0098a9d000a04a4551821904de0004253831519c20f445548035185500160098a9d009a2964002820d15422f4c54d814d152e012455580031532118c1b98925154e09b463181a90c02180c30d8683031a129c18a8ce107a22aa420e8444800b2a5c0188cf300922aac1b9801b00262a7413685f68003004c54e80491556006c000821904de0014318400180922aac00d8925154e004c54e80350062012c5548a9705ba049c0948a95154600041e8830e8037015c02d801a8093004c54e81b500aa0124550804d14b2004c54e805d152a04b4551818917a62a6a02ec04d14b2000c04f80e3005101560268a5900062a640098a9d0c322f7c31f8653014a2a54063805518c609b45578a970146029c094805d07a20f645518279154e08641628315061e0b1c14c829f001a0b7c2e5825504a612d455840a5825a2a8c55686190c7e013452c8013153a00a406082690d6d01260268a5900062a6402c8013153a06c4052839708be02a40608049018a032c551813f0c2218f4134818f09aa0a72065c0c108be000c54c805900262a740968129152a33cc7be40c58182000c54c80591ec21862054c04d1f6d02962a7804980262a740268a590362000c54c805900262a741068029018208ac316862f1852184c09f805500922aba02ac13101522a8a029c55d072d005632d81ea8027004c00a8a99000604840658a58802b004c06b8aac8027004c00a8aa1038a3eba00ac01500b2015400dca990006296200ac0c50bf6006c3178613009a29640018a99027e014c00a8aa680a7029455180a900a62aba054c12f02562a546798c7880a7000c54c804988c22ab200ac45f0026031432c80150152129c25f80531562012454a812d025e2a8c55785cb06fa084429d40a983460034188401b843e005400980a901aa037455381d102a633dc00d8ab081bb03541948a5881ab03142fd8015002602a400181c315322a6c00d8ab101aa2a7c0ad8bb5154e00840528aa3188a07b40f28505155200d41bb868c814b04b40948131152a33cc0528aae818b005400980a90c1a18ac0268a59000607140e18a9915422a6c02c813f08be03145d78a9f01ab082c0f78228818b02a400981c51542000c54c805900362ac42538195097e12f455380530d5e08b47ab8aa303da2a7c0968129026207942838a95152e2abc2798aa907b20b4a029c54f0ab23ed200dc21101b900560098197002a29641998aa506522f3455340158026065c13380a90006005454a80e300360f4405386010c82)))) (q (q (q (ReplayFast.packedGroup 6 0x59203fc5a1087a2fe2019c007182225d401982dd000e25aa019c007029e263c137803300fb08bc0be8c8b00fd00ce003803312ae01f40eb87d705221c5456d8e4e84df001c4bf807d000e08562688986829f001c03e813589ae261a019c03307723044728403383ae001c15d82b703da00cc5ea80ef0edd043623a82ef145d00ce1ce83b90b2a2f543b786e51f5204d469080a51bb23214331866b042a19d4305863b0842320408685cb087613dc09c814f006508b668c8d20845304dc204860483af0adc003888e80ff0aec0be8dcb0aca39942fd407d800e0adc4478c11000e0aec16e807d0b660adc0f68bd512d625d411e80ef00fe3ea44ab8135054a0afc0eb8e590cf2199c7288d2083af10dc75d85dd132104d6323864b0cce182433e8d21021a118472c40a5873a03bc2e280a519661184137407f800e07b45ea807d05ba25ac0778c1112ea01fc4c8822903ae262c116853d131e146c28e897f026a2512116cf7318fa074c19d8c8517ea327a114c1ed17aa17142ca8c890d821aec0e9867d0b9a327c29384fb1ee6262a03fc00703da2f5403e82dd12d603bc11e85c50b2a16cc03f86bb0c860a9415f8e7280ff01fc15f8dd90c96075c4c585430bb231f421b833b1919075e28a851712fe18c44a2407f981e176c4c785430a26262a03ec00700ef0aec3b7400798220b7415d82b7000e01dc03f82290eca1d8c20882930e8e253c02b876705122ed43ab80b5177222bc03e875f05de21bc55781d70c2508a616e807700fe001c1148411047a13ac26d84f109ca0b1c1a080ef04590d064b480570f950b1e15d87d1130a30944bc422d845a30843ea821b12ba059c10187d904b6158431985270b9908b602b897d12ba08bc4c085650ac210f41bf852708ca173434242299822136c27884e512e21f3402b896e83af059c7c3407f856601dc3de84db122a015c272891280fb0e9465f8d23152e0b541e3407780fa0adc608800705ba0acc03f8879110a220c20a81371812182c3478cd900ed01fe15b86fd056e0acc43c82b700fe2fcc15b828500ae1d8203fc01b05ba0adc4418c1100fa001c07782b7110a21fc03f86630cea343c03bc077112101fe2038d2080fb0adc15d875280370e9469183c705aa006c188400798220aec15b80070b3e22643a9807d020a167c60882dd056e001c442888310fe01dc4488d0f087a19dc72f8687102901de15b807709ca136c4438057111101f62cf82b71822001c1bb82dd110a220c43f80ef073a08a444884db09d622244ae888c80ef0adc3d5895d0077136c27887a8800f01d465f8c111ca208b45ef88cf0b6e1d6c159859b0732001c4a9847d157a2f8c2c682d71d9d001e1bb8c1105ba0aec3ad8bdf129a252c3af807f00ee166c1a083a3073208b446785b700fa1c2c2e281ed000e256421b8ca2800f03bc03b807f0dc21b8c11e85c50b1e376415382bf042a075c35180070846188c328867d178600ec3698a61058d0d061d182bb0ebe03bc37086e3047a17142c782b30676106c55e8953068225646ec82a709ee075c69d800702723ec24acc58f0c96193434585c708ca144c721837f1bf625522cdc2bb17be0ddc16e894b0ebe03bc3ad823d0b363acc72146a3886e10f42ee89588b37163c239847d12a61a8c23d859b12a11a8e2e28bc10d46191c33c82a709ee10925f1c2b7094605f476d4bdf85761d6c04082930e8e015c4a7c4db0ed11d6e15d875b077213944a7475b8ed6167e03a8cbe86ef0acc15d82b706ed08b615982b7057608b41bbc0750eb621e40408cbf121d08b62758c1105ba0aec15b8c2f17be099c0408885110622341ce822d0c3e0b0c21e8376845b03bc2cf858f045a0afc5f184371aae2fce26d8888845b16bc607822d0bba2224445843708f22fca617c26700ea0adc65f8e0c984b05f411784a51cca322c2b285fb984a17ea227c5af089e17740918d0a985711447d24c2983a63dca611c00b0135308627287ce98330c445374c1188a211b415b880f0242048c7798ccb050d301e077839d17c7356c7af4bdf85121d4a1bbc0ef06ed22760b9800e8e572f9c04d46ff88a211aa03cc6ff0e5601ec03c889c8dff1c8437780810dfd1a9e1d68457085d11a662f86a682172b04343859305d60e0c20288c308d2042c6a5403b89ea00ea5ddc7f7176b1d4c37582950edd21f65038a09115a28323e2c87d0f8a251258bcecf19dd2c1e6d4888695ff0e342b24adf88fa3aca55ecd5119150f9e22483e6956b3d3c4a243e7875a339c09383e6956735842164ab19cae3ce2557c3c31a32172a3dec2930f792ab668c825a9557115456185af19212aa61598aa2954f3c842248aa5823e11ba551c47d093e337c6a8494f8ece02044a74a719942221a1f4ca7113010b7622b83ad19ce10b409383ed07d20b745f14aa18a7e308200ac5850b160052037c06f02012a7e1cf844307b51406161850091eb167c2cc88f4953b3a4c2d5890c82d310e41c181689537324c4b54a99936e27ea54bc089001d258e1f98962952b168c6e04a8f868a3e120fbc51903ed22562c38894932b16fc4ca41b18b6606c2544c0db151d2a1e2418df282b305647ae4a698b663ca252fc5c91b9d177e29185de94b309047354a5597ce3afa517c5931a6528b61268cb09423148455e4895876622524cac5951cfd) (ReplayFast.packedGroup 6 0x16d403582f905ea39047038ecf022e0664308863308ba33bc00e84bf029229c459b84f11f3112fe1f08d0504360bd42da847b07c6381c0cc800f1d9e18440338633003a03921f1c3e11a0a11ec1f184be937703cc393ce0703322d6a25fc4bf01e60e9477444bf85f6330c53484bf03610f8e682821b05ea3b3c23d85b519de3b2c02583e304fd1c7e5f78066881f16c41678a868807139464640f181e21c421fac3f51376100c38f43f5881e0fd43934c93873622f2646c4db12f1321e2a68e28990b13946d649ef93de283a640c0810cb114e629f85388bef2fbc76543a1874217da1f0c4db09ca0f844bc4c7b824e09e263cc48b0a1531d601580e698bf2ec42c64c5d8a7a157a610c3a70b192d6e5d88ee88fc316fc220858f0d761b04336866907363a0c0d547df8fbe0fec3f04a7197ae17fc391496d849230f2379cc550791105e1ff84170de5257e5d883c9078e0bcc54b4487890e161c242893f952e0f22451cc6d06d50f861f087668c33051407344bf897e02f430c476789e230821f0c3e104661d9a44dce2d024a32da44ac4e50e1d214e17e8c6e87c7161c1f18e5487c30f843b3c93f0d17065c2da8c6287c31a2c5ad88a307c20fd44b6889a8d17257c1ff8255127e0f862ab895f12d231e4345819707c2214c62f8197112a11343b3496d832e16d441e8c5c92d3065c2da854112d91a2e0cb85b50d16318c49f495f89ca257a49fc4e514e11a2e63c84e50d56155c62f82bf032e16d441e8ee10b1e25bc4af83e1088217444b486d30d16329c49f8c75045e072c547889c98f313944c04c758b7e25bc4af897b0ba222c43644c63848230f262fc19718a302c413c4b5b832e16d441e8b5a8be317c461e4b5b848231422ccc06502010f861cf85b516b6110c2c48598813f0c0c04f83e098bb06e41e38d71022e316616a8e548aaf13942ab4c3f8a4637da2ccc5990b6a395426283030a4e0f6c61f8a6089230e6c24841fb8a4a07ea62ac08d001d06361cd818c96b7110c1cf827b04fe0afc04f8b5a907b093441e45518882163c2a845538a3a33d22a8c5530aa21a8250cc5bf0b822862628cd711caa31d408b4c45815a003a2abc4eb12f915462ab85511c412ab61cd8081155a0efa620c19302ea0732577c30915dd30de1d78e8c86e7019404b40f5858603d421e80ef06e530ce1c68e1c985f0d2c2844c2d887a1aca234c0ef08d1309e7aa8f1a884b07542124c118cb607a25fec249025e04ac0028282822300e4088467b81de0e7c33d4425867e0e7c0778de108492fd62298f9a8cf719ec68d4bf383aa309a40ac33b086504f640a813c8133150c241860d0b5a02625f1c5470bb52f7e1d28e8c97ab32f45e2c17517872ec41e44b0d812232f256ecd911d8d2af60958c90950f114c2ee41b98b0e06e2185cf2d011e051c1e7847108da0da4095830a912322442874a6584920b2c65a4a23889632b24fec44b1ea63aa4218499387e23432108c53f06923aac10849598b6218124a7c53f183a17642c18767825210ba24ac53f089621e460e858302523d4a248c76709221254517494b889618ba48ac589048a23d60f186c4919f0afc6ec48b788ee358a454c4791a5d229e29f855e883f1aec360886f0cea1a2c174841e8133315c04c48a1832e2a1a40aceab1e123d8a09ec13d102a1b12001c53f00061424098858103b114e62d88539113304c42ec48919e12163243fc8910b0621fa448c34908fa143c1568cba911b0ab4219487f88fa21fa441c349025210c243fc0c503c20aac31946058896181243cc44b0bb12056244834c8ff3112c23647e78b862f123e7c2f3078d1f361cd86588f9310e432947bd873a06323d5c41906990c2e185811c8f53170c35643d587aa2c323b3c9fd1a191d966e38b088ec70e6c517476187ea06aa0dbc1b714ed1d7e1ea8b0a8eb703bc6ef46fd8dfa1d1e26f84e914251bf63fd84d1100112ce2c485850b1612cc26446e39ec6143a370c2f91acd1a9e07f82bc8d47019c1e28c0282a712040a9849e8d1f0b3c73946858552367a33cc4e312710d7e1af8a1709c6289a230c8a708c222a2335cf6509ca35ec27887f88c7b086c17f4611838600aa213c31d1f210a666a28081155909c65ce8321174506f613880b50c660072018c031185904fe2138f0880b3016409f81bd0c2218f414c406180c201647ac465781de310224cc52b093119462db83eb14de162c05743d98b22164c4e743d78b3a23d2057cbfd015d0f561eb83d907aa2e0a1ebcb8507ae2e32325c8d112ca0a343e44647873e252a319c58d0c630ed41d9800e8c47235c4bf828d0f9d18863a38757051a1dba171c2e31e45101e1fa84070fcd009e06d80268c3701a404d461388e20494235460b878a2f5a302c5dd024611b22e6c9e9060a288a2d0c5bf0b8a24ea061c0c9018629922cfcadd01a229aa2cdc0ff09f70ed403944f793260bbc4d04461916e110c450443b8912122c54b442381ee324a210c0fb0d4d106e13981a2882b0fcc4f54411824a1772037c06f151e3b421e9c6210c350ee61c6836c83bf077c73c43a387a60f54584436d807e0db21bbc377134e149443243778a46148442243419cfa219428c8a1685bb086c1018564858f07742458f3e854b0d2463e42939d0e161c65c426f87f20e7c21c865683af09342fa414f8916)) (q (ReplayFast.packedGroup 6 0x2d6a00ec3e1004a01f41f0801d004a028c0798e65176224fc42440a39cca0faa012c01d07c201ac0c58025014617ec1ff873101e622e4007829d0ac917ee45c83eb976203cc58b40a396da00961f0801d01e6062c035837f071a009445c873117623b3c0078b1701460ba415e80b701f201cc54b87170b7e163c3848bb51a9a136c41a40a3917203cc0078ecf093a0f2c2c0806304fa0b2415e402583160e341f0806b06fe00740798025100616fc60c82e9093a1294051858709023c3c62a83cc814703cc24e85870b02300a012c0f30b6a11ec39383a5185500761f0806b003a30941f0818b00d60074051802507d61a142b281c7062a17b21f5c685003a0f840c580250aca01ac0518d0907fe16dc1f5896d1e250fae00e83e1031600942af806b01461532012c3e100d6062c00e80a307fe1a14023873111720fac2fd860f1e262f9c39582490592216401280b104ee3a72012c2790c2200922fdc3e1031601ac00e80a307fe1a140238f4b07d70f843988d09038e0fac3ba849d0e5617ec012cb5900aa00923bac5890b02325405b827e87d702f41f5468587c2062c035801d01460ffc75b45fb824202c40938cc517750ffe45c8aff190e1c94645817f053b0af405b82c91e85028e2da8d0508f6065c32482f5164e381a00ec29d003a028c2b2401d83160a741f0806b05ba00747328cc30d0a15842fd81670302204c1748be71e1a2aa440185bf0fc6001c76383ff0ee9204e307854c8bf739942528c8b0bf51a1614e80a38406062c14e83e100d60b7400e8e65033a127c051812d0d0900761f08cc31cca16d4682821b08f63d9c395891119be0b545d58611102615945888ec7003a3c0c5acc14501c1204e77183e085bb2bfc1c682dd1126080c64542dd871a0b7214ec3e110262e940068eb703060a741588f12853b0f845d2847f093a0ba4409818b00d62d6414e88030b7e224c1bf8c198b1e13c426d879f0e9235343ed4ba587c201ac0c58b59053a204c4888b758b121604240819d189a1a121ffc4f109b60ffc3f448139136062a14ecd050436204c00582d9053a304a409c21b08f616d470389111d9e06647148aff077218cc29e8c4310252db61188564938f0a5c14a89c696b302f41f0806b03162d645b68c8b16ea2b7c25f4b75991616dc0ab8c9e96db224c1f5c5b7071a0faa5acc5b704362c9c18683af18260fbc120813119952c9e10d8b110aca310c62e847b12223c7c63f83b8962311ec1c68cc312220c344704adf88fa3b2a557c14d0e46004656c8a93162200445934a8795b22c9c0838b3694e32a1c24f495b8176012244fc481033a028a01ec03d078606ac03a859b12b521a605882c904f11dd63ba8f271f1e18b23bac39d0736227c2be839d07360a643ba41bd815a09fc308806701c9062e1f0818b10d206f4398c8b9048205fc5e8849f04ca11fc62a82fa87d7330c3f883eb093a0b5448841bd8e6206f407848d38b6e234a078c4db01e11cc61f0886911721cc44c1c0f317622a5c767800f015a01cc4b8c11f01c5250616a849c8ed3090478e473187c206f40c5886900d61cc42df876892230bec24e476987c2136c3b4895112e2250408585250a2e20d456f898290d306f465546858b121a121b4cc95093d062e1f0886911721c9405b83e110d201ac0c581bd103205241b4817f013a00940148d7e86d30f84035818b037a05241b48e3d094a127c61d85871e8204c40948029085e0534391811290d3062c0de884990921bd242ccc95109b3eb424e4849852e3b1237ac4f109b61bd240cc2f919ca3a1a3d3c49d0b121604240819d05051a162c08c9e86d3062c0de83e106d222e434280bb0e4b003c64a86cf85ea1272342c8b90fe219445e6849c86d30f841b480bb03861e9c25fcbc908fe15621b4c5b70fe2127417a8ecf193d070e25282f51031062e1f08c1905ea3b3c53888b9001e02b41b4818b01ca038c0e1811f0db201ca0c5c3690d0a2f4c2b283e118320bd453888b9001e02b41b48685038609e45e9806b0dc23b3c78e8d9d0c3601d40be84bf02ce06f461d82e91c820d8c21981310592078c77c854d03163904367873083172e745d08b5916ea2db40c58ba48d9f11843928e19155e2442342c3e118320bd453888b9001e02b407386850aca048c7a1468594e20f8425f86e118320bd445c800f015a039c0de8c3b00d63b3c78e8d9d0c3639041b181250866136c08987311c3225c21b4c3e118320bd453888b9001e02b425f81bd093e16047a0883d196207141b4812301c50da664586e100ea159415f8e4106d21a141048ac509b6216443488490d9e2132658c12301cd32ae2788ec494e30f8460c82f5037a01ac0588ecf14e232846558087179132ae65086e10bce399463a819d1947048c13c4a71893e20642c3858114e1328601580e4993f09fc0a9819c98330f84252849d0b12160464a883d015a1844073812304f92a1e2c085890b0e3254538c0ad00911b8607982f90dc212742408a96897f0f840de80b50fe2127417a84bf11720c4432844bf9d9e12fc1f047f188fe306225fcf0507c7054c605426189e2136c3f841bd87c216d423d83e313760f8c1f0806b1a0a086c25f81bd0c92330c5f3829d1e0506f623d85b5137611ec2da8e5705f60b545d5861104c206f407244bf87c60f84682821b08f6) (ReplayFast.packedGroup 6 0x27dc0cd82890e96118435086871e32329c7a7419b82ae25744fb847b000e028c68282e9103601ac278801d0b1e1c3c00380f31c7625cc45c8a97176203e44a340a382ae257400380f308f6206c10d84f1003a24dc37a817f02f6028c1eb819b0a4e1f6400e858f0aae20ac364419b88f6066c722470f8f6a1e543a2886b0f651bd63cd815689eb34147178f68853b36e43664157800e055c14e83070ecd0a76272829c807b01ec00040078dea00f400384f109d613d40bf87d48deb00f400e84eb0c5516ee2e0810a89eb086c003403d800e007401e83e580ae3d9c43a403d800e086c01e801d1c1a05fc27887c6807b16f401e40a3843605ec0bf8d0508f616cc051858d07623eb201ec007043600f40bf8d0505d22574035801d0b7613c41f284f50c961e4c1cd87610a4e198c5d982b1126e34342ab870e89eb086c0bd817f0336341423d85b3014629a431986f512210f9601e82b1003a001c4ae821b007a05fc27885bb1a0a0ba449b82d11e2a0f94325839b0ec234343318bb30e1e3b342ab8b610ba213d43f9470f91aa1e8a2abcecd0b9d0f96003895d126e007410d803d02fe13c468282e908f616cc05185570e1e1ee428c8794807b16f43ce800712ba01ac01d87530f3a001c4ae821b1a0a11ec00e861f07ca1e4c2938c830b7e00743c185bb05d2163c01e8b9b198620ac35087a50d9a25dc53043e59172341423d85b31b7a0ebc16a845107c91d4e45c821b02ce34144ae801d0f5e1e4c2938c83003a0f5c174858f0c3e1e0c78c85bf007a3d3c1c1875319521efc2be874b1a191efe3ab8d4d103900f645c82e905ea1c9471d80f901560abc69b803c8f5f257410d81671a0a0ba423d801d0b6636f436386cf14d208e460b856506fe1d4e2c7861f1e323d3c2df87af05121d2c08587528f5f1d5c14c8d4d10191e964378e7a8f3b001c3cdc95d0f2f01ac15e47938ac2305c3c94425847e10923c9cc69098d1dae29385608e970a2440847438c621cc607d84328deb0bd41aa83b88aaf001c4ae89370b66086c68282e900d611ec00e855702f6028c31986f5100e1fcc3e0874b01ea1fba37ac6f50e1e14643d187430f3a03d43cd470f9a1a0e642c646f58f2e1efc28c886e8aaf0a2444587930f5e350c3d2400789ca13ac4be895d0aae16f400343e1851e1c3a003c007052b139414a82b707c10a5600e88d6800f055c158800709ca055c14a801d07d2163c419897b1602244a14aca19003a0f5c4788903103e23ac47e839b0a321f8447c829505620fa214acac11a1a30cc17588e2800f13ac272897d12ba001c14a44b385d626921f0c289110d0a7600e88d7051e225214ac4e51302055c15884e5052a20cc3b584e512f613946a18912852b007427288d6831735c4577415789ca03c600e8e90814712cc1868ed0807721d400ec3e10076055c39880a301e20a5401d83e1138e00742d8818a81e30f8401d81570e62028c00e895d01e1055e00e83e10b62271c01d8157080e062e23d89ba82af055c051803b003a16c41f080f3031609040bd8c551762163424d83ca831700744ae86f482af0f8410d88490147028c1f0803b003a16c44b680f311723b3c5d8858d09360f1a051c03b07c2028c0ab818b048205ec5d88cef080d062e0ab803b07c2101c23d818b1cca2aa20c5c3e10076055c203847b0146271c00e85b10315055e051803b003a16c41f0895d01e6055c14e817b0339055e00e803b07c203cc4ae85b102ae39945d88ecf0b1a0b3c44f415787c20074051815712ba16c40588c9e81470f8410d8a70807700ec00e85b107c2028c120817f0ed2099415c87ff812e018c167827c837b161c2258ab310f1028e05181bd01e10a5614a8812837b007420783e1003a00ec05187ff0b6225b40de8c95015a20f47a08611196106f64b688b90b6206f43928a2d059e3ad42ee41bd849a06f2516cd091dd525b62d8849f0b12250e1678faa906b28b441a40a3803a00ec1f085b1032e271c41b80a2922f0d3463347a780ce025a01dc03b0f4d2166036827c906f11ec5d582d51c0d1e9e275896c807700ec3d3801d07c225742d8817b033a090442c800b053a21223d3c01d059e0f8400e895d0076127c240819d0b6209042ee812f050500ee00e85b100760b3c2ee403b803a1e9c01d895d106e395c0ce8eb48f4f0074167801d0f4e0f8241bc9c7003a0f844ae85b1106e126c17a8ecf0b1a0b3c2d885dd08b20edc004819d1d7120de16787a792ba16c42ee812f0f4d00ee00e895d00760f8475b83e1093e070c41b80ad1c9520de00e895d0b12161c588482b928620ac28b88368fbf17142e08916852b0a543ef84d50e212c5e1d888d2962316c402449c78d1e007237ac9c70de92aa624e802585ee00924b6c4f10fa91cc60bf82930e61204e2758812917f2ec41e34685875625ca2a4c47b032e15245d5401d89d600722a4c941022d00762a486850039200e5d98a948d0b0f84307868508fa200c2da819717560b5408b45498a92007600e87de8a931a1400e83e10a92386a41ac94112e5204e26d88be90071a141f0801d0eea1ffe27587df89b626123bac47b032e29a476589728e4f2ec449f468589e2007427587d48bf711fc2408c54880f13c427584db0ffd0ffe20387de853b20f45e4418b9826381c0cc8024814734141f0402588f6))) (q (q (ReplayFast.packedGroup 6 0x1c52121c24312a33b44109895092df159c26883e88e072b8c24189890a7a2b221f0c73907c21c0a4b6cf0d1da91c0613487008817102c3b7431f95020c7c5c1472f88ba1c8c5c6467b8e7a1bbc394872f0e0e1ce438d867b0df519663bc865892ab0d2c7b449278b86171449349518b1224ac7684949951e003a0dbc1e3036d210e1a58ec687eb0fd4421492f9252230c4de89db0ee62704329892092570d1c28744098e7627542048a068f7b1e2439d89d50f7a27ca431c9ad01ba1e22421c9f31a42275241fc8430a3e147428d883e9087210c43185251349210e2908523108511a62348a1e84531e3c4ec89f912721cfc1148a0a9237147c2918a1a844f26dc1138a99087227aa47fc871144e24e448589d91a8628aa471c91b11c6268c41f8d43135123e647f886290af23e449589ff10ae34d450148ff925e23fa259c4b31399251e4e182eb133924be50e89cd142a350c497493f98de1b1c429491398de0b54429491190ca138c43844698f0a27c449884691201225651489091b6e2252444c8891211139e52d81b309cd1ad65d389b30706282a196c0391dc9045608a86b515090c664888319063e0cb45c0491196f629ec1918b76921f120c5658c37001d24162418a66920711ec5ba48f183ce0592476c53d1312309c57141fb82da07ea18cca7d063229fa444c71d1452285c3c58935111227d2475c73f09c61ce246ecc3910e5235e394872f08861d02444c59108d1105e20b888890f338f443c48d5838a3612458c0351e1a319a136cba7136627647268a0a837735dc0d741b78a96142a0d7c4bb0a15069e0db81a714e606bc59f41b7969206dc59c41ad837606b40d98a78837729dc0dd8b4884d322c41368269161522c65828b4e91530c54173489f93ae0bac4d848958f16275c49a8c0713e9222e005809691131bdc20087ea90f321e420983f90e5121e6399840113bd02864de80a111dd21d609785dc90d713bc26b880090bf07543c94849923e0754423482d8ee61c844e2813714863722415c1d5109516ae675839b0b2616ac11f88a890430adc6f8481f992a3b3c6aa481d85f217e471983cb1f0600fa409c3a70f720b5c2194811951e3b3a406ccf1100f35c477447fd9aca32e40448c948fe705fc66d8cd0852b024414a47f1807e356208cccb702321e723f7c247048a128c3f6c2f5001d178e1cf85e28fd33e0c3f1cbb11d0d1f8607987268fb700ac3e947d98d9e0ee41aa8145089a38e2323ce990c8d1f4e0a280e88fa33c740bf87c18b12127a14ac2f90bf61e5414a83cc8f7f1b3c5e481c28f730e9c5db47b785ee3b423dac4d113a51c7e38f80968f6720b44aa895101ae243a3d8c4790bc517ee65c85fb1ac91ebe6d2896e87cb02e41f247a588f61fc23d1c2c917f91bf63e986fc8b3b167454e479f8b462a7a387c5850e1d1e761c683708c170b64305479b80163bc2367c47f0d9d0f662c783d88f2b0ea474447938b82323a20ec5c308391e0e0aa8eb08d3f161c52c43f587ea1a7a2f1c5950bc51e062ab89868ecf0904782435d8a4a0d723a4c5b30b121d247684761869e3da2387c58b0e1d1c6617782ed0e311d2e2d6874a8eaf163436383c505f51d4e17e83ce8e9735c462f4485890a399a3a4c30d09991d161d68e8c8e27162c7448ed08e230e9c387c44b19223d4a323c64712911bd61d48c548da314ac54a420587522f22021c20500851b2605f8f5107560f22329c39f0886194a351c28f11b918762d686048c2f17043e645478a8e1b0a2f2c12f025a17722dec0fd086516ee07b8430834306840e740f984a20b3407c82ae89cf139c3688abf1625166e1668e728aaf2364144888889ef09442cd44f5832a1872230c2f1145d102e1478756865f185c458897a854f15e40ed426197ba33e2003c4eb04c2136c003898484c30a9c15b82b904c20a9c23080f309ee05fc45c8ed118aa0992130c4f5054e09842058563065d00f601c803c865f136c27880070b1e1f8c3cf87490fb60cbc3fe82eb0b821494076886f1a1a0cec3f6839b18ee1fa2205c26109ea136c27280070b1e27243c0885f1342385420582eb141e17044d080ed1a1a0cec4f7839b18ee2782130c00709ea155c15382610ac705fc75b426189b613c400387e304c21e7c3a487db0ffa14942dd455789b613944e48781141e26846428e150b7513d644d84f508c2136c153800709ee22e439282471e3a0a3c38844f789b613c400387d089eb118426d84f1054e001c00e858f11d223b43db8905104205fc5e888b90b821464356872505d2199c1238f3288c313940038c8c865f0cd419784db09e21ff42e08c1887cb0e3417c8aff06e2310c25243d785d613da0dec58103790a9e26d80071112001c26d801d0ac50a561d58bc8833708fc0ea80ef054d043e075810e82af23741478712800f13c427580070faa13944be8f3109d6001c00e862a814711442f24007800e00741f28295000f13c4003801d02ae086c07980a31906066c0bf817b176224fc3d8419b803a21d40798d05003a2574035821b03361e4c15e8e3b117225cc5d8893f002603e474e82af009a04c4091846e83373414079821b08f616cc3518cbe814716f40ab800701e6086c051817b18aa2f0a051c0a3003a1e0a051c0a3056200740ab895d08f6001c05180f31c76299c40d858f09ea) (ReplayFast.packedGroup 6 0x9942c585850dc609143a18013018e0b4415c81a50602007c50a828f09062efc2858cf709670e4c475428f85620adc241858b0b0a1b8c4078c570991007e18084f305a20a3c50a8719003e2efc022899d03e6244200fcb4b048a129c0238749003e1852030c74300260ac4063848308be0b4415b82b9142a12cc10982ff0e5e021c0078195046a072401f8d7917c2353c2cc8061101e383a397c0290e5d12ce15c82b1018e1d0c0098a1507b20b4415b83010ef6011c3ae84b3159a203c5be8ea50fde269c3c2803910c91fbe2718335122226cc6a6878e8c2b07cc30a8b5c89671d0c4f784b305da24f23bdc74300260c0415c82b1142a097c1688333051e243c38cccc516f90a3e4f7828f096713ac259428f8e320bb4147474382fe322a009c01305a5055e2418ef680270ac418382b704be098c00981951e79004e2418bb10026078c285401380263cf2063c2b7018e05fc0ab82b1000e1dec47f44ad86a616440b7835e84c324c40ea886482df24dc13089cc82af055c063825d02fe0adc15c82b10ef605bc636846385fe1604109420186921d0a0abc0c704ba05fc0ba826302ce0ac416882b705720e3c023883f02ae24dc0f482010a8a25bc3bd830108c623e442b84ad0712238c1758b7a8ef7031c2b3c2631789080615b82b103d2001c41f82d105722adc44f8bb10796364417e8f5b0686270c61b877a82af031c0bf838f02ea0ac41688157040228544fb88ea84030bf47ad8f0d091217a20abc17f04ba05d413182b105a2243c2418a150ace0f2c7ad8f0d0402143a063c157018e09942c487ef12ee031c13281570e2608641588007056e086c47f4977856e055c063894784860992063c947018e0ac416882b712ee001c49b8df10a8a0f4c55b8a4d0b3e1aec4838bb319fe26424bbcc8b018e08624a3c0c702ae17ec10c40c782ae0ac415b82b90436251c0638a110436120c01f8ed704260bfa397c23503a1031e15882d1057202440a488791ea228545998b0b018e1cbc7b4834912ed251e12f8157056e0ae451989469423001c47fc9e109c623fa4a3c5b3043631b40b7c03f1dad055e15882d1056e055c132858b0b0a05bc0038c11156e292c10d83c9113f227c47f45679c8228a20b7c2b1056e055c13285890b0a162c1238245071e0b440b789f70792271c50a8a1082df0ac415b815704ca16242c2858b0dc60cec1c782d10572086c50a83c906020f642b385a113de2dec5d3816f0f1e03b44d9456784360ac40ab82650b1628541e482d1128d055e15882d10ace001c55b8a4b043629240ab4a4b800e0e3c2a283d30d6a2e2a524c2b1000e2adc1c782d1056e086c519830111fe27bc5d38b7a9467097c533808d1ae1159e2b38c8b02af0ac416881571c822854514c301128e27bc5be415785620ae4048814910f23d440ab4a11860223aa4fbcce106220b842f445678ace322c10c45678ace097c15882d1043624144a389f68acf0ac455b8a1109b6159a508c21b1429233639e871b0e722844390459f93ae276c4ea8d031095030e061859e851f0a3c46641f396ba2d040f98acc8d472adc49b89cd136e357451443e993b21f344f4415787d2055c38a43e985a20fa45198b0a87d32adc1f484e10d451c060a68700920f241c49949d19c822df448f8b60920f219c5108a251a86241a4e5c9d713aa14cc4ed491f85de20aa423cea7127520ae4eb882b124112b648f89d113962d8c42344ab895a12ac5a648eb91d62ddc1958b80948705fc01a49e19262287c480886513c2273a1ddc6b11186343434a83ba947f39f44e6492b8912084e109892a9467031c599475589123b5239ac7350ea91afe2df86be866f2a4419b832115192726263804d039d22ce26d84e51391109e4598427172a0c845c9426986960b9a030cb1f16662c2c5b8826900c128b627189e888d324a450b8a1b0a2611a250ec51b0a4226ca50cce4108ba089c5c64a1587d2139455b49f786020e3c50a89ef93de27dc4e74a158d6a2dea502c4e509a227bc56689ad10ce00e43c449cd800e2adc4e649ff8d5a37a44ff49ab99f20d7a3dac4e3131d1e1e077877288c7118c26884770f0e28143da810b1355283e0d181cc9407160476a49ff93ae26c464989e6939b24c44808a17047e273244ac6311d8d1dc62d083d9112a1dc435684690d26369c4e289db11de270449080f50ee51dc673e877090932df44248b60923b27bc414c4d119f228823aec5bf0b8a28cc3ae891d007220a244fc301071e2e9c5bd8b5f1093227c4f789f71091251e1c783011ca22df45c484e509660e244a349f785d60bbc4d349ef85da0bbc4cb49e19a86285a4e9c9231e56213a4e6c93118d621924c2c9851095271e01a8f0d0dc51dee113845d14962c8457a8ad102121ddc3c88de70ef5270e3ca884315b9055e0ab83e0937727ac4ed818d0f2126de7498d1293531cf4383873f0df62d8c3a049a1829226824d2c5230d65102e20589a3826e25d24d0c5910f5e28fa0abc4e102ad1d3e5678ac50e9d23ae190831d16f51cde39b88ea933b13ac0ab498593ae31ac490493d85de24f239bc4eb09ca1cda066c00705a219ec55b80c9819a2c2c0648a80819b033406c8a6a86472e245408323170526063c68f6892f7103437d87070e0a1cf45248b0088c7164427186b108c61a540ed4977800e)) (q (ReplayFast.packedGroup 6 0xb44083806106de353c2cc8133086e00642b085050e9e23a44df8735106216944d2401991d607142ae8019051e23a418d876480b30adc15c803f0562004c0378263019e014c043825f01920b443818f31000e278402c863d186e2a3c50c405986de01640f389d08237098c08d816f1172283a0b7c11b05620adc009806f04c6033c12f82d107b205bc0cac00713c2062e2cf84d1120d05be08380610041046e15882b7002601bc13180cf00a6021c12f80c905a21c0c0e68007032a25240c58a18819f2adc0038703191625ba064c06f05620adc15c80c902ae0c0450a803f0236033c064811b05620adc0ab806f142a0c04168816e8237046c15882b7002603240ab806f142a0f6418082d10e063bac00389cd038e079c0e2826513a229a4768411b8192014c074812101c9032615c806f00260ac416882b704c6011c75b830107b2046c4b780c902df041c1c888ea82370c041688703000e079c55b89ef109207cc418410799c20c44082c00d0ea9033e16883d9019328144e640c781f601ca037c30700a7004c0298157023601bc1c682b702de032465b8c531f2501be15882b7018e05bc029815712de046c06482d105720524206810715e62ccc06786eb020a2c7c037806082df014c169415782fe05ba08dc0c9018e00a408d83011cae05fc507411b8192031c069802918b6283c7ad825d1f5a014c65f85b881a705fc08d40c997a2032402980c700260ac416882b70572055c4b780d3071a2ae467088ea81a725bc168803f140a063c5788b7d01a60f820c7c9ef1166136c1eb415785a205244b7840d15e62df459980cf0f5e0bbc38540c9879e014e15c80c9018e098c08d80cd017e004c06382630192046c029889b18b6283a08dc8b90e59014e06482b900a6033644582fe80a700a406483c50562098c06382d1056e0ae450781d11e7a003462d8baf02ba057c18885970bda014c1b1850b1ed2001c55b89a1147e030c75d86b2819300a413182b901920ccc0638a0e8193098c0638c6f0052283c00683130229031e00982b105a20adc15c8703000e2adc06381070192036401480cc81b305fc18082ff01a30b5c1dc40cd8e06086c18081570771032615882b9056e004c38180c7020e001c55b82d117a20f6451f80d900522f4415b82b10e0603240b380cd071a046c1b540cd93de034446640c997a20adc15887030572099400a80cd008a0e34064836a819b1e744f780cd01a329ec0688af081b32f4415b82b10e060ae41318029066607a403a8937007e1e744f780cd14f62d7406c88c31055041e0038ab705a20524206897b08162cca066c6fb0e721c6c17681f2818f031c16982b700260ac438182b904be098c0468f311e7a00a40ca800f1e1a2f7c1798f691ea20332063c01f04c63cf40ca88be8187001c4c8402180420cc418f406198da118c180401380c205fc009821880432ddc53d832716f900665bb8b7f16822b3458e8b4b165e008400c40618026031c15882d1018601840038ab70432041c0b7c7c104c9041e2a283d3056e0ae40b7803f17c22b4c59a846d02562c8c083876e82df15141e98a83179a2e1c1938b8e80c3322c03082b705620c0449582fe80c3004c0308265012202fc79e8a0f0a962ebc63c40c380260ac416880c3000e15141e98ab716fe0864251847f02de0c445c3416f86362e3a061c01314860862030c2b70562162412281b6802f325425140138026001c15b8df105720ac400b816702fe08941ec80c300c20ba417f8a8f02de2222030c2b105720adc009801702ce05fc11280c300c202a2061c3d9000e27bc25689cc80c3005c0bf80c7044a0f641588013056e09740b380071be20ae419d818f00c218441218c57098e149c3514061802e0ac415b80c700260ae40b3817f044a0cec0c782d1000e2adc08d825d04c6030c121806118ae2a3c2598e80848716cc11083e6831f0f640038df1111211a40c7891f1b31030e15882d1018e004c0038ab7002e089415b8f1504ba05d413183190c62030c62b8242818716cc2248f21024e030c1f784b513510c665f28355001630dc121411b91d637d45f28c5706e2112408d846e844b159c00b418f800e2adc2568a171436126450f41579f46055c62b8cc50645055e7d18aa7031d032618c8be5154e315a00bc01704360ac400982b7142101662d987450449005e10d8013018e005c0648059017e09942c583c8817f024401440598562001c55b82d1056e0ae402c8cbf04ca1f4c2c582471d8e02fc06187130cf501661588007156e0b44519805881933e8c309405981223d440648736802f086c1588013000e2adc16883070052005a00fc2c50799005e63787370d920322009c0c708be0ac416882b70572120c3a18013003e098c0ba825d02ae243c62b8a1500c20d5c1098e8105fe00fc12180c1063a01645668af1028a005c59744b393920c7630880ab16b1016615882d1018e1d0c009801f04ba05d448782b702ae315c50a848300c2084c17f824301823a0422f82550966071c0a280ab063a2cc45b7876500b22c22259c2b105a21d0c009801f04ba05d448782b702ae315c50a848300c2084c17f89c911d50cc6198831b14f9090e662871900520c7a030ca1518ae0b4418084b2803f0adc03082650486007a30acedf08dd0a3e18e8b82803f0ac415b848300c2) (ReplayFast.packedGroup 6 0x19ec6bf827310e91ef615b831908491dee207877186320adc03984248e5b164439d4409931a12921bcca5517a109b60a68714844b290c48b82d718cd01ce0398241048a09743964073844a01cc13683f7043109b60bf8a43131a0992112c073056e0c643a1826d00ea011c1fb8377044a0442136c74300e60e9c421826c80e70adc03983790666222c20482fb0632085a1bcc073011a12ec15b82c50a7e1b141698508858b1d0c10c4073856e0994162817f0ee22af42f28072858b011c18c870680e709940ba82b7058a01cc1bc47718ee21dea383c03d0e291c162688a0689db2aec276800088c31c14383823f08c11ece4b28d1f12ad1ebe2c889fe8e772f7441444618e0a1c6c39d87290e4216a423a839b08c11e763fc811f13f9109641d876f11be25144b2891912d610944c5403d90761dbc4a2803d12ad04460a481108ef7160c2c083cd0be6143a3b8c583079a316c0f147658b8a170449a45ff881a17fa052c96b12ae02944ba4111822220ea17dc2fb1485033e52180cf0ebb395c0f141118ede251408d81108eab149428f89b286330adc18c474f810e06a4170c19305c11d2601f8e328e8b10dc35f439380ce01640c9823507251cfe17b8c548e7b1edc71f47378d8e35a2184c47d1cae2f9c18489c68e6b16bc132858b155617cc37144039916001a18cc0070e860c64201800712ba004c397c5b5032e3b8238ccc41001d1c4e2db8241001e064c05e827e8e17021c170436b811a0daa027c03f009d1bce2db893e87df153428542e18b6e090466680b5026202bc184800f05c20fba375c6310941181612081750c0a02ba364c175048216dc057827f091202ec74046a380b202b441e8f451ae5185605880e487630bf47ad861483a3090466680b503a2021c1d88f9e84d318c4134463d9946038a30acf0d0ea9152e0fe85608a1707042b0450384820ae41588cbd0666078c285854b066616dc4518503015d142e2858605820e02f4537456788ba2aba2a5c0290099131e2638ccb0a1b02ec04b44c782622bf46a444c1869a143225accbd074e210c62a8193094209e409781271ae90dc6097842e80c300fc030837080b312ec02c41d1848206a40c984bb015d013602681d0896704c462843d789760f5c2c18ec70696003c0c984ad98a212860948131085d1266007834b0941125625d8c2f001d11be23480128813090c20485810eaa0b4c36244698a7e33f4362858108c722640ec440b8422125429f83910abd1026121834d14050fde22c894e87db023400786c7117d0f9e4aa8c5480d301a446943e182ea18c44218e8087af18cc1e1c19318790ee625d83790b1a00345eb439384fe35e40e443798976003c1108ed486d70c940074331858a0f2c198858c86730e9c61082e51d8d0cc65f78fac864f064c79e432585e6088405443238b1a30f40c98bb0863f120c7c04319803a0c62147c7b312a50896112828e863b1fe43028583023e3d4a18cc0070562004c18c831b8b5a150c24184c5177e3dc218ccf7f09c213544bc42df874e210c00985ad0906308412286f285a7078c006834c851f112c1d3842f023e0e4c150426d85fa335209ec53f0b5e2a8409e42438a7e04f2112c44b1446220c68a41f383e6147c291897c83e720e428d8832832b3814761418f8b7e170c4fd418b9a420f0c178899a82df0fb466241518976308208dc71513461dba06dcba9078d03661dd886f13e103462df871512fe1dbc41d897512ca268c61f40cf88fa059445840c988121ef2061c9eb0e82276c1fb8a2b0a3602ae4dd874080df0fdc0c640538e7a1cfc29587408043246c438851b10c900661e48cbf0b063a3a00ac26d13de2e52009c0530fa20ac4009801905720adc037803f009e0c0450a82d1002a008418a818f16ee0c945be404f871a0dc47ce836c8043014c4078018802b0ac415c82b70026014c0378019142a0f641688703000e24dc51f880f004200fc00a80d91e2a2f4c3ce856113de149c5ae89b71db1005615882b905a2004c029806f00320adc50a8703000e203c010803f009e099411c801501562bfc1dc8c5711a902ae49b800707b20b444f78301139a26145ae81f31db2213c74983f30921013e5f08cb708da27bc180812b159a2df4680877707e61dca010c2b105a2004c029806f00320ae415b8a15101e1c0c00384a7034a030c12e80d91e2a008462b830f01562ae416f89ef008e12d45668a7b16ba2de45a58b7f009e0de40a840c385620b44009805300de006415c82b7142a203c061870304ca0054064838d028a1852064c00705a227bc180804703e620ea061c2b70572097c13181cd0156008418080d10c7902ae2608338803301bc15b82b10032055c1ec8a150156001c4f0818b05620adc055893700de0ae4003801902ae0f6451f80c30d5a199c35086cd05a228544f080c900a6033c0b381751e2a1dc4547894905fe10844e840cf82ae0f6415b82b104ca162c11c8585130a36d44e98ed1061a06c429385d301663972055c2b105720adc009806f0032055c50a80c900a60b443818107019e05d412e8061007e0dbc1a3800f0156038c0928efb051e2df2067c95104c90166109800e8033014c3e8805905620adc009806f04c6033c1ec819500de0f64158805900a6046c5f080db056e0ae401f801304c6033c12f80c906ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0a68c7081cb013401e8091003e106a06cc03d0632168415b80d9198a039418089ef06ee06dc03a888b06262e4c4618261937a0c144ea41b781b200f400982b7063203941bb83d913de0c0466285a1009a32f40b386c10cc206dc16c8f1513fe09845b342d982ea041c31883e1084e0dfc1ad833b0e6106de1ec89a70776265a072c0d9007a004c120817f04ca2634251858106f1036602680d901ca26020c5c9a70f0a21944f18a1304c200e41828ac682df004c1f084b481cb0234026817f0e861d8417b801681b301341d3803d003e2b7205ecc630025013601e801301b2013412080bd1816021c17040bd863200f416c81b701ca25fc00982b7009a09041bb83d901b201d4494888b06120c443608451017a19a4665816f03160afc2cf40e5807a004c15b804d0b6e06dc06c81d111160ccc1208c6303c61304199888b03c603942c384c681b300f400982b7197a01340db82d906020c6406c86c9020e184408a42d9807a004c02685b7048205fc1328c6303261c2c01e8013009a16dc0db817f04820de413241b7807a004c0268241036e1bca162c713002506de1d282fb1de906be1208cbd02ea05fc198404d835e01d4026803d056e0c640db82d902fe0b1216cc319036e013401e82b7035e01d416c82c59c460b141ec897f125224bc26883350f1226b46a6886685b33adc0dbc1b704c606ba0dbc03d002606dc16c8193117d0b660d780911e790b164bf82ed04eb13444d641b7807a004c18c804d056e06bc046836918b6090404883ed0cf601d405f8f3d04ee29b44bf8e230b2224a4360860909a224cc3c48c0913e506be026803d00260adc65e817f063206bc06cc16713de385406c41af807a004c0268cbd06320adc0bf8e1502ea059c1e582e901b324a4396897e809b0364131803d00260adc3a181b701b2166403a824106320f641bb82c5020e013404384bb05b2078c0078ed5035e0884293859713de0c8c1b3827704ea0514099843712fe1afc1d8c4d114490d9e259846b0aba072a191ce41125d0b6618c8013009a064c6208d7904f204c47cd82271c820e44138404d8026166415b804704ce069466283331116025c0f1806301ca3d04260802902460134309856681cb0d3476a40d9863200f400982b7048232f40db874302ce036407285870b0212ec05683670be9039601e8013197a05d412082b71daa0394110834c81cb00f400982b7197a0c643a181b702ce036416c861104ee039216cc16701b202c431e40d986ee0f644948cc512fe27bc06c82d28543164460041b7807a004c120801f011a12ec1918263007a004c15b801f0122023425d8583064e25b41e3413d88861afa067c091011a12ec15b80cf02ea06da067c013056e3cf4039c193036d007e00982b70e8632f40ba83b1003d00f615b803d15560c64039803d027a033c10a82a0819f16bc0bf815717a2127c45c85890e7e31c2039c31900e6033c420876505b20c263b7894512ea042c4ab42fb82fe11fc2408c5519790b6601e8219074a05fc16c808d192a1cf425142d984ca1edc1e640cf807a033c16c831904850b662d7817f08fa290c1848734819f00f418c80cf048708544bf40cf88fa1cf45214073807a0b142a3403d856e00f40398091019e01d412183191c82158c4f7897f1c461d9446182d389a22752121c0cf0632103c3ce8424844b0ba44618956829b160c2c08ab10945033e15b80ce822314fc23140cf807a01cc08880cf081e102c3a180910811033e08883f7022200f4039808701220c644a5801502fe11f452182fb1cae0b640d189c70b0a033a088c03d00e6024404381110432090c29f85810a120b4c0d7411194861d74112407386320adc03981110482079c65e8cd1029a106c20781670b620f643b28e151cde390463689ef13fe1182150ce15134e285c498878513e20984077833f0ad505360398111048216c465e8175029a059c15b8cd103ce0c647378c6d0e3a38544f78461081e39043d7414d99a20cc2088c11105420532130c261142d0536039814d08360c0418a8391084d0a8601e80730222053418c841b13de0c0415b8e1508961c3c132816702ea3c54318842d06760c5c230891d0d2e19844a2835b06fe05141504461942e24c443289e3142607541828b6488370e9c56e414d82fe33442c585890946389c76341118f7a01ce15b811108160534207874300e6102618c801482230adc0a685b104860b12039c5b1048201cc0888c2080e70904039426984d2003a19cc9e513aa0fc45034015860239041c78014829b0b1415b891508de0992039c2b704ca05d403981e3112204462c384891a5901ce2c18581079a3d6c7868ef6807b01cc01e840f029a0c6408842e78ec208847b4414d829a01cc01e85b104820adc18c8cbd02ea05fc02383390e0d00f601e807306320b9c088c2b71c4601d40238110807b0adc0a6807306321d941738cd71ad610244bf8461008e00f2204c17f04ca162c2c48245048e3ce425142e7829a01cc3ce414d8fa61dc42d8807304820534199888b17ae1634246817f0811053618c80730ee20adc3e980470b6209040f3877b0292180c0c98e6f18aa2ec411086c705ce11fc33d87ef083621e40a6883b0ff318440e28ac48fdf16c443a827c8fa71dc412085b1056e1dec0a48073063232f40bf86030c22) (q (ReplayFast.packedGroup 6 0xf4027805900c205d40524061802616dc65e8c630326033c38f4059802605fc24f815708fe1d3c034404f809a004c01e85b7017e0adc00f81d100f61814281403d80c2098c0308075007a02fc039804d00260adc12083190b42007c05583d90682013c72086ad0d76199c33a8225048a016404380b71292064c631858111e102de32c822880b316841ec834100b1013e15b804f003d02ae026801300c200f405f801f00e60adc24f8c87007e39043b4858704ce069404b837300520524031856709423d02030c03d017e007c039804d00260adc12083190b4232f40ab817507b20d040278e4100c202ac4a480b712e213ea055c6bb1766089c43e86bd06fe1fc2030c3410b420f64027805981a202aa01ec03d04c600f405f801f00e6013400982b704820c6464583d90186021c1eb859900b200340c98c6300c2165c1bf838d007e1c6417f8e4108ba089c6bc8be102662e5c0728b47150e0afc24b86b30f21030e05f80731916013401e82b7003e0c642f580c30292390406940c3819a046201ec0bf003e01cc0268013056e0c6465e817500b200f435186110c2900f644d8201198a1174113803d15f102fe02680bf0186023400f80130b6e0adc1208325058902fe05f8263009a004c05f80d900e60fbc1208c3d0b060f2205fc0d9009a004c15b8073003e09041338cbd012208842c080bf02de3cf413b81af151e31520d7c1a50b3215342af838d007e052443c856682df064c47840d9809a004c15b801f01860234048805902ea0c9a069c45d044e046c59b40c3809a2f5400940bd83822bfa039c04d00e606bc00980bd0b6e318c0c980c3019f1c2c00940c3911601a6034809680e706bc1318219009a004c05e81af063201cc15b8241003e030c54780cf010e003c0c9848111e1033e1e985451be2168466280ab14ae297c04b874515c1030e0268013017a06bc03a831900e60adc6f885a10b32030c04382d90b02128c1748c3b02de1ab435d86670d36062c14740c38b42331406c40bd803e08640bf85fa80e7013400982b70186033c2db81d101a602f40398587048216dc04b806304fa04c44fb8d4881a709046aa808d0975033e00985b7048232f40ba80af0b0e034c25d40c3803e013400982b7063206bc06782430186021c25d807304263a0411ac2350395030e1ec802100ea16842f5898f12fe1ab435d80c30cce2ecc1fa8dc50f66235a121c04d035e033c00f801304820adc18c817f148611f418a82e90726160c121837d1c8201d42cc816f08ba089c1918b9d042e1732121c5e906c6184a0d7c04d048e004a069c0b71f41013615b81af01a609042d8804d0a720884121825f0b621c7a12fc5b11285090e06985b1035e08843b485b104821ffa110c241003e30f40c9836a835f034c12085b1003e013465e815702ea08840d740a58bee0292110c211151e123431941af81a632f402681570b62090400f8469035e31b401f8e3304420dba0d7c5b1035d034e18c80d30fa2090a069c31901a6090a083c45901f63aba072c9310f0a27c44f1875b1401013615b804c814b02bc007805905ca0b6c054404d820e2aac18c804d020e1ae422780e500ea097c01083d905f602943b742fb8632246212fc08700ea1ae412f817f0632249c64a84a31bde0ba41cc898f042e0bec2c9895685f71ab433383c112ad0b8620288c2842f147c41d40e58632039410b42d9848205fc64a87370945091e1208cd1043109163b9877719d61dfa114c9bd1382376c4e242259242248c675892c820f0864026801f063205fc14a80e500ea021c0838c8b1be21d9418e8e41192a08942514107809a007c14a810702fe0c640728087002e06de2cc807505d230ec0b789270d5a199c4ab818b8ef20f020b7c593124227544de89c1060a1e1c51d4107863220ec28f898e81cb007c66887f3048a091c3f6404d8632013410b40d98cb2255a026c04d0b62007c03d82cf17c503260ae81a2809b0c6410b801f063205fc2fd804d0b5e01ec6f887650a8e05242068aab107608a44c580c9105a11e4294859310be246203dc17f0bf6290c23e82f50f4e3b44132404d803e05fc2fd831900f6263c026883b0a3e007c547817f0bf60c640a48cc501b21d94768826500ea20b43b2851f0b261aec34d87cd13ca248c06b89e681b305fc2fd85eb128d013618c898f029233140bf89271076147c026882d00ea1de41328d0d0b12374203dc01f02fe17ec18c831d124e01ec4c5871511be261c48c89571d3200f43d985a9047e11e42c98d2e80f7007c0bf85fb148611f417a8ed104ca0ccc76a81a306c611c411a8be1039101360a4898f124e20ec28f8659105900f63b7871500f6255a00fc2b90562013401e80d9003e004c1208d53075a357c25081271995007e01e8013056e013406c8319003e0eb42d0874306ee0c2408388e0803f00f400985b7009a090400f808d02de0b9a00fc013003e06ba06cc18b01b2039401e8013009a06dc12082d903261bac170827d024e357c31942e1843209dc2a6855f1f1618641c842d9807a004c02680d918c6160c256418b81b2062c043803d0026013412083d683170c6401e8013056e013406c80e5036e0f644f78047197a059c0ba82d91e2a22541bb85a1062e1cec0c542d9802632f41f0824102ea18c407d85f4836f09040bf8cd1010e) (ReplayFast.packedGroup 6 0x5441734115803e023400b85b1048204542c683a91792007c00b82410b6204542c6860b0945045608a80168267004c627411580262dd200fc2b7002e007c08a82cf181d045600b85b10482004c0ba401f802619ac08a814d04a6066c0c68133022a161c0bf8f6f003e004c016840d0292069c038806d0bfe06bc01f87f6835f1bb427786e8834f04cc08a858702fe066c7b7801f002e16c412083b70e6e0b8c01f836f02fd066e00984dd022a05fc0c6819b1ad61efc038806d007e005c0a487f7002600b42ff801d0ddd067e00b85b10482067461e419b802605fc1e782f90df90636207801682ff0adc0bf4185802619aa0bfc01702fe16c465e8241002617c20bfc11502fe005c2c385b1048231c424e417f822a0ea41d58bc9029905d60ba814c82cb05945d84175982a30f208ac115002e16c4009814d17b61a020b7cd6b0292069c7cc879916522cac0f78b2c822b005c12085b10b1a33bc00b85b10482053424d816f1cde04520b7c0130059053665e801682670adc15880170b6209045df8c3c8223262c28c883a81d31a744eb40e58622045206cc74d0fba00e43d040178562005a069ce6905150346436884f0c2e212a067c94513160cfc4b540c583aa02de6358d270f25005e15c801680c33814764401780c2257400b407b89d225fa00bc0b7002e01ec35c85af056e001c4ab80c31076246446f8593047e03140ea85191e6a1e4a062c5271a7e176a03dc01300f602de03080170b5e0442030c0b700c2263a05bc061002613bc3eb40a5844620ea030c061002e004c00384830a86391c2a18f551ee5018605b898f016e004c435404d83a60cec6334017856e005a01ec9cf0f0a278c0c68738802f005c4ae8017009a00f44c7801309de0462026c31b000d00f618d8017856e00f40098061007a005c48a8058807b005c12e87c0803f334c40e401780261bf4026803d002e007c03a80a5018a001c3b2897511be261c4b2891912ae16ac4c540c584220392052c013080e03140528119130e13644c740a588fa0292062c01300ea101c05f897512ca24644ab85931a3a33aa052c349018a374c76a404d803e004c048828b003e005c01e8f69009a029400382110f19029604881491ea202340098c9504c630842fd84a310f200b417b834f02de253c2eb8700809b004c26e8013012201ec1f3817b191500f6026803d002e029400380c31076146406840c3800e262a052c01301b1013601e801f0026024406c807a807b004c26e80a5002e007c01e8087009a030c003882101a1030e49583b917923372026c0a5002e013405f80d0809b007c01e8087014a001c23e83b91e22337201ec0a5002e007c03a8f511ad602dc41d898f124e00f428f804c816f004c20340a5803e004c04880c281330fcc3e6401780261bf400b831d014a02641c687f081330294003801f0132098c18e8091104206dc2524017803e02640438091014a05fc0de8263002e05343ab40998132029600f82631915007e00f805c80c3001c3a3811880bb004c37e401f82ea099400f801302f6017405280611c82328409380cf0c6210bc0698125016d034e0158c5301d1033e7208f1500261884003896b107624644c580ef1635029602e826502f6007c14a80a519ae05fa052c47d11e901760ba826502ce007c00980a5052a101c3eb80d3019e263c41d8987123201744c540d381a6263a052c0a5003e004c0c28aa31942049c0998d5f19bd061666b80a584ca004c0bf8aa30bf202920bfc007084905d600987db003d05be0cf8f5502be1b120abc3ff0fea1fac1f887e48267049c22c843081cb14fc0728e788233001c3eb40e599fa38240f140d9846239c2069c83b0a3e0346493896b12ae1dbc4b2891912ea191c2c987c8803f004c00f826501a2034c03d853f041606ea069c265002605ec03d853f129e1254097812b09f5034600980c2819f0d246a840c3880e0a2a05fc755108a1474438405d84460172030c47d00c102de3fb8620814b1e0c48b40a182f62f0a00fc01f0133004c03dc0070515007e0098265003e11f4245818480b3004c26e401f8026099400f818500260164132406199fa1b1202ccd510c1e0c5c5e5802d0bd9007e009815502f61b1426e40138562004c030801f0b6601ea009c0590026018400f831901321ed44bf409988b6355a030c01f014a018412080a1003d018615b801f12ba0c6403080991be21d9402c897f12ae0f64356866705de2fa451640698aaa07da030c2b700d2335c03483a7003e16b405b8c1100b202347b480611da22a3c3c640b780d20b7c00f40ab816220ba04cc099003d01a600f8069014b1a2c00940a1832e180a034c01f12ba0ae418c806901420164493898b131e144c4bf85910d7619d448c876f12ca25d46ed896a8143007c15b809880f709040cb827b025a20ba034c0690482007c0cb8073905e16d462640698572007c00982b706323cc4034861d07b202643b2895d0042171c326883b0ede237c48c896b0336262a034c307003e004c2d685e5056e02643888abd0632079c41d876f0e2a237c4b2891912d6262c0778afa80c3007c6b885ad0e9616340ba84f480b33cc400fc2b1003d013e6ca85151b5501366b586c10cb219cc4778721137a27145f589c0807b164c51c80a10e41007e15c801f009a004c15b8241017e))) (q (q (ReplayFast.packedGroup 6 0xb5467888d503d60822052ccd7003a28742da81970466164418f8527044e264435f85a312c900f6193803d014a16c400982bd0596362408bc19312bd04060dc83c6814b00f41938013003a040456d8117014a11740cd8075029608d407b80a905e6056454b4235831e164424783410d5a18d41138235111e096c2e585711276211c35f414b8336007401e832702022b6c21d814b02b22a5c5d882ce8337052c1e485830369052e193814a814b00f400e83270202335c4088247014a066c17983450151029624783410b2223943588695011225240c980a50b02338c174882902ce23c2052c27b014a0b660988d74848f0e9c1be4235911e05c441d419b9bca003c0acc19310d1045e00e8327007a0aa4080c0130b6a065c119883d05b2063c0cd81b906a604043ca83cd02b2045a0cdc5b5032e20f416c8013033601d411a82490372203211ac48f004216440c786ad0c6a20ec44781710b9619e20cdc5b5032e20f411987951ae2045a0a5c013057900f6193801d007a004c0a58a650579052e2478377029616441998013118a0af20a5c14b011235c41238969032e16c424783770026066c1a381330469091e1238d23061a2a5a0a5c48f06ee004c2c8814b05520c8c13f8332864716c466a8c5b057a092416586c7064630821adc999060a26b2154c48f0431052e4ae8f6b19ae249c24783770026164435886ad0d7618a431a86431222138c33c88a10f1e231c0a5835e807b0c9c00e848f06ee00f4154835306b62b6c10f435b891e26021a9c0890026123c2da8197046635c40dc8ee1022e3954472800d18ae061c7b481008553123c00e8377064e0d4c66b821f04ff0e9407a8cc8843f164419942058b7e1e444648873040a26d2080c22708ba004c2da8197107a03040d282670396087c6b881171bf2040441d888f016205c413f8b031676197458c403d864e00742478367043202242478013046635c401e8187001a045a01ec48f0026065c6b8819b0b6a0ddc1ad824910b60aa401e419b874e066c6fc82bc86cf123c10c832706a50d6e2c8818f0d7619d4113845d071e20ec4478171168a2e9c3c78a0b13d224e46ed89f886a716d42478013057a09241e786c705f90d1e2c881b90667134438289f3135a27941c1841c864f2fec1938bb0866302c45dc432783260c9605886d886470764246431998e632f2184c197105d091e125824684fb16d4767827b04fa066462242e7832e29a479e8ecf05ce2272183c19302e6072a17dcb150262049476086111e99097e007824d04bd0b9e05d882e85cb02c4658827885c712cc71c42df83a20b6e05881971d9e20ba16cc3a7151e201a167c2f3068e22a2162c2cf18a10a5e1658d88852b092c1e1428f84221bf2077c0ef1a1d0a0e040825a84ff16442918171177907fe1c6853d03fe2b8a137c475035d097662d8186848f064c605424580660af2121c53f0d8508de1828b9284530bc41e042259226348a110c5b10a86065c18f421391020a244684211890623b2105c5bf0d5908160b88a3083f7088c0fd4201847a177a0cac48f0329002e0058b1683ef004c3b341ef80263b9a0f3c3d10b3907461d487ce8383164c24841bd8b4615420ddc5c31cc506de2d18654826704cc61841af8b8609ba0d3c5a30d5d067e0e9837a804b0e9c67188af0049066e1d38ee8831b160441e8c94830b0bdc767879b192a30820bfc5271bc505d61828ad682df16c43d18dfe82cb03fc409409595b602520afcf051e0505761d282f711a6054617b881e829b3da467182d70ec104661d28d2306220bdc1e3411580ce026a04accbf074a0624469809481eb2f345f840e5816a1e92068c53f1cf1033624c8f0d0c622232052c127188d025e0cc80aa811b0ff460640598a7a08c42b0401f93d61ddc49180f511e5005e15c80170482097c00f4027992a18ca00fc02712ba005c00f802700b2023405285b10f4e025c25c8960814b005c02c808d004e066400f8241090a3152046c185002e009c00f824119de1a7c0a64059856e009c4ae801f004e004c02c8237005a29d408c40598906150c72340278026009c60a8059004e004c0a68333033901660098027003e005c1208d5502be0672013c059004e005c00f85b10482143413f405980ba005c00f8027011a090464a8d54804f004c37e801f002e053412084bf0b6202ec1678282803f0ac400f8263004e007c0098059066602944ae819c814b0adc0c6801f00b20ccc0f18013005a08c40b74059803e005c1208115003e005c2d8801302a2067400680e502b900f60b2858c804f007c13182b7002e16c400f805902ea009c0bf8241033601d406680131ad60d4c11b80070fae1d94068803d07d205b40528b3e819b005c4ac801f002e009c12085b100b205d40cd817f111603343a4419b9116120c2f58dbe804f0adc013817500b2007c03a8013046e011c5df8f71108206346b58ac50f32034414b86f8804f0adc013417f88f61e9a013c01702ea007c02c83330482004c11b81e3081e05bc013882e82eb007c02c83330026067a0a8c0170b62318a02cc0170482007c02c811595da16c462a81991879016608a805881cb0f1401680e4822b005c00f808d0482054408a8aed1792007c04680170482054408a8cef078a132a0a8ce87040a0a4a08ac01f011a005c2d88241022a) (ReplayFast.packedGroup 6 0x8662da847b032e20d426442158b2a223a106c5a1031e2394124847d1aa508260e886851d0d0816293813b88fa297206fc4050882258c06f86250da619bc338838b07022a5433286890a6e33ac23380810275072622081c884031b5c61d849c83d711e40f541cb8d9e0df41da8972839311946748dc480973c3c02541c5849202ba0e0c23d008106e617a8ece80df1bdc3a687eb00de1f920cac2731e0d064e11e89d28033006400e84e90fad05ce36a85d082b31e2c04089d682af27540408788829f00743eb414b81d6233a09ec74d0fca055c0ac87ea813f16fc2bb8a0d13d6276c3c883f1155900f6125819317b6196c0a740218a561afa00cc01d0032027c01081731d2e0852010c01d042a0074010813d1316006401e8957013e05cc0cb8a69029625ac00987170b7e0bbc28a859110de1b0419a86611136385c384414b9e4231dc224834f023e38e209ec01d02e61cbc10a409f803a08540b98969003a00840b9872f131600f44ab89650032027c4b580130e2e110c28a839b0b222f1c3848e290a4e04f204fc197013e04b436c84a0827b168c09e409f8ad2065201ec021013e052c65f83a50b6e065c01e8a6918063cf204fc09f003a08540098021091e16d40cb82950566061c79e40bb930e135c4c7409f803a085400c840f004216d414a8197003a004c4b280190b22123c38b809f131602ec0dc896b08860e7c5e3870915fe3cf411781868177145438b85a30b22263c2958d5d0d7e0cec21b84431535027e00e80130042259438b85a3032e16d448c85c50032164439784830176263c4b5851b0d5a110c1cf8de70ce21afc15f852704f2027c26641b9832e0e9c250819584f2049c1b840bb832e16d461e858b089a128463d842e8033007410a801d12ea164400c80bb02e61cbc347898b11ca145435686930cce0074009872f1316145444784fd12ad02ee00c8197074a065412488db017620320cac01902e6008400e80130e5e0e94173898b111e11dc2e08919040220ea00cc021002600742c881730e5e262c28a81b90b823dac42d8717057e00640ca41b982e60064397801d0eca004c010898b0a2a164435686930cce223c0e0873309fa1c8200cc1b90b6a0a540cb8019078e00f461e800f05aa36120cac6bb176606540e08b3d116907064ab8d8712c9065639985d10e5105ce00e87b4807b093403183088043008415981950042092401e8013003a05cc1648cb482e70b4c0e0852302e50706268886682e70bbc2c884d113ca23040b94195804216d40da40218042052e00e821480830fcc0e240218042052c01e8013003a123c2da8197107a07040ca830113de02c40a2827902520aec020809b09da01da0e0c14b081e08cc01e8013003a16844ab867909c6231c4f48a2b047a0fcc2d181c08043052c207801d007a052c0108215046606544ab89650b420e6c1f988bd128906560cb80b1028a09e40988e388043123c10c801d007a08cc2718957091e00840098591039227a474a817387e605ca0acc39b190105362df8f2e8297052c019814b0466056400e801309a21644503886711820bbc202852302e5052e0e5801d007a052c0a6848f1c8208bc10a80c1034a129c2da8197107a35c426486cb01622d445b98b0f04f2083463281291649053601e814b003a05640a6896903290536009801d029a1cbc0cac01309a2219c2918194829b3904247834111ca16440a686c1116a22944b188c882b300f40ac41eb873622ac3e641db955a1e420e7cfa90f99052e0a581cb807a0074177895683930bbc4ec41c58736169c517419b86921b8a0cac59111820ce40b9c3bb0ae615d43be81da82b300744ab414b89c6123c10c801d141600f44ec84050026231c247814b029a00840278033032e16d44f48221063e2fa451585271006198a0a6c591118609641dd414b8b7e17145158f6b1271037e202839b08823012052c5b1052d00f601e814b113600f40a5801d081e123c11280a5045e037c0cb8f9b086e158429385910762297c35f852104e9037e1178307039e05345e140a5807a02940c98bb1003a00f40a580a5032e123c112837706160114009840f0b220f241e3825d040a05640e280df08e211b41bf843705d205cc52f876b0d7d05ce3c888731a9a26d20acc0b10c3102962478013014a053419283c704ba07320a6c30b0026037c544846d026209e20a5c14b0552123c24381970662036c72a414b891e0b7c10c411785ae1b8a052c48f07920ea43a9403d829a00f408b82c4807b00f40e580a5029605340ac8adb01120c9c00e8173044e23942c8898b130e145435d8bb3115a26420b9c22f074e004c4a481730326072454484a104f1056656d843b03360ea4167414d82962b6c01e80a5029600740ac81950b220ccc0a6815983362b6c0ac41cb891e052c10c419b81122a5c44e8ecf058d052e16f80a5011235c40a58331078d052e0cb848f18b20bf2052c0a502961e54162819304bd052e01e819b029609fc052822f003a39c40ca859108360cca0cdc48f043202940cb82c4814b0074052803d029608520acc955043e14844a2414b845e16d40cb883d039622743ca8eea814b0294247879505b60862052c2a9003a164450e8cd7031e1ac434a80a502960cc41e6414b864e065c01e848f05d2316c4d58167039a010417e8bb11bf2)) (q (ReplayFast.packedGroup 6 0xc14175825715d2388c21b88dd1e26183c70080cc81bf0fcc12b40bd8fb2322c0a280bd05c5031e44d800080f3089410c80ba80031c2441d8bb5013a01e40004045844a0014063801b0402259420783e5117203cc3938987060a20ec38a84010e1201ac5da804500722b5a063c225017616d40cb88370201029673a846c813f0a742e740018072011c000407f8b8610e43414049917211f40e28048800b0074002404b91721c92024c8b919162b7c77c8f0d0c1d009621c8966803716d468280e9003500164ba8025043e00144c7895d007b137c4c34005800a223a00dc5b51a0a086c79b8836800b001401281a502ba08940358f03107637743b785bf007a16dc1d680b50036255c08287c5018e012412482bc807b00940ae822500d606943b78ddd10760a442ca800504ce3b7404f87c5007a261c2da8d05043620dc0dc804a807b165441d8ddd1dba027c3e285a30d5616fc37386e5060a037c01e8957048e044201ec4410d4234ec35f86b30cde04e410e8535180a0e841ef4005911e087c012803d044a06944c7895d12d6261c34785950d563b7421c839f180a19bc33b8c491a6203ac19d8005123208f40d7847919f618b2002c5b104920b2c05281d9000900f6447815d044a01ac0c78025034a00f403f80ef1e0637744b5876f1d763ea44ab89b9073a009c64c8c81018e246419d8111049236ec633815b1e0903be206853b016a086c005809b1941031e682821b03720f8c0c1407f80d60694113845d1c8220ec7d4816b15f2179c5a3403d804a08940d2803d01ea3c0a01ec225004a16540d2822708ba00f441d8ddd1dba027c3e282f90ffa34140158c13130e0c4c1828a8d182a06cc5aa403d8522165411a87290e82027c40c871a804f020464d80ee804b223c03f80250fae1a3c0ae802712d2390401e88b903c6009c2d88119036a0af201ec969062a39042ca801913c6284c4e783050b4e294429c834103d6285a013c68f0b620894104802701e622e43dc8ce3001e06143534027874e16c423e8221007a308418a824d04923b3c08b8268804b165403f821f0032009c40487a10ff6202c03585bf0e9a00943f28405018e16dc1d681050fba042c1248e2519de057a085c7a10b2a1f0c08588050a32075435d8c8119121a6c2bc80eb102a13fa085c47d03350416292810a818f1f9440585bf00321fec2ca87eb027a027c4b185190fba1b4c40282051529009600c87fb00fe00941d380190ff6202c3d087eb013e3a1c3ee409f87f214941c1814c804f01fc11280c7013e057403581190466041410685950016044c71186bb0d5a2ecc31a80268233103408d4027801622e403585b71d6e009c08c816704721e4414189da823322e41d685b71d6e009c64a800f02ce08e424e82d504b6333c0ab8e0302b1044e45c8948820b22e423e8adf0c1e354c78f8f0d0492041204fc225045e027a074c197106d027e112821f01d201ac41d8e4102361654089809f11ca04647118965039e255a08cc8b90d9e003c05682c90a9a3d0c2b0409f840201ac7208595191611f40e5860f02ce337c395809f18ce074c43181190eee03744cc4119860a3ea457b4113840222e4035811303d225940588e4102323b647808a2482333904220811906fe09c42f68131007e1fe413c4119888205344ab85190c4a2882089c1cb1e2503a67208595145627a407489d90b7e258c36986c1152a08146f840c780fe089406380f31172108400740c7844a031c0898878818f01fc11282090b2a087c074806b19c60ba408c83a7117203cc00780ad1d9e2a5c063411990761c5c38489af176903a62ca8a2b13d21ad405f814c80ff223c3eb807f044a0574074811903ae25aa08cc68f1c8103a64b5807f044a05740eb868f12ba16c42ca8eef01d208ac4278119086e37f46ff85d9057e248c29f8192823339844cc8539023214644f3422b887239841158867135a14e4125811881d3170c4ea89bd0b4e0c1421c83db0cde14e407486a084971464510422b8b4e0c14312832b15d1078e4c3883b12ca080415a83051232078c0688b6903aa262a08dc14900f2027408d8aea83af22e44ae85b101e62ec4767858d08e611f43478595130e25940b781af047a24620aec21f131d04661ce85c3083d01fe03f87d681eb0bec10d811880ff087c0ae822500fe044c72080b504661e94005849d12e60ebc07a41139172260a03fc98f132222e403f81d710aa08ac28c86cf13ea003c39780ad15be089c08941d7917201ac21e81d7049619247118f1308fa011c3078249015e337c5e6845d17422e7456c835906b5092e21e88b90d9e3b3c00780ad0612044c56f8110822711741008a5f0496044c1bf8c35057e3d0413c8611093d075e45c80f317622a5c3f1800f03ae388c0568c8b0e5e2b7c188845d025209e43088391066d01fe4b58595031e1a843668687117201ac21e86bd194e0dfc4a286cf1d9e003c05683090fc6092c56f8fa7057e1acc2e9807f0ade272c640878884971174100827082bb087c4c7815d08261c520aec01912fe22e40358bb50e2e25ac21e883b031e057429285190e12262c10486cf0e5e01e404e800f0016117457c415d8b2a218438a402599c600940ae4235902e0a4437d421f89de007410f87d6845f16d42a4421f803a087a112c01912fd087e00c897f026a) (ReplayFast.packedGroup 6 0x2415982b101c2037c07b842301df0bfc05440e181c2380402540e1856600240bb81e50d9e38ec02580ff01dd0026004887f0012038407f81c281c3002415885bb093e04c45f6400980120384066c4b7041e0332070c00901c2040407e8e2b0b79040609880fd08610046008890081eb03dc2c280ef82620aba070c009056203dc21483450262021a060c0e10091002615680c1069203d422c844d056603041a4834501ea0794004855f1126149c0b18161056635bc1598437026204bc22b82b11ef6381c003859706822e4435f861e80130acc15a80c106920d1407a8f6d086e07940b18d6f06ca0d8c09284570562196c2cb80ef1c8a2e44003852706820f1c004809b1c821afc3fb879081df07940b181611ade03ba07ac2b101ed03be7b68131025e115c6cd858c81830ab421983a70766349415982b5007d02ae00088de80bf0304024405b8b4611041cd83f10b7e164c6fb87cd029a1b0435f86b300b619cc1ba821d00be0f72024c0ab009103a6000862a81cb164429187e681bf00340c3404388f214cc28c81d5047e010a06ccebd08b903560be84a500ae00cc15982e91d6611cc1498c8b0576309400981ed000e261c3b284d701162f644ec81c1118d034e26b862a819b03fc24c40bd8b4a0b0c61640b58b7e16440fd40b1887a1a940bf86be815f000431140ad8b2a0ca2055c01300cd029e0008e0c81431d6404088ee800b00143af409788820a0454a408b8002084c4b2407388321172021c2c3054500ae6ea834d00e615946ea80430856022c015847b1dd2305c1a7853d1e3502560bc800e8057010c0958dd500e60254700897300560c442f640958116010c03880730abe15340fe809501f6126204ac20302f61e5a049c0010509022e039849f1ac2157a021c08b008635d466f408b9baa11f41a74043885204fc06a80730abe358410186f1093a0b5c0498087024a010c11882bd12e604740458cde8127080c0098230810f38ec157407980e615942af8d61093a127c2f9808700f20494238408788522a9203cc203085e08c40bb863080e7000470f8c8b00e605dc0bd828480e7387c23e860f0be62e6c1d380730bfa35d2039c60f0be611341c840719c3e307430784590be501be00b85b1050901b600080170509019e00080d280bb024c047804880ab00042dc4003869a000a024c001050d01160008780805b0ad467e402382aa061c0098d768017002c145401d8b2a1ac200dc13b121100460b8816d10ee004c3dd400b80260a1a002c3a307a9000600580050002064400d400b800a0f44000801304aa099c00882b70016030415c81f703de06a405a815b080620ec118803f03ea029c30086410535002e00080050022002c0098022801700040028011003a16dc252800b0386054452a402382f601242ac401d8482004c132817b009202ba008c05d0001001600e8001002200141208096800b000400e85b50036001400882411dfe1b1c13184a480230004120801d000a01cc00d819908f616d467780670dea31ca002c001002e00440008241003a02ac008801d0b6a006c000824104ca11ec0bd8611032a001442640118036004400e8001048211ec2da858d04ca05ec5d882b9056e02543df8005024604c423640118002006c1208265003a11ec2da858d04a611740bd8bb11ad630f430882b9056e099c04a87bf00da01c402a8723007e01e4008401d80020ae400e800104c6000400d80451d6e0adc023840300262c34481802d094630ec03780230e2a10044b240238e2a261c011896480df20043f580d9082e05d2022c0010036007402280870f7d01162fd84030562005c15b8013005a01bc18c806311360524136401d8002006c15b824104ca0114056817b0562005c009801d0fc2382c05040ad8026328405687be81431f842d08957033a330c551818d1c46337c24e82e91d8e1d42022c0450002090400d826502f60adc5e180a11136025600e8001002609040168cc5008e20ec4ab89450e2a01543b7809505d600e46388ad4812b0004009802d008e049c13b81210129028615b80130562005c00e806f907616844c7851f09de01ba04ac7d709ce1dba022c001008a004c05840458002006c0228d6b048209940bd82b7002600b40ce814f046206b203cc1bf1525011612080a104c900666d983c08003000415d80450002399400c4045803202f423d85b5012a01140668079184602c60588ca0819b00641f580bc818f163c10a40bd808a02540ce802b05c902ee1c48624812b011478140498b0e11fc0244079822a011400780ad194101262db8ecf12b6003a00cc04500322c1a022c01d0002011403e8224808b000400d805702fa100c05d401b803200744bf400590b21632000c01d00023c0c00280b118e900160028001028a3c0a000c22500361dd400d8005089e089405d88b900360124002806b012a321c00080e5001602d400789410ca1006e1128005081e006c1128079008a001403580c7017a255c0668817114a225c464839b07e614942df8e5a819b36c44ab806b1986033442789eb13321ddc2df852505d600e404086c101da3274334833b01d610cc0c540cd9b62255c06680e91c4623946c08db101bd03a60358db11916059c07485bf0aee10540ed40e99b02037c2928944819b36044ab88b910e6219c42283f30b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x21c05d80b909a2280205dceef021a26f205cc5ad130e02e404380d1017616c4268890081a311d423c8a16817702a411d8087017238dc2d78eef0b5a261c00b8db10afe19a40d789c11b6a27c2043c0b90b5e38dc77780a900de16b44c3808d002e36c42d88581093e127418a813105d235b41de86630cd219b404380bb11e61ec44f340bb860a30145a98439095215fc47b408793be23ec4f68087141102e603785ad130e02342d78581017202ec18a800313d227e450583050b0210e4097833b027a2e72001ceb3000502ee05c85af015216b44c380171b6216c40688a0b121627a450d80bb13f1034606885af1dde02a42d68987011a16c42cb85810a7e1b142848baf06760c5c086830501e629445a98b9f11f6039c500410d91e627744f1823b0b860432079c305025e2fdc5288b5313e223dc073c4af05de08ec51740d1815216b44c380171b6216c42d7894d137a23bc4e089cf017708ec13740b98b5e16b404680b9129a153c130831507120e5c5cc40b98b5e005c045808d0b5a261c08f896b087202ea059c5810b0629742ea8cac8153005c447409d8a7e000c0ef813e811b16bc720408788f20232038ccab007a1f5a033c07d0125018e44c85da805b029c009803d0f8d00ae09582ae804700ac011895d01e639cc22d812d1c9100ae016800301e60d3c7b4802d00520e442af85410006001c0158986805b000c00b80b90dc202a415e40238006160440d80230b5a001c4c385af005200ae00b80ef0116019c097811280471604079849d1036000c00b808702ca04ea001c02319f6375430782f9000633ec0598070804714fc00b8cfb1baa034423e8023191600b462589730c3602746ce8e71029a018c65d81c701ce048c015402399f63754036853f19f611f424e855f029a008c4b9836309ee04b4015414d893a2f2c2af4149802e029a098c013014d016e098805a80f704c460d4059810208b412d40439ee6261a01ec14d051a00f4277898e807b00f40a6828d00f500f60a6828d0292223c15b814d051a20ec00b8991007a086c64582b1130e262c0218918807b0534146883b002e26440d28001007a0ac402c82d1156e246467e898b047e35040ea8a44807b0534146803c829b13c40554149834a0452094c12918c102160b58084828708ec31b40c58a3208f4062413f8a7e008a09ec5d50a1104e61858048826f144c41140cf9baa033a098c6e7000204c436f86dd051a004c36d41318dce000414486de825f10e45d6839f0b4e0c141fc8850825319340b94125802e133c270812112ba03a208fc01701dd046607881191175044625180df82fa024a04bce9303ce27aa046c5c30bc501065278040810b088c196405382461042018c7e9010a00c2027c013023d00c60e882f919c61d2200dc4410b7e006c01883f90d0500c600d8357070e013c298852f08be153c0298395011a04dc09c8131148e04ac09782c3147a00c451b408d88be014c00d83570a9e0e541c381251481014e00d8357070e117c220854f0d6d013e1fc80968037014c09f801b0222153c02781490d9a1b4450b89f50b22042a029c129027e050c088854f0882168c2e485bf151e037c2c8851b027a1acc35f81b70d0e0afc295808d00a609f448440df827e006c1c483f901be069c161800111f904a60948111130d04fe0a18129003604441e8845f130e04fc1a482a506fa149c2c1858b074e228c720837f012d04fe22081490d0e04fa0a4c1110b7e19dc09e8ddb13e1006e0a1811108820524161800107120fe406f809708ca149c34386771bb6006c47b414987f20e240d3414587f205320a1c1110a9e117c35a83f9034e0b0c00088e6822316fc088413f87120fe4232412987f204a209ec591183d04ee3cd82bc815318fc17c80cf015104a61c481c8819f033c1a741218002155a08fc0010c950476000861e8237000470941198002368a08bc0011b41002e000800a822b0004727411380021db2088c3fb0379042e2e18652820b14947c641018a2e385a07ec28f0cd503de19d82068047008c64540f599da2b92077c0011e3103862ca851f0d81037e29580968023004441240d588ee0a82067c00906a903361c78a34810f25cc0494067800e033a014c029019a11b2014c45300d6019c04388b90052226c03e81e5002603340958131025e0af4157858901aa1272043c067117200a403e81e5002603cc0958131010e0af206ac72b01c60122033c0cd00ce04bc63a40a1814221da02ac0d500a903360a280488197035404940a380022ad2014c02915fe00a41c6847d01463e2406540a3814600a423e838d0462004c24e855f02860bd41b682bd0246047c282808681970b7401440a3996e00a203cc5250d59015615b80928053028c23e8c8b1a5200a403c850f1aa2374c15580cb0b1a39c402a40cb9762330a051c079014502ce09482d8814726246578c8b17a61574014847d093a30ec2f640298052028c657855d0dfd028e05180de8053037c01480a39e1603f479040299a52000406f80cd08fa032c051849d19863b4c0d08451005202cc5e740df848601ac12280cd8562322c0c080791df1008e2a58e7880130ac415a809300120acc06f80cd10fe008a06fc0f701de3db400482b30562038406f870d190603d409940ef8566038400482b101be03bc1d385bc81ef) (ReplayFast.packedGroup 6 0x4c019809101e6027427180e70186241407881d11c761c0c07440f181a2004c048809d09c603a404880f30a7a06c40c740e781ce00cc09a40e78122027423b85150b82034400982a102e2054a068c001012203f4061809d09d2034401980f1074a32fc1e3807505d2050c0ac80e6831f214c048ccbf009231bc17b808912e60244049406580ca0d3c1a1418d84aa03a2026c6b11916197c0b3835d009a03720c5c0e903131474051403f807e028a0b7c2eb02dd061e009802a8163170c360867d016106162968180816311cc2b680b081f3030407c810c83070e740a4417f825e26540a7416f880a21ba0b4c33f0185058e177809c82c3086c04e404383a6010c7ba401f803e058a0acc6b90091036606c80b6824b02fc1e4402582d60094092413f81f6043409580b682670cec4c48180822702fc05b4071885e01c2086c43300e103fe21a807081f70d2403840f9869601c207ac0fb00e1038e2268070819303fc03840c1876601c204dc3b500e1021e1d6807080f31484043403b8b2a01e2006c00d007501ee01e807a80fb1714346406d867e110c07a406b800601aa031c255014d014e01a82e905c100fe009810c805700f40694023822626fc14c40158a4604d2001c00300020052001c2b30312000c0c48063114e0ad44ae801700561624036856500a6008c01f81c7093e03e42cd85e508b210dc0388d5906a20c5404e80c30472162c02480e31d3e01d40a9813305d218dc0ac402380a601b44ae807d0056162c0648251049e0ad40e680230bca0302011c017030e008c04d402b80c6229c09f81e501f20b34015413f80da22e40b040f9859a177203ec063114e05ba001c00300460582031c2b312ba062403e855d00c6000c01180f280fb39c44ae818100fa061403688b90096079407c407d83120e4202ec05d0791005600a80c3027e058200ac07d002a054628c8134802b00540b040f3830a0602052c01702a500560af807d12ba060423c84f3002e008c0058db1002a0544079817f01490056011813512ba060400b8db10016005203ec06d00fa058604e895d0305047e11e823b023d055622a807082670274176833f02aa05a41c18161020e04cc0b88b4282ab221409d815502e21a420c4c95d030200a40c2c4d10139060e268818082ab058c5728154808b1b345fc4007800e0112021c0070085007e003801e8143001c0504097800e025a008c007002102ae00380aa8303001c4c3417f800e21ea0bec0070d6905ee00385a082f3001c1bb4077800e01da0bbc007156d05d60038fa882e7001c472416b800e364a0b2c0070dc9058e00389de82c3001c452415f800e24620aec00712e9056e003898e82b3001c4224157800e25120aac007133d054e003888e82a3001c43b414f800e237a0a6c00711dd051e003884a827b001c438413b800e217209ac007107504c60038872825f001c4c8412d800e26d2092c0071419048e003890c8243001c413411f800e232a08cc0071049045e003876e8227001c3c8410d800e1f72083c007109d03ce003881681e3001c3d040e7800e1eb2069c0070fad034600387ba818b001c10b80e8817f0e9c03840bb8a0e01c205cc31318ae262205bc42d00e102ce6ba8070814b08fc05b4045857601240a382b5008a095408e800111be169404e883b0a462adc2c880a4808b095404e84d1008a257427180e8815f16fc3f384f90d7d02a65618070813b02bc0098118809f013c0454061863a01c2006c00d0fc100ee0c485f8800f018427580e9013a001c030840309b600ec090847d131214f42858f1a807700ec030c007002613c427580610fa9027627280f1002602ba046c1530345010e293852d008501c60388112810f0bc4153822880e3004c01e87ca80df09ac73640618002004c108807080830adc033401588f20312005c00b0152002c00a84e5002e221a00ac0030b6216b400b802901a60112005c0150016045c092800a802b002c0018029002e16c42d6828901a62362005c00b17ea000a004c01701d1000e00184e5002e03c40018009000e005c04e80e88013005c2d6800309aa0112001c0030b5a04d2001c017014e01bc0438003008202cc0048a270b820052004c06f010e000c02080b300121d9400a4041816616b44c380d1020e012a00ac0a9002a08ec0438003016602342d785970b0201044f3876305d212741778a16808302a400a8087000602cc03785ad130e023400b8db10b5e165c2c080410a2a146411d806107361d8c2bf82e90cd212741df8341010201da030c9e31d66213a020c23b19822a2a001c003002b16c446f40038292005405c806f0b5a261c2c08041093a000c17480bb08f2262a020c0b9015208ec2d68987011a018423a830113de010205dc39b015208ec0468597145e17044c54061817202a400a823b0b5a261c04680171b6216bc2c080610a7e142418b830113de08da030c39b130e01845458a16802b16bc00a85ad130e02ec26b89d8817702e405d80bf011a0e6c054823b0b5a261c2d885af0b2e039c5178c3b071e1ad472b8b99034612c45ab40e7811a0e3c35a8a52817f023405c80bb073601bc2c08deb017e293c68640bb81720e6c054823b00de16b44c380171b6216041748deb017e0bac545860f136102e62d780170115021e2d780a90b5a261c04685b10b2e)) (q (ReplayFast.packedGroup 6 0x35c0ea80d30302009c04e821b0096059c0fc80370281009e0b8806917e500562d285c50d763bb432185270a560054573402381f6120c63e850f0a4e074c04f40159852030a001c023005202740c38153004e057c001812f0b7e00546d880090d421aec3668643000205dc049814f18c216940e98eed0a4e00ac15084bd01a100ae014809d02e2111409a4023815600240c38db1005a000c097802702be057402f8023009e16fc35086cd058602f403e8501010e03ac21b8070804f000c09785bf030e054c016801500120acc008804f0736009c014899302b9009e004809d056a01640554015830e00b400a813500ce058a00cc00102ed00560c3815303da000c09785bf005a0ba46d88009003205d42e3863b002a057c008804f1c1e1f3200ac0150b95006600c802c804706dc02d401985de01ac04e401582ce05c4252809c801f05b400184d301da04cc0684009801e002401e801502b6010404e8521007d005601e81350a4a00fa004c05102a600cc00a802b053e002400081770046006404e8515018603bc0538e5105760bbc08b8d45004e35f4331814f01162ecc68b80ba80a30adc00a4033801204ba011c89b004500ae0118019013a1454061802b002a07fc07940158032005404e402b8012006404e8523019e051c0988831024204ec1778011020e0e6c0d584410cc600045d9866d023201bc2e84023803201440f94009801e002200cc033000200ac011801900fd008e015801100ae000c168817700f6047c031802900fe1c0c23e892b0622060424f849d005a059c77c808d09560ba4011833b19fe1b3433b86a5023501fe0a880c280f7061c0a94033806600aa031c06300cb0ae40a940638576095403580c4805700ac061851900c60194033813480cb0adc09a40638056030c28c800f00a204f202bc00f02b500ae007815b08fa000c0148e410056004c24e804b0d9e00b417480b901de0194031805680cb00a400180fb01360362031c02506422ffa02bc02500e62e72028c00f056e03a2007c54f001e0aec15c80c4801f147c00781348033021c09f400f801e0adc0a9400f80a2003c12a8188801f146c04e82b304aa144c0618063001e0e74000811d022a045c0bb80570c1e02040c082e90031003e23e80fb0a1e077403280f506860304007406581f2043404d800e80a3095428d809d019600ba005c595001600bc001806501861f7c0af80510c9a171c289815a80a3055402880a880cb055405d405182961772023c065014100e61a1810c805f005c0a980cd08be000c1c7800901aa0e1c0178091002e00e414f85c5019216540568d110d5219f4028855b09ae138c2938181013a16b423d84c3098a315c65780c31b3e01ec023833f175a2dac0ea810680f7024405f8c69078d01460648017007203342e280d50b2a1aec3218d8d0cbe00bc04880090002022c1fc807f0aa61a0c05f8437087e05940a780b701660cec0758c971bb232240f882c100f500be00b81530072005c6d880c9019a117c2e48009000605f405280c30146029c2e286bb0c861ab433386b10cbe05bc20282eb0aa61a0c4618d45040e0d840d58d0d00a210dc041833b067a111c1cc867f01fe17bc0758f77005d029600b80a3002e36c4066800900720a7c2e2804d08fa322c05380df05d603dc77b404d8012138c04e404788f6171435880df0cbe128c1748385020100e600b804d00c203bc0048047009a057c0648017019e0ad406386c10cd2198430480d5002204d4045811700720d7419d80a5017e039c087810c814b029c0ba8cea809b013408b82b502bd013600080cf02be004402380c9019a031c052800901e204d436086610d5a055c027814f020a01341cf892509260272078c38702ad031e00b80c6819b005c0778bf500910136026816906b9011e0af85c300c2005c07782b5022e033c09a80d50072170c03082b5019e000c023815b070e0332004c0030011039e03a812481ab005c05140cf8566057a064c003002e062a050c34f021901e62c88eed0ade38d201dc03300230ad4078803b1136004202cc23b04aa16542df86ad026a05d431a8d38802303c401d8029013a000c00080d504aa02440bc815700f202840a6812300220bc42df8059016315ec15040798476095409a8175005a05c402cc2f104b61a6431c866900f100ee000814f01aa0954048817501aa08ec078800304aa024409a811d0b7e0164051803b0c6a096c0b381711d6e027202cc0f10006035412a811d0b4a16fc08b80ef026a024c04880a704761654064839d087a033c06180b10a4602746458e5102ce0162058c39d0b7e02c45e040cf8a3202ba064c0d5047603c40008595010e039c06185190d5a18d412d8171013a012c06780c90219039e07d810d0192012c04e8171002a039a078c0f1031a0352029c5950d5a18d412d816700a503c6000813501e2035412a811d01aa053c0a1c51f0b2a09541058635012208ec0ba825b02ce05c404e821b01fb135c0c040f1829e04d406a823b022e02440a4851f089e03c42e181831ca23202078c2550a3e03bc0488149010216540438155015202dc075833b01e2028c05d80c30b821aec356869b0c6a351c12d818102ce05c40b040f18072181c1ae40e78b2a1ab431a825b0476053a06ac2b102a50346061817301a902461d28ca501a2) (ReplayFast.packedGroup 5 0x110c072402182e216fc29180030b22007c06180030122022c05f8443004203a41c68e2d1eda0db200bc1390005001e03282b5000e005c15d8255009a000c04880010116057c09a80ef02ee008a016c7a90ce21e7a00bc255002d008e04e823d0b4604a401180f2805706dc0a740278706051200cc01900ca000c00c82b5009a00040bb8091012e05ec04e8255023e001c08e808b02be03bc2e881290d9a3e5c0518305030200ac011c5910a460754616802301850066001804d030e0274181800502be0acc09a852302a600640b8811d0b7e16443568635004e039c12d4027813a16440268187023a16fc181800502be0acc09a85230002054c356857b0afa05fa00fc5910d5a18d41e483c700ea0ba4058825a8033000c048804d030e022c08e8443073e0c0c002815f056604d40008097013a045c0a7823b02e2148c2df85910d621ab407286bf037602bc5e086290c6a0cec29380c308e6096c2888109033d00160018091009a061c045811d00020a7c0bb80050cae045a002c001009a0a7c1688177000602440c3808b023a025c04e8015003210dc0598127000900660018001009a05dc0c3811d0122025c0228003017e01241e48089007201340c3811d0b7e02440008097013a164400c8f95014500662c880fb01861454010889b01d100562df80030122022c07785d10d9a19147cb8153014637640758014802f013408e4015800602fc2c880b3021a10dc07d86b30a2a030a008c0030122007a005c0fb0225002605f80468007000c0ad8001002a0024008807b005a09540ba800b002e04bc2df8135029e02640a1804e802f04d42ca8001029e08ec00b80e10c9e19a431a825b02ce05c404e803500a60ba40ae8f1700c1005e01785c301f6183407e400b80161714067400b80f600040a78255002a05d40168595002200242e386c10c9a19a400b82b300160f04174860f02c5005e09782b302be010c57340118022030c00c8017001200540ba802d004e00ec02740278186170404c4019802e36c400485c1002a1b0433485c70c76054c0ba802d02be08f42e5800102ce053c00583c115160ba40c084cb02c5002e00b8153005a0e6c1ce800b009d004606185c1002a00240168593025e045c295803302a604dc3668027003200542e0817500120acc0088099009d00ce00984ef01a5009e04085930d8219a47768daf0ade06041e082e91a0a01e404e401580020ad4004800300ca057c01381770b2a056c0a7812f0b4a00540c28eec804f01940018627004e00ae15d8134804f0024032815f0092009c06181ed063603f2013c5950b8a1ac431486bb0d3600bc15d8135007a))) (q (q (ReplayFast.packedGroup 4 0xc0ab8521001e0acc0088033000a02fc06d40118576003e04e800702ae1484026812f000602440278591001e0ad40af801102ba06dc0554011802e003e09a809d000e055c290804d025e16fc2c881170022004c06980b502b60bb40074011826a054c04e81710006045c00381570a42013409785bf0b2203740e9801f013a001c0ab8521009a04bc2df85910d7619d40018091009e162c05f8de7088600cc71885e08017009c0ae40078032013404e859100060244010800b000e013c09786ab026a148c0164007800201341598007030e054c00180910042002c01280730b86006404e8591012e00440bb82d1023e0e7c5c2801b062a315c4c488b70185002e00a800b0562008a005c003002a0acc05f832f01f6002c095810c8047013408e809d0b2216fc350866f0042054c07785bf0006005415980bf0042006404e8091026a013c35584411a0e298c2ef401580f60954010804d013a000c0488001023a057c04b81770029006e010804d04aa000c0488077023a022c077815f0036056a010c00700420acc001809100460c3c002c00502bd00ce026809d0b22000c048804f022e04bc085815e804707440014021830e027409a800300920744003804d0122257c000811d0116025c0a9802109160c3c002815f03c2143c19d80fb073e) (ReplayFast.packedGroup 3 0x492008c00f00020acc0028003011e022400882f7012a00546458008802b05f41c7800b0b92000c048801382d601cc3558ba28023000c0028089192a0444000400f80020154002400b800a0004001800b0fd200bc096400b86ae00bc0974001830e0002003c03100910006000800f02ad00060a98595026a000c048804f000a0d5c292802f025e0004014800a800304d4008811706ae00bc097852502a616540018091009e0ad40af80010056001a008c15b06ae00bc09785bf0a4a054c001800502060074314865f010a034c0068385020a0ba434283c6801f001400182090125001e0018049061603ba002c007013a)) (q (ReplayFast.packedGroup 2 0x1c23e80110052003402487e103ba143c3d580e30c5d001e0028003000e030c000800b000a004401482b300060244027815b02ae01b405f8013001a00241e440138006002c00280110052056c048804f0186055c03680bf00b9004600082b700920004002804100161724007800301220e3c0be80110026) (ReplayFast.packedGroup 0 0x415b80010576003c00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25784 : (runProg 6 (evenMask 217) (s25784,get4 s25784 0) p25784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h66 h69 h79 h94 h96 h100 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s25784 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5185 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 Z1107 94),(R Z5841 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u36 Z2251 36),Z3428⟩,⟨⟨Z459,(R (R Z5343 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1392 u92 92),(R Z6852 u108 108),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R Z650 u69 69),(R Z5497 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1764 u66 66) u100 100),Z7204,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2744,(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z908,(R (R Z5642 u32 32) u96 96),Z908,Z908⟩,⟨(R u36 Z2035 36),Z7777,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2955 121),Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5217,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1194,(R Z5864 u124 124),Z1194,Z1194⟩,(R Z2318 u46 46),Z3519⟩,⟨⟨Z503,Z5383,Z503,Z503⟩,⟨Z1461,Z6890,Z1461,Z1461⟩,(R (R Z2610 u116 116) u122 122),Z3818⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5549 u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7367,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u62 Z2789 62),(R Z4866 u124 124)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5738,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u57 Z2099 57),(R Z7837 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3029 57),(R Z5071 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z5264,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u121 Z1265 121),Z6329,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2407,Z3586⟩,⟨⟨Z546,(R Z5410 u124 124),Z546,Z546⟩,⟨Z1564,Z6938,Z1564,Z1564⟩,Z2659,Z3876⟩,⟨⟨(R u79 Z785 79),(R (R Z5603 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z7531,Z1885,Z1885⟩,Z2856,(R Z4903 u124 124)⟩,⟨⟨Z997,(R Z5766 u124 124),Z997,Z997⟩,(R Z2161 u46 46),(R u62 (R u57 Z3129 57) 62),Z5111⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5299,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z6732,Z1322,Z1322⟩,Z2461,Z3677⟩,⟨⟨(R Z593 u92 92),(R (R Z5442 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1701 65),Z7055,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2677 52),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5620 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),(R Z7656 u108 108),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1067,Z5802,Z1067,Z1067⟩,Z2215,Z3319,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5190 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),(R Z5848 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2255,Z3456⟩,⟨⟨Z470,(R (R Z5347 u32 32) u96 96),Z470,Z470⟩,⟨(R u28 Z1398 28),Z6864,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2550 121),Z3760⟩,⟨⟨Z657,(R Z5504 u124 124),Z657,Z657⟩,⟨Z1782,Z7258,Z1782,Z1782⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z938,(R (R Z5646 u32 32) u96 96),Z938,Z938⟩,⟨(R u36 Z2047 36),(R Z7787 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z2962 121),(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z5234,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1203 u32 32),(R Z5871 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2336,Z3531⟩,⟨⟨(R Z519 u15 15),Z5390,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u94 Z1475 94),Z6895,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u52 Z2617 52),Z3827⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5565,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z7407 u108 108),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2826,(R Z4874 u124 124)⟩,⟨⟨(R u28 Z972 28),Z5742,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2117 121),(R u57 Z3033 57),Z5083⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5272,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R Z6585 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2428,Z3594⟩,⟨⟨(R u28 Z554 28),(R Z5417 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u79 Z1591 79),(R Z6978 u108 108),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R Z2663 u116 116),Z3880⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5608 u32 32) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1905,(R Z7584 u108 108),Z1905,Z1905⟩,(R (R Z2875 u87 87) u103 103),Z4916⟩,⟨⟨(R Z1017 u92 92),Z5774,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3211,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),Z6749,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2480 u46 46) u64 64),Z3713⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5466,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1712,Z7074,Z1712,Z1712⟩,(R u52 (R u36 Z2682 36) 52),Z4733⟩,⟨⟨Z869,(R (R Z5626 u32 32) u96 96),Z869,Z869⟩,⟨Z1963,(R Z7669 u108 108),Z1963,Z1963⟩,(R u57 Z2935 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z5814 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R Z2238 u108 108),Z3353,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5197,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5854,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u36 Z2259 36),Z3471⟩,⟨⟨Z482,(R (R Z5351 u32 32) u96 96),Z482,Z482⟩,⟨(R u28 Z1408 28),Z6875,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u52 Z2561 52),Z3775⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5514 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7287 u108 108),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R Z2771 u125 125),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z943,(R (R (R Z5652 u32 32) u96 96) u124 124),Z943,Z943⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7798,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u62 (R u57 Z2970 57) 62),(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5240 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z6047,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R (R Z2345 u110 110) u125 125),Z3550⟩,⟨⟨(R u79 Z525 79),Z5397,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6900,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2629,Z3840⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5575 u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u36 Z1833 36),Z7454,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2834,Z4882⟩,⟨⟨(R u52 Z977 52),(R Z5748 u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,(R u121 Z2125 121),(R u121 Z3057 121),(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5286,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z6639 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u79 Z2434 79),Z3609⟩,⟨⟨(R u28 Z560 28),(R (R Z5434 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1601 u87 87) u96 96),Z7006,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u52 (R u36 Z2669 36) 52),Z3884⟩,⟨⟨(R u1 Z823 1),(R (R Z5612 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7608 u108 108),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u52 Z2879 52),Z4933⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5778,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2189,(R Z3234 u64 64),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5310 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z6789 u108 108),Z1381,Z1381⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3719⟩,⟨⟨(R u79 Z626 79),Z5475,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1729,Z7137,Z1729,Z1729⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5633 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7701 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2941 57),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z1079,(R Z5826 u124 124),Z1079,Z1079⟩,Z2243,Z3382,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5209 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5859,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2295,Z3503⟩,⟨⟨(R Z490 u66 66),Z5375,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R u28 Z1415 28) u32 32),Z6886,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2585,Z3783⟩,⟨⟨Z689,(R (R (R Z5519 u32 32) u96 96) u124 124),Z689,Z689⟩,⟨(R u36 Z1819 36),Z7317,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z2781 62),Z4849⟩,⟨⟨Z958,(R Z5723 u124 124),Z958,Z958⟩,⟨Z2083,(R Z7823 u108 108),Z2083,Z2083⟩,(R u57 Z3019 57),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5244 u32 32) u96 96),Z267,Z267⟩,⟨Z1235,(R Z6217 u108 108),Z1235,Z1235⟩,Z2402,Z3569⟩,⟨⟨(R u79 Z532 79),Z5404,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6919,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2655,Z3868⟩,⟨⟨Z773,(R Z5584 u124 124),Z773,Z773⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z7497 u108 108),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2848,(R Z4892 u124 124)⟩,⟨⟨(R u52 Z986 52),Z5754,(R u52 Z986 52),(R u52 Z986 52)⟩,Z2136,(R Z3069 u124 124),Z5098⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5293,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1302 28),Z6713,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u79 Z2443 79),Z3620⟩,⟨⟨(R u28 Z566 28),(R (R Z5438 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1694 65),(R Z7031 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2673 52),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z5616 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1934,(R Z7627 u108 108),Z1934,Z1934⟩,(R u52 Z2897 52),(R Z4964 u124 124)⟩,⟨⟨Z1044,(R Z5786 u124 124),Z1044,Z1044⟩,Z2207,(R (R Z3258 u125 125) u128 128),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨Z452,(R (R Z5327 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1388 u92 92),(R Z6835 u108 108),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨(R u79 Z637 79),Z5488,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1755,(R Z7167 u108 108),Z1755,Z1755⟩,Z2731,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z897,(R (R Z5638 u32 32) u96 96),Z897,Z897⟩,⟨(R u7 Z1993 7),Z7770,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57),Z5032⟩,⟨⟨(R Z1101 u30 30),(R Z5835 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u36 Z2247 36),Z3388,Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5186,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u94 Z1113 94),Z5842,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2252,Z3430⟩,⟨⟨Z460,(R (R Z5344 u32 32) u96 96),Z460,Z460⟩,⟨Z1393,Z6855,Z1393,Z1393⟩,(R u121 Z2544 121),Z3757⟩,⟨⟨Z652,Z5498,Z652,Z652⟩,⟨Z1765,Z7212,Z1765,Z1765⟩,Z2757,Z4807⟩,⟨⟨(R Z911 u66 66),(R (R Z5643 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u36 Z2041 36),(R Z7778 u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2956 121),Z5043⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5218,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1195,(R Z5866 u124 124),Z1195,Z1195⟩,(R Z2319 u46 46),Z3521⟩,⟨⟨(R Z514 u15 15),Z5384,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1469 u30 30),Z6892,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5557 u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u36 Z1825 36),Z7369,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 Z2790 62),Z4868⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5739,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2100 57),(R Z7843 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3030 57),Z5072⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5265,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R Z6333 u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2413,Z3589⟩,⟨⟨(R u28 Z549 28),(R Z5413 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1566,(R Z6942 u108 108),Z1566,Z1566⟩,(R Z2660 u116 116),Z3877⟩,⟨⟨(R u79 Z788 79),(R (R Z5604 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,Z7552,Z1897,Z1897⟩,Z2862,Z4904⟩,⟨⟨Z999,Z5768,Z999,Z999⟩,(R Z2162 u46 46),(R u62 (R u57 Z3130 57) 62),(R Z5113 u124 124)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5300,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1331 94),Z6733,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2463,Z3707⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5458,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z1703 65),Z7060,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u36 Z2678 36) 52),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z5621 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z7659,Z1951,Z1951⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5805 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2230,Z3321,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5192 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z5850 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2256 36),Z3458⟩,⟨⟨Z473,(R (R Z5348 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1402 28),(R Z6865 u108 108),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u121 Z2551 121),Z3762⟩,⟨⟨Z663,(R Z5506 u124 124),Z663,Z663⟩,⟨Z1791,(R Z7261 u108 108),Z1791,Z1791⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z940,(R (R (R Z5648 u32 32) u96 96) u124 124),Z940,Z940⟩,⟨(R u36 Z2048 36),Z7790,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u121 Z2963 121),(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z5236 u32 32) u96 96),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1207 u32 32),(R Z5872 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2339,Z3545⟩,⟨⟨(R u79 Z520 79),Z5391,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u94 Z1478 94),Z6896,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u52 Z2619 52),Z3830⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5566,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z7430 u108 108),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2827,Z4875⟩,⟨⟨Z973,Z5743,Z973,Z973⟩,(R u121 Z2119 121),(R u57 Z3034 57),Z5085⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5275 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z6589,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2430,Z3595⟩,⟨⟨Z555,(R Z5429 u124 124),Z555,Z555⟩,⟨Z1592,(R Z6988 u108 108),Z1592,Z1592⟩,(R Z2664 u116 116),Z3881⟩,⟨⟨Z811,(R (R Z5609 u32 32) u96 96),Z811,Z811⟩,⟨Z1914,Z7597,Z1914,Z1914⟩,(R (R Z2876 u87 87) u103 103),Z4917⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5775,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z2186 u108 108) u122 122),Z3231,(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5307,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z6755,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3715⟩,⟨⟨Z599,Z5467,Z599,Z599⟩,⟨(R u36 Z1723 36),(R Z7078 u108 108),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 (R u36 Z2683 36) 52),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z875,(R (R (R Z5630 u32 32) u96 96) u124 124),Z875,Z875⟩,⟨(R (R Z1971 u110 110) u118 118),Z7673,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z2936 57),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5816 u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R Z2239 u108 108),Z3357,(R Z5163 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5202,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5855 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2260 36),Z3472⟩,⟨⟨Z485,Z5367,Z485,Z485⟩,⟨(R u28 Z1409 28),(R Z6878 u108 108),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u52 Z2563 52),Z3778⟩,⟨⟨Z680,(R (R Z5515 u32 32) u96 96),Z680,Z680⟩,⟨(R (R Z1815 u67 67) u100 100),Z7294,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u62 Z2774 62),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨Z945,Z5712,Z945,Z945⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z7799 u108 108),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u62 (R u57 Z2971 57) 62),Z5057⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5241 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6067,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,(R (R Z2346 u110 110) u125 125),Z3563⟩,⟨⟨(R u79 Z526 79),Z5399,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6903,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2632,Z3854⟩,⟨⟨(R u79 Z754 79),(R Z5579 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7457 u108 108),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2836,(R Z4887 u124 124)⟩,⟨⟨(R u28 Z978 28),(R Z5750 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u121 Z2126 121),(R u121 Z3058 121),Z5091⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5288,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,(R Z6675 u108 108),Z1282,Z1282⟩,(R u79 Z2437 79),Z3610⟩,⟨⟨(R u28 Z562 28),(R (R Z5435 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),Z7008,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2670 52),Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z5613 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u69 69),(R Z7614 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u52 Z2884 52),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z1023,Z5779,Z1023,Z1023⟩,Z2194,(R Z3235 u64 64),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨Z436,(R Z5312 u124 124),Z436,Z436⟩,⟨Z1384,(R Z6802 u108 108),Z1384,Z1384⟩,Z2507,Z3722⟩,⟨⟨(R u79 Z629 79),(R Z5479 u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1743,(R Z7141 u108 108),Z1743,Z1743⟩,Z2719,Z4759⟩,⟨⟨Z891,(R (R Z5634 u32 32) u96 96),Z891,Z891⟩,⟨(R u7 Z1986 7),(R Z7708 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2942 57),(R Z5019 u124 124)⟩,⟨⟨Z1082,(R Z5830 u124 124),Z1082,Z1082⟩,(R u36 Z2244 36),Z3384,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5860 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2306,Z3505⟩,⟨⟨(R Z491 u66 66),Z5376,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R u28 Z1417 28) u32 32),Z6887,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,Z2596,Z3801⟩,⟨⟨(R u94 Z692 94),Z5536,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u36 Z1820 36),(R Z7339 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 Z2783 62),(R Z4857 u124 124)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5730 u124 124),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z7824,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57),Z5065⟩⟩,⟨⟨⟨Z268,(R (R (R Z5245 u32 32) u96 96) u124 124),Z268,Z268⟩,⟨(R u57 Z1239 57),Z6265,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2403,Z3570⟩,⟨⟨Z535,(R Z5406 u124 124),Z535,Z535⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6924,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2656,Z3873⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5586 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1871,Z7498,Z1871,Z1871⟩,Z2850,(R Z4896 u124 124)⟩,⟨⟨(R u28 Z987 28),Z5756,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2145,(R u52 (R u28 Z3080 28) 52),(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5294,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1313 u30 30),Z6715,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u79 Z2446 79),Z3644⟩,⟨⟨Z574,(R (R Z5439 u32 32) u96 96),Z574,Z574⟩,⟨(R u65 Z1695 65),Z7038,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 (R u36 Z2674 36) 52),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5617 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R Z7639 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2902 u64 64),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z1046,(R Z5788 u124 124),Z1046,Z1046⟩,Z2210,(R (R Z3259 u125 125) u128 128),Z5143⟩⟩,⟨⟨⟨Z453,(R Z5338 u124 124),Z453,Z453⟩,⟨(R Z1389 u92 92),Z6848,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨(R u79 Z638 79),(R Z5492 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1760 u66 66) u100 100),Z7176,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2735,(R Z4782 u124 124)⟩,⟨⟨Z899,(R (R Z5639 u32 32) u96 96),Z899,Z899⟩,⟨(R u7 Z1996 7),Z7771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57),(R Z5034 u124 124)⟩,⟨⟨(R Z1102 u30 30),(R Z5837 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2248,Z3422,(R Z5181 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5188 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5843,Z1114,Z1114⟩,(R u36 Z2253 36),Z3454⟩,⟨⟨Z467,(R (R Z5345 u32 32) u96 96),Z467,Z467⟩,⟨(R u28 Z1396 28),Z6856,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 Z2547 121),Z3758⟩,⟨⟨Z653,Z5499,Z653,Z653⟩,⟨(R u36 Z1773 36),(R Z7223 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2761,(R Z4811 u124 124)⟩,⟨⟨(R Z913 u66 66),(R (R Z5644 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z2042 36),Z7779,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z2957 121),(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z5220 u124 124),Z162,Z162⟩,⟨Z1198,(R Z5868 u124 124),Z1198,Z1198⟩,(R Z2320 u46 46),Z3525⟩,⟨⟨(R Z515 u15 15),(R Z5388 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1470 u30 30),Z6893,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3824⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5562,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z7373 u108 108),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u62 Z2792 62),Z4869⟩,⟨⟨Z970,Z5740,Z970,Z970⟩,⟨(R u121 Z2112 121),(R Z7850 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3031 57),Z5074⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5266 u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),Z6457,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2423 u15 15),Z3591⟩,⟨⟨Z551,Z5414,Z551,Z551⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6955 u108 108),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R Z2661 u116 116),Z3878⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1902,Z7558,Z1902,Z1902⟩,(R Z2872 u103 103),Z4906⟩,⟨⟨Z1002,(R Z5772 u124 124),Z1002,Z1002⟩,Z2171,(R u62 (R u57 Z3131 57) 62),(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5301 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6739,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R Z2475 u46 46) u64 64),Z3708⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5460,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1704 65),(R Z7064 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 (R u36 Z2680 36) 52),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩,⟨⟨Z859,(R (R (R Z5623 u32 32) u96 96) u124 124),Z859,Z859⟩,⟨Z1954,Z7660,Z1954,Z1954⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5809 u124 124),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R Z2236 u108 108),Z3326,(R Z5155 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5193,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R Z5852 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2257 36),Z3469⟩,⟨⟨Z476,(R (R Z5349 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1403 28),Z6866,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2556,Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5508 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1805,Z7262,Z1805,Z1805⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨Z941,(R (R Z5649 u32 32) u96 96),Z941,Z941⟩,⟨Z2070,(R Z7791 u108 108),Z2070,Z2070⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5053⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z5237 u32 32) u96 96),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R Z1208 u32 32),Z6041,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2342 u110 110) u125 125),Z3547⟩,⟨⟨Z522,Z5393,Z522,Z522⟩,⟨(R u94 Z1481 94),(R Z6897 u108 108),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u52 Z2620 52),Z3833⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5570 u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u36 Z1831 36),(R Z7440 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2830,Z4876⟩,⟨⟨(R u28 Z975 28),(R Z5745 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2121 121),(R u121 Z3055 121),(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5280,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1277 121),Z6597,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u79 Z2431 79),Z3596⟩,⟨⟨(R u28 Z556 28),(R (R Z5432 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u79 Z1595 79),Z7001,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2665,Z3882⟩,⟨⟨(R u1 Z814 1),(R (R Z5610 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7598,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R Z2877 u87 87) u103 103),(R Z4919 u124 124)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5776,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R (R Z2187 u110 110) u122 122),(R Z3232 u64 64),(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5308 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),(R Z6760 u108 108),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3716⟩,⟨⟨Z605,Z5468,Z605,Z605⟩,⟨(R u36 Z1724 36),Z7087,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 Z2684 52),Z4748⟩,⟨⟨Z877,(R (R Z5631 u32 32) u96 96),Z877,Z877⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7682 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2939 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z5821 u124 124),Z1076,Z1076⟩,(R Z2240 u108 108),Z3372,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5204,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z5857,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2261,Z3500⟩,⟨⟨(R Z487 u66 66),Z5369,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1410 28),Z6884,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u52 Z2572 52),Z3780⟩,⟨⟨(R u94 Z681 94),(R (R Z5516 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7299,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u62 Z2777 62),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨Z947,Z5714,Z947,Z947⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7808 u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u62 (R u57 Z2972 57) 62),Z5058⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5242 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z6083,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R Z2347 u125 125),Z3566⟩,⟨⟨Z529,(R Z5401 u124 124),Z529,Z529⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6905,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2651,Z3861⟩,⟨⟨Z758,(R Z5582 u124 124),Z758,Z758⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7460,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,Z2842,Z4888⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R Z5752 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R u121 Z2128 121),(R u121 Z3059 121),Z5095⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5290 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z6677,Z1288,Z1288⟩,Z2439,Z3611⟩,⟨⟨(R u28 Z563 28),(R (R Z5436 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1689 65),(R Z7012 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2671 52),Z3886⟩,⟨⟨(R u65 Z843 65),(R (R Z5614 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7615,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u52 Z2885 52),(R Z4950 u124 124)⟩,⟨⟨Z1032,(R Z5781 u124 124),Z1032,Z1032⟩,Z2196,Z3254,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨Z440,(R (R Z5314 u32 32) u96 96),Z440,Z440⟩,⟨Z1385,Z6807,Z1385,Z1385⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨Z632,Z5480,Z632,Z632⟩,⟨Z1744,Z7142,Z1744,Z1744⟩,Z2723,Z4763⟩,⟨⟨Z892,(R (R (R Z5636 u32 32) u96 96) u124 124),Z892,Z892⟩,⟨(R u7 Z1987 7),(R Z7727 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2943 57),Z5021⟩,⟨⟨Z1088,(R Z5833 u124 124),Z1088,Z1088⟩,Z2245,Z3385,(R Z5176 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5213,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5861,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2310,Z3506⟩,⟨⟨(R Z492 u66 66),(R Z5380 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R (R u28 Z1419 28) u32 32),Z6888,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3803⟩,⟨⟨(R Z700 u110 110),Z5541,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7362,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u62 Z2786 62),Z4861⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5732,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u57 Z2089 57),(R Z7827 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57),Z5066⟩⟩,⟨⟨⟨Z269,(R (R Z5246 u32 32) u96 96),Z269,Z269⟩,⟨(R u57 Z1242 57),Z6273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2404,Z3583⟩,⟨⟨(R u79 Z538 79),Z5407,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6928 u108 108),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2657,Z3874⟩,⟨⟨(R Z780 u15 15),(R (R Z5598 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1874,(R Z7508 u108 108),Z1874,Z1874⟩,Z2852,(R Z4899 u124 124)⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R Z5759 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R Z2157 u46 46),(R u52 (R u28 Z3091 28) 52),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨Z387,(R Z5296 u124 124),Z387,Z387⟩,⟨(R u94 Z1319 94),Z6716,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R Z2448 u103 103),Z3663⟩,⟨⟨Z577,(R (R Z5440 u32 32) u96 96),Z577,Z577⟩,⟨(R u65 Z1698 65),Z7044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2675 52),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5618 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),Z7652,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2914,Z4978⟩,⟨⟨Z1056,(R Z5794 u124 124),Z1056,Z1056⟩,Z2212,(R (R Z3260 u125 125) u128 128),(R Z5146 u124 124)⟩⟩,⟨⟨⟨Z456,(R (R Z5341 u32 32) u96 96),Z456,Z456⟩,⟨(R Z1390 u92 92),Z6849,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2538 121),Z3739⟩,⟨⟨(R u79 Z641 79),Z5495,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7198 u108 108),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2740,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨Z903,(R (R Z5640 u32 32) u96 96),Z903,Z903⟩,⟨(R u7 Z1997 7),(R Z7772 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57),Z5038⟩,⟨⟨Z1103,Z5838,Z1103,Z1103⟩,Z2249,Z3425,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5189,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1119 94),(R Z5845 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2254,Z3455⟩,⟨⟨Z469,(R (R Z5346 u32 32) u96 96),Z469,Z469⟩,⟨(R u28 Z1397 28),(R Z6859 u108 108),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2548 121),Z3759⟩,⟨⟨Z654,(R Z5501 u124 124),Z654,Z654⟩,⟨Z1779,Z7227,Z1779,Z1779⟩,Z2764,(R Z4824 u124 124)⟩,⟨⟨(R Z915 u66 66),(R (R (R Z5645 u32 32) u96 96) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z2044,Z7781,Z2044,Z2044⟩,(R u121 Z2961 121),Z5047⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z5233 u124 124),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1201,(R Z5869 u124 124),Z1201,Z1201⟩,Z2332,Z3527⟩,⟨⟨(R Z518 u15 15),Z5389,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1472 u30 30),Z6894,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2613,Z3825⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5564 u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u36 Z1827 36),(R Z7392 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2825,Z4871⟩,⟨⟨Z971,(R Z5741 u124 124),Z971,Z971⟩,(R u121 Z2115 121),(R u57 Z3032 57),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5271,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u121 Z1271 121),Z6581,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2427 u15 15),Z3593⟩,⟨⟨(R u28 Z552 28),(R Z5415 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6975,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,(R Z2662 u116 116),Z3879⟩,⟨⟨Z797,(R (R Z5607 u32 32) u96 96),Z797,Z797⟩,⟨Z1903,(R Z7561 u108 108),Z1903,Z1903⟩,(R (R Z2874 u87 87) u103 103),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z1008,Z5773,Z1008,Z1008⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5305 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z6744 u108 108),Z1341,Z1341⟩,(R (R Z2477 u46 46) u64 64),Z3710⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5462 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1706,Z7069,Z1706,Z1706⟩,(R u52 Z2681 52),(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨Z864,(R (R Z5624 u32 32) u96 96),Z864,Z864⟩,⟨Z1957,(R Z7663 u108 108),Z1957,Z1957⟩,(R u57 Z2933 57),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5812 u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R Z2237 u108 108),Z3351,Z5158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5195 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z1137 7),Z5853,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2258,Z3470⟩,⟨⟨Z479,(R (R (R Z5350 u32 32) u96 96) u124 124),Z479,Z479⟩,⟨(R u28 Z1404 28),(R Z6874 u108 108),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2560,Z3764⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5511 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7268 u108 108),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z942,(R (R (R Z5650 u32 32) u96 96) u124 124),Z942,Z942⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7793 u108 108),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u62 (R u57 Z2966 57) 62),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5238 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,Z6043,Z1221,Z1221⟩,(R (R Z2344 u110 110) u125 125),Z3548⟩,⟨⟨Z523,Z5396,Z523,Z523⟩,⟨(R Z1499 u125 125),Z6898,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2626,Z3837⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5574,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7453,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,Z2833,(R Z4881 u124 124)⟩,⟨⟨Z976,Z5747,Z976,Z976⟩,(R u121 Z2123 121),(R u121 Z3056 121),Z5087⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5283 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z6615 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2433,Z3606⟩,⟨⟨(R u28 Z558 28),(R (R Z5433 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u79 Z1598 79),(R Z7005 u108 108),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u52 Z2668 52),Z3883⟩,⟨⟨(R u1 Z817 1),(R (R Z5611 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7601 u108 108),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2878,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5777 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z3233 u64 64),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5309,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6764,Z1358,Z1358⟩,(R (R Z2504 u110 110) u128 128),Z3718⟩,⟨⟨Z609,(R Z5471 u124 124),Z609,Z609⟩,⟨(R u36 Z1726 36),Z7088,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 (R u36 Z2685 36) 52),(R Z4749 u124 124)⟩,⟨⟨Z881,(R (R Z5632 u32 32) u96 96),Z881,Z881⟩,⟨(R (R Z1975 u110 110) u118 118),Z7698,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2940 57),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨Z1077,Z5823,Z1077,Z1077⟩,Z2241,Z3373,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5206 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5858 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u36 Z2262 36),Z3501⟩,⟨⟨(R Z488 u66 66),(R Z5371 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u28 Z1414 28),Z6885,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2579,Z3782⟩,⟨⟨(R u94 Z684 94),(R (R Z5517 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7303 u108 108),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u62 Z2780 62),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨Z952,(R Z5715 u124 124),Z952,Z952⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7812 u108 108),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3018,Z5059⟩⟩,⟨⟨⟨Z247,(R (R Z5243 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1234 u72 72) u96 96),Z6213,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,Z2401,Z3568⟩,⟨⟨(R u79 Z531 79),Z5402,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6906,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2652,Z3866⟩,⟨⟨Z771,Z5583,Z771,Z771⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7483 u108 108),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2843,Z4891⟩,⟨⟨Z982,Z5753,Z982,Z982⟩,Z2131,(R u121 Z3060 121),Z5097⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5292,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1291 28),(R Z6697 u108 108),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u79 Z2440 79),Z3613⟩,⟨⟨(R u28 Z565 28),(R (R Z5437 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1692 65),(R Z7018 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 (R u36 Z2672 36) 52),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z7623 u108 108),Z1924,Z1924⟩,(R u52 Z2890 52),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z1041,(R Z5784 u124 124),Z1041,Z1041⟩,Z2198,Z3256,(R (R (R Z5125 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z446,(R Z5325 u124 124),Z446,Z446⟩,⟨Z1387,(R Z6814 u108 108),Z1387,Z1387⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨Z635,(R Z5486 u124 124),Z635,Z635⟩,⟨Z1746,(R Z7154 u108 108),Z1746,Z1746⟩,Z2729,(R Z4766 u124 124)⟩,⟨⟨Z894,(R (R Z5637 u32 32) u96 96),Z894,Z894⟩,⟨(R u7 Z1990 7),Z7769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2944 57),(R Z5027 u124 124)⟩,⟨⟨(R Z1098 u30 30),Z5834,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2246,Z3386,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z5862 u124 124),Z1182,Z1182⟩,(R Z2316 u46 46),Z3517⟩,⟨⟨Z493,Z5382,Z493,Z493⟩,⟨Z1447,Z6889,Z1447,Z1447⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3806⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5545,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u36 Z1822 36),(R Z7366 u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 Z2787 62),Z4863⟩,⟨⟨(R Z967 u67 67),(R Z5736 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2095 57),(R Z7829 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57),Z5068⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5262,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z6313,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2406,Z3585⟩,⟨⟨(R Z543 u67 67),Z5409,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1553,Z6933,Z1553,Z1553⟩,Z2658,Z3875⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5602 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1879,(R Z7518 u108 108),Z1879,Z1879⟩,Z2853,(R Z4901 u124 124)⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z5761,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R Z2159 u46 46),(R u62 (R u57 Z3125 57) 62),Z5107⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5298,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1320 94),Z6731,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2454,Z3675⟩,⟨⟨Z583,(R (R (R Z5441 u32 32) u96 96) u124 124),Z583,Z583⟩,⟨(R u65 Z1700 65),(R Z7049 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 (R u36 Z2676 36) 52),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5619 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1949 u46 46),Z7655,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z1058,(R Z5800 u124 124),Z1058,Z1058⟩,Z2214,(R (R Z3261 u125 125) u128 128),Z5148⟩⟩,⟨⟨⟨Z457,(R (R Z5342 u32 32) u96 96),Z457,Z457⟩,⟨(R Z1391 u92 92),Z6851,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2541 121),Z3752⟩,⟨⟨Z644,Z5496,Z644,Z644⟩,⟨(R (R Z1762 u66 66) u100 100),Z7203,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2741,(R Z4797 u124 124)⟩,⟨⟨Z905,(R (R (R Z5641 u32 32) u96 96) u124 124),Z905,Z905⟩,⟨Z2030,Z7775,Z2030,Z2030⟩,(R u57 Z2948 57),(R Z5040 u124 124)⟩,⟨⟨(R u94 Z1104 94),Z5839,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u36 Z2250 36),Z3427,Z5184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25784 ok25784)
