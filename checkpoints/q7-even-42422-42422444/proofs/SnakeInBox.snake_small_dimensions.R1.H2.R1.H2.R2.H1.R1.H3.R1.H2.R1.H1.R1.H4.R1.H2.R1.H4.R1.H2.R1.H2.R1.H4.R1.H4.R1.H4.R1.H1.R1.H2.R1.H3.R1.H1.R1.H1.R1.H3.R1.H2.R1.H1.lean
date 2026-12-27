import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 126459138850916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113263389532354) (lf 7969849213937586257956) (lf 113263389532354) (lf 113263389532354)) (lf 16040911055)) (node (node (lf 112710479093893) (lf 918828887084204072) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 131949851967578) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 891820483728162884) (lf 52232775720983) (lf 52232775720983)) (lf 1117028512710705334)) (node (node (lf 12147925125) (lf 112161729380396) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319459988) (lf 6125057699778824273932) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 69825498701915) (lf 3227927)) (node (node (lf 8117288054694580748428) (lf 131953610063926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 860289795624386718) (lf 855766399552307222) (lf 860289795624386718) (lf 860289795624386718)) (lf 108203214782563847118798918) (lf 3359067))) (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1026932871938129996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 972868785957175334) (lf 5436465227) (lf 5436465227)) (lf 140753663541484)) (node (node (lf 1433759) (lf 102260621656104) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 76973666336780) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 118754235842640) (lf 53332287348821) (lf 53332287348821)) (lf 892989)) (node (node (lf 14429708439) (lf 1116987273641672748) (lf 14429708439) (lf 14429708439)) (node (lf 1107986125593821334) (lf 76972793921548) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690018385) (lf 3162407)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 7010483408616565243930) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129454243941) (lf 3359079))) (node (node (node (lf 11074117765) (lf 8412553052910864777244) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 9150548947436481200212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192783) (lf 972870984980430890) (lf 62128917192783) (lf 62128917192783)) (lf 2007251)) (node (node (lf 11879456909) (lf 1080976068271767592) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 6124994647185017716744) (lf 97318457409680) (lf 97318457409680)) (lf 1777877) (lf 14093884496544902529086)) (node (node (lf 972865490509791368) (lf 112162266251316) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105016045559979) (lf 891794097059708948) (lf 105016045559979) (lf 105016045559979)) (lf 6913040483) (lf 3178809)) (node (node (lf 15100813469) (lf 117661435084876) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 6494001599448057430048) (lf 125907840311429) (lf 125907840311429)) (lf 130857723248810) (lf 3424627))) (node (node (node (lf 1188959098322862084) (lf 8412634117704157593628) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 8486511197877514797142) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1071953475720052784) (lf 48933972369429) (lf 48933972369429)) (lf 2007221)) (node (node (lf 14161207443) (lf 1035953265466703912) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 7969849198544423469064) (lf 12550824099) (lf 12550824099)) (lf 6510321749) (lf 3326217)) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 7010501420816051503126) (lf 12685107357) (lf 12685107357)) (lf 107598678076773038304280644) (lf 3227975)) (node (node (lf 1351717) (lf 14362034262) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 7969903254934091546656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177933) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 16643981323) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 7969759143044550311974) (lf 44535388921869) (lf 44535388921869)) (lf 62129856946281)) (node (node (lf 918820095555379332) (lf 12080021544) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 1035951068054077536) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 108858631127110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466164312)) (node (node (lf 117108525670533) (lf 123156845821996) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 8191093036038052151308) (lf 3691307031) (lf 3691307031)) (lf 69825364451415) (lf 3162395)) (node (node (lf 8117414157133615890572) (lf 8265060179407863906358) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 891795196571336726) (lf 13356277955) (lf 13356277955)) (lf 131407143526567) (lf 3539291))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1008918475173527628) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 1071947978162110502) (lf 5302214727) (lf 5302214727)) (lf 140753663541424)) (node (node (lf 1187857) (lf 14227767336) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 972868787232243750) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509781) (lf 1071975465952804952) (lf 123709622509781) (lf 123709622509781)) (lf 2105581)) (node (node (lf 7896026205551422750854) (lf 9150666019036560490540) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623157) (lf 675621313334919188) (lf 8120623157) (lf 8120623157)) (lf 53332287299617) (lf 3244331)) (node (node (lf 14966579355) (lf 8412634134196832010298) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 792718202181648410) (lf 15369543875) (lf 15369543875)) (lf 62129454243881) (lf 3228009))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8412724220483030745172) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 855780691592855600) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 1204243) (lf 1026937269984591912) (lf 1204243) (lf 1204243)) (node (lf 131953275027600) (lf 7969732104954111623176) (lf 131953275027600) (lf 131953275027600)) (lf 16711950553) (lf 17249018081)) (node (node (lf 118757994430600) (lf 123157382692916) (lf 118757994430600) (lf 118757994430600)) (node (lf 855787295844155546) (lf 8781623037976501747732) (lf 855787295844155546) (lf 855787295844155546)) (lf 15369789603) (lf 3359035)) (node (node (lf 2617548835) (lf 126457528238156) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 6494019613846566944800) (lf 56630687883331) (lf 56630687883331)) (lf 1941613) (lf 3408249))) (node (node (node (lf 1187977) (lf 8412670146501176623132) (lf 1187977) (lf 1187977)) (node (lf 97318390292645) (lf 1026938371241181270) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1071953475720249392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147447)) (node (node (lf 46732801187861) (lf 1080990361923141672) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 999873890375827464) (lf 3557187605) (lf 3557187605)) (lf 6241820701) (lf 3260685)) (node (node (lf 85837127663781805736280084) (lf 1008905279020679220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 851282596235411612) (lf 747680008495218710) (lf 851282596235411612) (lf 851282596235411612)) (lf 125909316706469) (lf 3490125)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 8781623044573571514400) (lf 14564237449) (lf 14564237449)) (lf 15906480301) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 810733698323644444) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 16644030584) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114897932) (lf 792724800862027814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856716849)) (node (node (lf 81605370723245044590002182) (lf 837769590141796392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068487) (lf 999907975907491910) (lf 135804653068487) (lf 135804653068487)) (lf 140754200461528)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 765688909446594572) (lf 100617327796375) (lf 100617327796375)) (lf 123160269340878) (lf 3522845)) (node (node (lf 4228128799) (lf 1116992771199811638) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 972859988790345750) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 3440993))) (node (node (node (lf 2483134469) (lf 8264952078723155656732) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 9150621000632472748108) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 8191147095726255112234) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 5435957261) (lf 15301640232) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 130849736343632) (lf 1450033) (lf 1450033)) (lf 136904298930391) (lf 2007261)) (node (node (lf 10805764233) (lf 7896026217641687826484) (lf 10805764233) (lf 10805764233)) (node (lf 1405189058061565992) (lf 7010483405318030360596) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 12986944727638820388896) (lf 3457325)) (node (node (lf 1318945) (lf 1026922976333479994) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 891797393983979546) (lf 14295867589) (lf 14295867589)) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 9150611997831264501844) (lf 12550791339) (lf 12550791339)) (node (lf 5839151123) (lf 891809488611885104) (lf 5839151123) (lf 5839151123)) (lf 1108019663920054450)) (node (node (lf 3422740499) (lf 1026938369496236072) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 7010510420318724866056) (lf 3959873587) (lf 3959873587)) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124085) (lf 693636811356061718) (lf 4094124085) (lf 4094124085)) (lf 1859779) (lf 3522875)) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8781442900588476366880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315693645) (lf 3506553))) (node (node (node (lf 614411) (lf 1116978477548650524) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 1080981566769725526) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 972881979022901310) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 12147925139) (lf 98967589650476) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 6272568601973985820684) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15101304989) (lf 3244303)) (node (node (lf 88521223397525) (lf 102266795671606) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705567) (lf 765694407004733462) (lf 69823216705567) (lf 69823216705567)) (lf 1099004218327990436) (lf 3391829)) (node (node (lf 125906229436579) (lf 15301640282) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760544960648) (lf 7969741127546529169444) (lf 118760544960648) (lf 118760544960648)) (lf 69826572574767) (lf 327691)))) (node (node (node (node (lf 1597573) (lf 1008892084880736284) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 9150539935839179931724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062962225558880396) (lf 855775195645329446) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13577312605488510992432)) (node (node (lf 1695889) (lf 1008906378532012072) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 9150666050922397696102) (lf 7449468967) (lf 7449468967)) (node (lf 9076770979996205891734) (lf 8191327257303536304202) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007709)) (node (node (lf 10256777044239291965446) (lf 9150503889449974857772) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 7969849200743446724620) (lf 135801968320663) (lf 135801968320663)) (lf 1008928926440472734) (lf 3277089)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 972859989864153110) (lf 15235375299) (lf 15235375299)) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 10000343173) (lf 7527091322972686172188) (lf 10000343173) (lf 10000343173)) (node (lf 7046832169) (lf 8265105231896812109908) (lf 7046832169) (lf 7046832169)) (node (lf 16040714443) (lf 7969885246033140170794) (lf 16040714443) (lf 16040714443)) (lf 811091)) (node (node (lf 5436088337) (lf 1032232) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 134706147213416) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16711885015) (lf 1810621)) (node (node (lf 14563942549) (lf 9150404814656219037748) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 7010555462912068419604) (lf 34638576050203) (lf 34638576050203)) (lf 1153045214564941984) (lf 3391797)) (node (node (lf 1297089471455674384) (lf 9150620990736868098106) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295801989) (lf 84669375315994) (lf 14295801989) (lf 14295801989)) (lf 16040878251) (lf 3457393))) (node (node (node (lf 1368199) (lf 10470015004) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1080981565830021206) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 909823887121399856) (lf 14430134467) (lf 14430134467)) (lf 958517)) (node (node (lf 12013707411) (lf 136347495645224) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7010555456314998652936) (lf 12148170899) (lf 12148170899)) (lf 6510321755) (lf 3211529)) (node (node (lf 102265051635858) (lf 8412634130898297126964) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094074909) (lf 720658410730946582) (lf 4094074909) (lf 4094074909)) (lf 57731139264581) (lf 3547567)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 855771897110446112) (lf 14430101703) (lf 14430101703)) (lf 1941733) (lf 3391869))) (node (node (node (lf 81000833945388945089052676) (lf 9150620974244193681436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 1117015860944044122) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 8191327250706466537534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130743)) (node (node (lf 117110136283283) (lf 837764094731173932) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574692) (lf 6272586616372495335436) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1008927826794610844) (lf 3195157)) (node (node (lf 88521223348365) (lf 12214550582) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844192430) (lf 8781442895090918227990) (lf 105015844192430) (lf 105015844192430)) (lf 61029942616135) (lf 3359063)) (node (node (lf 125906229436549) (lf 1032282) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175202411205714526218) (lf 765702103586127908) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194319) (lf 12214255627))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 131956697071716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 855774096133701668) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 112711552835717) (lf 1008900880973791272) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 136347898544218) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 1071964470836527172) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 14295408773) (lf 116559775957036) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 6493992581253686394892) (lf 1499191) (lf 1499191)) (lf 53332690034719) (lf 3277079)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 8781505945485701529622) (lf 1597507) (lf 1597507)) (lf 108203214782563847118798886) (lf 3391835))) (node (node (node (lf 1597587) (lf 8412490002516081475612) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1117004865827717196) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 8781623047872106397734) (lf 5436465223) (lf 5436465223)) (lf 1153054011731837104)) (node (node (lf 1695903) (lf 1116994970222805032) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 81371712847892) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 1071975465952673872) (lf 66526426882133) (lf 66526426882133)) (lf 761917)) (node (node (lf 14429905047) (lf 1008900882987483180) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 972854492306014220) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690018337) (lf 3227943)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (node (lf 11953940565910645915652) (lf 7969741122048971030554) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66527500755045) (lf 3408231))) (node (node (node (lf 13221601413) (lf 8486340029205837201436) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 1008922871206723668) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62128917192781) (lf 8781623050071129653290) (lf 62128917192781) (lf 62128917192781)) (lf 2007219)) (node (node (lf 10805715081) (lf 1117004865827602472) (lf 10805715081) (lf 10805715081)) (node (lf 131953275027628) (lf 7969687068957837836296) (lf 131953275027628) (lf 131953275027628)) (lf 16711885013) (lf 14093884496544902398014)) (node (node (lf 118757994446996) (lf 116560312827956) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911211163) (lf 81370840432660) (lf 105015911211163) (lf 105015911211163)) (lf 15504023779) (lf 3227961)) (node (node (lf 15100813457) (lf 13690945612) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182341) (lf 7010510433512864399392) (lf 125908377182341) (lf 125908377182341)) (lf 130857723052202) (lf 3506547))) (node (node (node (lf 9740061023700435124228) (lf 9150503880653881835548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238059478307651620) (lf 8855446079352376918102) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 972874283515314224) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 14161240211) (lf 1080989262411497512) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 855758702970912776) (lf 12550824083) (lf 12550824083)) (lf 6510321741) (lf 3178765)) (node (node (lf 15944730714125) (lf 8855392017465150701620) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 6494001593950499291158) (lf 12685058221) (lf 12685058221)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564253893) (lf 87967910199328) (lf 14564253893) (lf 14564253893)) (lf 16175177901) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 1106046) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 136354877866086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 7010555472807673069606) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 98962086723624) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 9150666047623862812768) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 1071965570347958342) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1153058410315284696)) (node (node (lf 117110136348821) (lf 125355869110316) (lf 117110136348821) (lf 117110136348821)) (node (lf 7986405415) (lf 738667311682322444) (lf 7986405415) (lf 7986405415)) (lf 105784551419033653416149022) (lf 3277083)) (node (node (lf 1302559) (lf 8412634131997808754742) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 909809593470238742) (lf 13624713411) (lf 13624713411)) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 2483101701) (lf 7527082315773431414812) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 8855464088253328293964) (lf 7046766631) (lf 7046766631)) (node (lf 6375989323) (lf 7010555475006696325162) (lf 6375989323) (lf 6375989323)) (lf 140753663525040)) (node (node (lf 1140957193) (lf 14362001448) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 96765278486576) (lf 12819226791) (lf 12819226791)) (node (lf 14564384981) (lf 1071978764487688286) (lf 14564384981) (lf 14564384981)) (lf 2105565)) (node (node (lf 10805764245) (lf 1116987274044571692) (lf 10805764245) (lf 10805764245)) (node (lf 8120623145) (lf 675621314945531924) (lf 8120623145) (lf 8120623145)) (lf 12986944728738600517712) (lf 3260715)) (node (node (lf 12819095703) (lf 9150503897146556252218) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8191147086930162090010) (lf 117111747289283) (lf 117111747289283)) (lf 66527500754985) (lf 3342697))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 8486511196778003169364) (lf 11611234467) (lf 11611234467)) (node (lf 5839167571) (lf 7969849220534656024624) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 1543675923) (lf 1117009263874179112) (lf 1543675923) (lf 1543675923)) (node (lf 131953275011216) (lf 738665112659066888) (lf 131953275011216) (lf 131953275011216)) (lf 2040025) (lf 17248952545)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1071938082557460500) (lf 846779546229620890) (lf 846779546229620890)) (lf 1892579) (lf 3391803)) (node (node (lf 2885984291) (lf 131955086458956) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 792721500716531744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584194661) (lf 3424633))) (node (node (node (lf 106507) (lf 9150539909450900865052) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 9150621006130030886998) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974708232082422267924) (lf 891817185193279550) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800679)) (node (node (lf 10182836931262867980292) (lf 1117019159478976552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074917) (lf 972852293282758664) (lf 4094074917) (lf 4094074917)) (lf 6241755165) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 8486511179185817124916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 8781397859094644441110) (lf 1564735) (lf 1564735)) (lf 130307497435301) (lf 3178833)) (node (node (lf 88253503491431971867082756) (lf 136353804124246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14497136836) (lf 1071944679627227168) (lf 14497136836) (lf 14497136836)) (lf 1957999) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 10469310492) (lf 1106053) (lf 1106053)) (node (lf 127005338427555) (lf 954875277229064268) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 7231979452087373643814) (lf 112713566560397) (lf 112713566560397)) (lf 62129722695761)) (node (node (lf 1187975) (lf 12214255656) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150621013826612281444) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571270) (lf 8781650087062056714310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 10256632915856606773254) (lf 11543756844) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 7010555458514021908492) (lf 105015642742935) (lf 105015642742935)) (lf 1008928926440472734) (lf 3178785)) (node (node (lf 6375612447) (lf 9150611981338590085174) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 999881586957221910) (lf 14161600707) (lf 14161600707)) (lf 135805189808295) (lf 3490145))) (node (node (node (lf 4630618117) (lf 8412526031313100505116) (lf 4630618117) (lf 4630618117)) (node (lf 2751766537) (lf 9150666036628746534988) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 792726999885283370) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 2214731785) (lf 15435874344) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 1103503968992739416) (lf 62125695672361) (lf 62125695672361)) (lf 15101272279) (lf 2007229)) (node (node (lf 14563942551) (lf 8412535051706494795828) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 7010510426915794632724) (lf 1531963) (lf 1531963)) (lf 1153045214564942040) (lf 3211569)) (node (node (lf 53328528777233) (lf 102263037837370) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 891797395594592282) (lf 15369609413) (lf 15369609413)) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 581639) (lf 126454307012636) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 9150621005030519259220) (lf 12550758563) (lf 12550758563)) (node (lf 14430150867) (lf 7969885249331675054128) (lf 14430150867) (lf 14430150867)) (lf 991349)) (node (node (lf 5570224147) (lf 1035945568885194792) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 7969741112153366380552) (lf 12282405043) (lf 12282405043)) (lf 104576584825608357357895706) (lf 3482023)) (node (node (lf 837756402579759250) (lf 12080627764) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124077) (lf 693636812966674454) (lf 4094124077) (lf 4094124077)) (lf 1859747) (lf 3244351)) (node (node (lf 12013838499) (lf 14227816532) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 855771895499833376) (lf 13893165251) (lf 13893165251)) (lf 7315693613) (lf 3187075))) (node (node (node (lf 1155085) (lf 8412724189696705167388) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1117010363788755030) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 999903577189777470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986798647)) (node (node (lf 14295408787) (lf 9150395803058917769260) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995749) (lf 6493929530858903093260) (lf 103915996995749) (lf 103915996995749)) (lf 14832804045) (lf 3260687)) (node (node (lf 88521223397517) (lf 112162400469046) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 792716003158392854) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9003074083391570215076) (lf 3424597)) (node (node (lf 99517413499013) (lf 15435874394) (lf 99517413499013) (lf 99517413499013)) (node (lf 14497136776) (lf 747687705076613156) (lf 14497136776) (lf 14497136776)) (lf 13503521126143398363182) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 1026906483658653724) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 954875279644983372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 8781505954281794551846) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13577312604388730732592)) (node (node (lf 1302663) (lf 1116992771199516712) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1117019159881777254) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061472918) (lf 972888577166475338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007677)) (node (node (lf 12282159251) (lf 8486457131592242069548) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 891789697402585100) (lf 855784546461073558) (lf 855784546461073558)) (lf 122609909481630) (lf 3326241)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8781623039076013375510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108012517094375590) (lf 3424613))) (node (node (node (lf 11074084997) (lf 819740900128636956) (lf 11074084997) (lf 11074084997)) (node (lf 7046766601) (lf 8412679184486756958292) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 891806191687614506) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 5436219409) (lf 954875276826345512) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 6051162634893771505672) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15101272277) (lf 1153055660864929980)) (node (node (lf 14563844233) (lf 819754096684089396) (lf 14563844233) (lf 14563844233)) (node (lf 94905178124558541550665770) (lf 792714903646765076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1153045214564909216) (lf 3424565)) (node (node (lf 10805829789) (lf 9150666026733141884986) (lf 10805829789) (lf 10805829789)) (node (lf 15369543813) (lf 972862188887408666) (lf 15369543813) (lf 15369543813)) (lf 16040681643) (lf 3482023))) (node (node (node (lf 1630343) (lf 7822338307344378200092) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1117010363385856086) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 972874282441506864) (lf 14430134419) (lf 14430134419)) (lf 2040053)) (node (node (lf 14161191059) (lf 1035951066443415592) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 7969786148149640167432) (lf 12550856883) (lf 12550856883)) (lf 6241869909) (lf 3227913)) (node (node (lf 102265185853586) (lf 8855355988668131672116) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094009373) (lf 6125057705276382412822) (lf 4094009373) (lf 4094009373)) (lf 55531981545509) (lf 3195205)) (node (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 8781505950983259668512) (lf 15503843527) (lf 15503843527)) (lf 1941709) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 9150666010240467468316) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1117018059967332442) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834291348) (lf 972881980096708670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781975)) (node (node (lf 10537312389) (lf 8412553061706957799468) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675319574676) (lf 7010456379322219577356) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1826911) (lf 3227925)) (node (node (lf 103914654638221) (lf 123157516910646) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015844192414) (lf 855766397941694486) (lf 105015844192414) (lf 105015844192414)) (lf 61029942616103) (lf 3408215)) (node (node (lf 810742502000967812) (lf 125359358771296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256455500754599946) (lf 7010555471708161441828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194287) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 136354743648356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 51132727140427) (lf 999889283538616356) (lf 51132727140427) (lf 51132727140427)) (lf 1080995317645164718)) (node (node (lf 112711552966797) (lf 1080958476085461032) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 9150612004428334268512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 909835981749305414) (lf 52232641372183) (lf 52232641372183)) (lf 8121147497)) (node (node (lf 14295670933) (lf 117659287601196) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 7010501415318493364236) (lf 4228309031) (lf 4228309031)) (lf 69825498701911) (lf 3293463)) (node (node (lf 8117414157133615939724) (lf 12214845494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 891795194960723990) (lf 4765294659) (lf 4765294659)) (lf 108203214755541699262988326) (lf 3440987))) (node (node (node (lf 1597603) (lf 8486276978811053899804) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 8486511192379956658252) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 999890383721447462) (lf 6376005711) (lf 6376005711)) (lf 132507124990128)) (node (node (lf 1695919) (lf 102263037575208) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 84670247731226) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 130849266532432) (lf 66526963769431) (lf 66526963769431)) (lf 14020074998952721350716)) (node (node (lf 118209782145171) (lf 8855464070661142249516) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8781623033578455236620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 3309863)) (node (node (lf 10671579287) (lf 12483280954) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 747682207518474266) (lf 13758931139) (lf 13758931139)) (lf 57731273498665) (lf 3424615))) (node (node (node (lf 11074183301) (lf 9150422815860589019164) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 1026937269984641108) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716465226540220432) (lf 1071950177185366058) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023651)) (node (node (lf 11879456905) (lf 963886874261880872) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 7969714090555602108424) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16711950553) (lf 14093884496544365527102)) (node (node (lf 118757323341960) (lf 117659824472116) (lf 118757323341960) (lf 118757323341960)) (node (lf 855787295844221098) (lf 1071938082557263892) (lf 855787295844221098) (lf 855787295844221098)) (lf 1876195) (lf 3277113)) (node (node (lf 1008894837821505680) (lf 123158993305676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 7969741125347505913888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129757540335786) (lf 3252619))) (node (node (node (lf 1188972292932182022) (lf 918820094346887196) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90673421238057828838834188) (lf 9150593984532266614870) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132995510293) (lf 8781623053369664536624) (lf 51132995510293) (lf 51132995510293)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 1117018059967332392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 891787498379329544) (lf 1482805) (lf 1482805)) (lf 6510321693) (lf 3195149)) (node (node (lf 18143888187405) (lf 9150539922645040398388) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 7969741119849947774998) (lf 12685058205) (lf 12685058205)) (lf 107598678058756990325784612) (lf 3342663)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277897) (lf 1071944679627030560) (lf 13356277897) (lf 13356277897)) (lf 15906676941) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 1117004865827602443) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 15436071014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 7969786164642314584102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856913489)) (node (node (lf 918828892453732493) (lf 1080962874132037672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 1080987064327864416) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748167) (lf 972886378143219782) (lf 119311441748167) (lf 119311441748167)) (lf 140754200477940)) (node (node (lf 117110136283269) (lf 126455380754476) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 7969741114352389636108) (lf 105015642841255) (lf 105015642841255)) (lf 123710025162959) (lf 3293467)) (node (node (lf 2214846491) (lf 9150548930943806783542) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 7969903249436533407766) (lf 14161584323) (lf 14161584323)) (lf 135805726941383) (lf 3342687))) (node (node (node (lf 4630585349) (lf 7822230220953321111580) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 9150611993433217990732) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 792726998274670634) (lf 7449731147) (lf 7449731147)) (lf 974965)) (node (node (lf 2214731789) (lf 737320) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 108859503738950) (lf 16040452263) (lf 16040452263)) (lf 14564384981) (lf 2105533)) (node (node (lf 10134659209) (lf 100067638165556) (lf 10134659209) (lf 10134659209)) (node (lf 8120606761) (lf 7010456383720266088468) (lf 8120606761) (lf 8120606761)) (lf 12986944728738600517664) (lf 3309867)) (node (node (lf 14966579351) (lf 954865381624414266) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 792718203792261146) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642341) (lf 3285391))) (node (node (node (lf 73735) (lf 10469720092) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 8855446078252865290324) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 8191210149419573297200) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 1812111379) (lf 116556688949288) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 6272640657369000624136) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 141303889133792)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 5903651740395191353366) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007363) (lf 3440955)) (node (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 7969786161343779700768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584194637) (lf 3449251))) (node (node (node (lf 221195) (lf 954848891365916700) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 1035945570495938646) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726246480931749908) (lf 891817186803892286) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800663)) (node (node (lf 10182981059645083369476) (lf 1117024657037197352) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074901) (lf 7010429357724455305228) (lf 4094074901) (lf 4094074901)) (lf 15101305045) (lf 3162383)) (node (node (lf 85837127663780156267462668) (lf 8855464075059188760628) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 6494019608349008805910) (lf 69823216705591) (lf 69823216705591)) (lf 1099008066820260036) (lf 3342673)) (node (node (lf 99517413499043) (lf 14362329174) (lf 99517413499043) (lf 99517413499043)) (node (lf 118760544960648) (lf 6494001601647080685604) (lf 118760544960648) (lf 118760544960648)) (lf 69826572574823) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 918820090991149084) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 8265096220299510841420) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 7969849215037097885734) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129454063665)) (node (node (lf 1302673) (lf 954863182198259752) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 9150666049822886068324) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 1071965570348154950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007707)) (node (node (lf 10256777031044682629126) (lf 8412634126500250615852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 7969786150348663422988) (lf 135802505322663) (lf 135802505322663)) (lf 123160269340830) (lf 3211553)) (node (node (lf 2080595991) (lf 112162668904506) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 82470352060438) (lf 15235342531) (lf 15235342531)) (lf 1108016365720846534) (lf 3514795))) (node (node (node (lf 4630683653) (lf 8855247889082935050268) (lf 4630683653) (lf 4630683653)) (node (lf 7046766629) (lf 1117004866230616140) (lf 7046766629) (lf 7046766629)) (node (lf 13893198023) (lf 855777393057972266) (lf 13893198023) (lf 13893198023)) (lf 1007715)) (node (node (lf 3288473609) (lf 16107044904) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 134704670769240) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16711885015) (lf 1941725)) (node (node (lf 14563860617) (lf 8486322028001467220020) (lf 14563860617) (lf 14563860617)) (node (lf 33539064422427) (lf 747678908983590932) (lf 33539064422427) (lf 33539064422427)) (lf 1013431976714764448) (lf 3244337)) (node (node (lf 1297054836638056464) (lf 9150593969139103825978) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931077) (lf 909811792493494298) (lf 13758931077) (lf 13758931077)) (lf 13282160193960349040680) (lf 3408241))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 9150666041026793046100) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 891809490222497840) (lf 14295916739) (lf 14295916739)) (lf 958565)) (node (node (lf 10134659219) (lf 1080981565829988392) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 747672311913824264) (lf 12550840499) (lf 12550840499)) (lf 104576584816600607743361050) (lf 3514795)) (node (node (lf 86871888846994) (lf 7822338320538517733428) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094124061) (lf 7010483406417541988374) (lf 4094124061) (lf 4094124061)) (lf 1876069) (lf 3309887)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 7969849211738563002400) (lf 14430036163) (lf 14430036163)) (lf 7315497005) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 9150593952646429409308) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1035951066443415642) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 104460584615998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 100067101294636) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 675616915288408076) (lf 99517816152213) (lf 99517816152213)) (lf 14832803997) (lf 3293455)) (node (node (lf 86322065875085) (lf 116560447045686) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309487) (lf 7969786155846221561878) (lf 105015911309487) (lf 105015911309487)) (lf 1099008066820014244) (lf 3490133)) (node (node (lf 125906229502117) (lf 16107044954) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497120392) (lf 7010528450110397169700) (lf 14497120392) (lf 14497120392)) (lf 13503584177088541343790) (lf 12214255623)))) (node (node (node (node (lf 1335431) (lf 1116978477548240924) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 9150548943038434689100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 8191246172719034187814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107185)) (node (node (lf 1433735) (lf 100064014286888) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 792710508083281932) (lf 11879702699) (lf 11879702699)) (node (lf 9076798001593970114710) (lf 8781623067663315697738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958525)) (node (node (lf 14429642899) (lf 954857687458938924) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220161190) (lf 891789699013197836) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843297) (lf 3195173)) (node (node (lf 10805829787) (lf 125356808634426) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 999881587628425238) (lf 1613893) (lf 1613893)) (lf 1108016365720617126) (lf 3457381))) (node (node (node (lf 13221568645) (lf 8264961085922410414108) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8486466160781729382484) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 7969903260431649685546) (lf 16040714439) (lf 16040714439)) (lf 679987)) (node (node (lf 9731940489) (lf 1008918473160097832) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 6124949611188743929864) (lf 132503030849709) (lf 132503030849709)) (lf 15101272277) (lf 69826438225983)) (node (node (lf 14563942537) (lf 102266661453876) (lf 14563942537) (lf 14563942537)) (node (lf 94905178124558541550665754) (lf 792714905257377812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1153045214430691488) (lf 3473717)) (node (node (lf 15100813471) (lf 1116994970625966138) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 738678305187987488) (lf 125908377247941) (lf 125908377247941)) (lf 15235375275) (lf 3506545))) (node (node (node (lf 1122313) (lf 918820091930968092) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 117656200626262) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 999895880608383024) (lf 963886882651390098) (lf 963886882651390098)) (lf 2007269)) (node (node (lf 10403111059) (lf 1117015860944044072) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 792708308187611144) (lf 12282388643) (lf 12282388643)) (lf 6241869901) (lf 3260681)) (node (node (lf 1286173) (lf 7896161325630509187124) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 6272631657866327261206) (lf 12685107381) (lf 12685107381)) (lf 59930430971973) (lf 3227973)) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (node (lf 15503909063) (lf 7969885240535582031904) (lf 15503909063) (lf 15503909063)) (lf 1941677) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 1116978477951549468) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 1117019159478976602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 8781623061066245931070) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 12147990677) (lf 8486340038001930223660) (lf 12147990677) (lf 12147990677)) (node (lf 1098977826827436180) (lf 7010483400919983849484) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332690034775) (lf 3162391)) (node (node (lf 121506840682637) (lf 125356540198966) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015844126878) (lf 7969849206241004863510) (lf 105015844126878) (lf 105015844126878)) (lf 57731273252903) (lf 3424599)) (node (node (lf 1026919682631049378) (lf 136354475212896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893214411) (lf 7969786163542802956324) (lf 13893214411) (lf 13893214411)) (lf 132507192058063) (lf 14362402902))))) (node (node (node (node (node (lf 286727) (lf 16644104312) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 15301853284) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 972867686445547556) (lf 59928820162635) (lf 59928820162635)) (lf 1974385)) (node (node (lf 774704907479523460) (lf 1116987273641295912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 9150621011627589025888) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 909835983359918150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793)) (node (node (lf 99516339626117) (lf 11543461932) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 7969732107153134878732) (lf 4228309015) (lf 4228309015)) (lf 69825498701903) (lf 3326231)) (node (node (lf 8117414155484147122316) (lf 918834385582129206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 7969885235038023893014) (lf 5033746499) (lf 5033746499)) (lf 131407143526599) (lf 3490139))) (node (node (node (lf 873787397950718084) (lf 9150359765465805717532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670247) (lf 9150593979034708475980) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 8781650069469870669862) (lf 7449747535) (lf 7449747535)) (lf 1153054011731837104)) (node (node (lf 927837191354318982) (lf 13690830888) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 972868786829590566) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 999917871512141912) (lf 66526963769429) (lf 66526963769429)) (lf 2105589)) (node (node (lf 118209782210711) (lf 9150611975841031946284) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421737) (lf 1071933684510949388) (lf 3691421737) (lf 3691421737)) (lf 53332555800657) (lf 3195179)) (node (node (lf 12819095707) (lf 918836584605384762) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 765696606027989018) (lf 14295802051) (lf 14295802051)) (lf 66528037642343) (lf 3178857))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1117009263874228308) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078771728) (lf 7231979457584931782704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023635)) (node (node (lf 11879587985) (lf 1008922871206674472) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 6125057697579801018376) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1843417) (lf 17249018097)) (node (node (lf 118757994446984) (lf 12080332852) (lf 118757994446984) (lf 118757994446984)) (node (lf 855787295844221082) (lf 972858890352525332) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369789635) (lf 3309881)) (node (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 747685506053357600) (lf 1630279) (lf 1630279)) (lf 130857051963562) (lf 3375481))) (node (node (node (lf 1122437) (lf 8265096193911231774748) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307602444) (lf 9150611998930776129622) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632900) (lf 999895881279586352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147479)) (node (node (lf 1220629) (lf 125352782102568) (lf 1220629) (lf 1220629)) (node (lf 3557187621) (lf 972852292208951304) (lf 3557187621) (lf 3557187621)) (lf 6241820749) (lf 3244301)) (node (node (lf 51129505521677) (lf 8265105214304626065460) (lf 51129505521677) (lf 51129505521677)) (node (lf 12684992669) (lf 8191102048734865047574) (lf 12684992669) (lf 12684992669)) (lf 107598678076773038304034852) (lf 3342667)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253833) (lf 972865487422292000) (lf 14564253833) (lf 14564253833)) (lf 15906676909) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 774704900767809564) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 136355548954736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 8191147093527231856678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856913457)) (node (node (lf 918828892453707908) (lf 1116991671687872552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 1117015861346893920) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 8781623065464292442182) (lf 122609976631495) (lf 122609976631495)) (lf 136905708437720)) (node (node (lf 7822230220957683957892) (lf 131952938975276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 7969759128750899150860) (lf 105015642841239) (lf 105015642841239)) (lf 123710025162911) (lf 3490077)) (node (node (lf 2214846487) (lf 1008906378532306998) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 909809595080851478) (lf 15235326147) (lf 15235326147)) (lf 135805726941351) (lf 3408225))) (node (node (node (lf 1409392645) (lf 810733700873879580) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 1026932873683042380) (lf 3288670245) (lf 3288670245)) (node (lf 6375989319) (lf 7969786166841337839658) (lf 6375989319) (lf 6375989319)) (lf 1007735)) (node (node (lf 3288473613) (lf 15033172008) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 122053643190352) (lf 16040583343) (lf 16040583343)) (lf 15101272279) (lf 2007277)) (node (node (lf 14563860629) (lf 7822239241346715402292) (lf 14563860629) (lf 14563860629)) (node (lf 171531867439156) (lf 693635713455046676) (lf 171531867439156) (lf 171531867439156)) (lf 12986944728738600452128) (lf 3326251)) (node (node (lf 14966841503) (lf 9150539925943575281722) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 7969849208440028119066) (lf 125908377182403) (lf 125908377182403)) (lf 62129454227497) (lf 3309935))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 9150593983432754987092) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 855780693203468336) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 1812127763) (lf 1008923970718318632) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 6494001586253917896712) (lf 3959857203) (lf 3959857203)) (lf 104576584825608357357961290) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 131953475846196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548349) (lf 7010456384819777716246) (lf 1548349) (lf 1548349)) (lf 15504007331) (lf 3506491)) (node (node (lf 11208532131) (lf 13691240524) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 792721502327144480) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584194605) (lf 3473785))) (node (node (node (lf 352267) (lf 9150548916650155622428) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 9150666042126304673878) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 7969903271426765963326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800631)) (node (node (lf 10537312403) (lf 136347898544168) (lf 10537312403) (lf 10537312403)) (node (lf 3557072917) (lf 6051207673089068548108) (lf 3557072917) (lf 3557072917)) (lf 15101305037) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 9150666023434607001652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 69823216705583) (lf 765694405394120726) (lf 69823216705583) (lf 69823216705583)) (lf 1099008066820260004) (lf 3375445)) (node (node (lf 125905692565667) (lf 15033172058) (lf 125905692565667) (lf 125905692565667)) (node (lf 13289160840) (lf 7010510435711887654948) (lf 13289160840) (lf 13289160840)) (lf 69826572574799) (lf 1105960)))) (node (node (node (node (lf 1335429) (lf 954848888546983964) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 8486457149184428113996) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 8191210143922015158310) (lf 990904631520952460) (lf 990904631520952460)) (lf 13577312605488510992464)) (node (node (lf 1433745) (lf 963870381587218472) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1117018060370149476) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571222) (lf 111057654382666) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007675)) (node (node (lf 10256777044238822162438) (lf 8855355984270085161004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 792710507210866700) (lf 135802505322647) (lf 135802505322647)) (lf 123160269275294) (lf 3244321)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1071939182068891670) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846502) (lf 3375461))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 3288670217) (lf 963886874530332756) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 7969849217236121141290) (lf 14966972619) (lf 14966972619)) (lf 1007699)) (node (node (lf 3288604689) (lf 16643981352) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 118755511042136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1777879) (lf 1941693)) (node (node (lf 10805747849) (lf 8855256909476329340980) (lf 10805747849) (lf 10805747849)) (node (lf 34638576115739) (lf 765693307493105684) (lf 34638576115739) (lf 34638576115739)) (lf 9445746397716005191840) (lf 3309873)) (node (node (lf 10625756950164884652048) (lf 9150611983537613340730) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 999883785980477466) (lf 15369674949) (lf 15369674949)) (lf 16040878283) (lf 3441009))) (node (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1035945568885227606) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8781541988576371720240) (lf 14295916691) (lf 14295916691)) (lf 958549)) (node (node (lf 10403094675) (lf 117656200593448) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 7969759126551875895304) (lf 12148170915) (lf 12148170915)) (lf 1810525) (lf 3178761)) (node (node (lf 102265185861787) (lf 8265060178308352278580) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094074925) (lf 7969714098252183502870) (lf 4094074925) (lf 4094074925)) (lf 59930430972003) (lf 3350935)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 8191210140623480274976) (lf 15503777987) (lf 15503777987)) (lf 1974509) (lf 3375485))) (node (node (node (lf 80999653353768227677749252) (lf 1008892086894460956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 1080987063388209242) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 1071961172301447230) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130775)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 675616916899020812) (lf 103915996881045) (lf 103915996881045)) (lf 14832738461) (lf 3326223)) (node (node (lf 121506572230805) (lf 117659958689846) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911309471) (lf 792716004769005590) (lf 105015911309471) (lf 105015911309471)) (lf 1892455) (lf 3539285)) (node (node (lf 125905692565637) (lf 16643981402) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 7969759141945038684196) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 12214919222)))) (node (node (node (node (lf 1597575) (lf 6641602571436743295004) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1008918473160212556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097415308) (lf 972868784883367974) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419363505)) (node (node (lf 1695879) (lf 12482723880) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 792710508485935116) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1071967769371410506) (lf 1777753) (lf 1777753)) (lf 893021)) (node (node (lf 12282224791) (lf 9150548925446248644652) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 999876089399083020) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332690051161) (lf 3309861)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 1071939182069088278) (lf 55531042086981) (lf 55531042086981)) (lf 9076870067985174806694) (lf 3506533))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8855401042256591503444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 93465468338218) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 1026932871938015272) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 7969624018563054534664) (lf 132503030833297) (lf 132503030833297)) (lf 16711885013) (lf 14093884496544902529118)) (node (node (lf 87970997764232) (lf 837768492777685044) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178115550791936065562) (lf 855765300040679444) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1859683) (lf 3522869)) (node (node (lf 10805813393) (lf 116561923440716) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 8191093047033168429088) (lf 117111747289221) (lf 117111747289221)) (lf 130857723248842) (lf 3359091))) (node (node (node (lf 9740061023700435124228) (lf 8265060165114212745244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 8412724221582542372950) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 96764003221552) (lf 1744981) (lf 1744981)) (lf 2007253)) (node (node (lf 12013723795) (lf 123153758814248) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7231979435594699227144) (lf 12282388627) (lf 12282388627)) (lf 6241869853) (lf 3293449)) (node (node (lf 18143888236565) (lf 8265096207105371308084) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 6493992586751244533782) (lf 12685107373) (lf 12685107373)) (lf 59930162274341) (lf 3211591)) (node (node (lf 8338730055520019054755) (lf 14228111444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 891800694129475616) (lf 127008023044291) (lf 127008023044291)) (lf 16175177957) (lf 3473789))) (node (node (node (lf 95118293049477) (lf 11543085096) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 126452293746778) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1071961172301643838) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 14295474325) (lf 9150422824656682041388) (lf 14295474325) (lf 14295474325)) (node (lf 9002857884217955877012) (lf 7969714092754625363980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332690034767) (lf 3211543)) (node (node (lf 6936696433977169445004) (lf 126456051843126) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015575691422) (lf 8191210135125922136086) (lf 105015575691422) (lf 105015575691422)) (lf 61029808136231) (lf 3490135)) (node (node (lf 1026915284114751620) (lf 15033417824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 792723701350400036) (lf 13758980291) (lf 13758980291)) (lf 132507192058031) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p24826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e3ea875a8e3b1f5438e46a58fc61a923efc7e10d491f663ec86a48faf1f5c35247dd8fbe1a923e1c7dd0d4918fe3e1863e8f7f1efc31f409180a202426acc0cf009e3562689c4f51a25364602c8d909b371a546cd46c38d261b0a686c35d1a191a4632d869099c3196c670456f8cba15ba17ec66105f90bfe33082fe8433016410c422180b2088210ec0590439086e02c821a843f016410f44758cbe11d2094c057025115b632e856c8aeb19742ba45718cba15c22b9c65d0ae511ee32f847a88ef197c23b44738cbe11ca23cc65f08f10bee33082fa8603198418042f98cc20be2346c65b0d191a3e32d868e9b8319d468d4cf78cc233da0c0c551004d05fe0c086b902fd36561b187338bd209f2345c4b50cee1a2a122c06f032e0ce4122814e8e4f1ccc393472b9b2a06d2385c5e908290f8602d83e0848b0914395870a8eab1e2c3aa420b832a0c2410547678eae1d9a384c7d30e1136fe240852313c536f606581129b77073c0ff4db987ba12626dbc3871add36d619589a29a83131c29e46ed818a029a148c4c70a6508166ca81b881230a446a04063809a024437687d30dae018c00282049b670afc0534db1808602226b1c0911ac604526d7c0c11b5b016414f80a69b570264164476b81221bb43e9876b08891bde37b80909ad3010c0434d4b8a4a3342392c6ed012101960268064840b08141064061809a0182105c04d1ad21e2c392820b001e00146a54d69809a1b7c3828d689a9f02446a781b88e5b1e2c396475d8f8a1d723b2c7570ec936a60e881fa8ddf1bbc0484cd18122111c66886ec9b4f0a8c3104da581820b026d1c0451b43073c0fd4d9d809a02ac6ce4d9f812a0b026cec07700c21b6e36d86e6847f0ce411f4d9b89b2113c27e84d09a6f016469b4d9980de08fa6cbc29f05811d2e3ed874a9b2b1c0438b472b8f5a1caa375c72d0f161baa6c9c0c104ea35da6c8c29f0431363e35287c90fb61f6236ac6d50ee934de14f8d369b1b1fa43c1c7db0f051f2e3e687ca8deb1bd40484d8b8efe1e543f647718fb61dc2361c66d0a0a1b0a1c0c1a707013626157837c9b0f0b441b6833c9ac302fc6b047e58fce1f946914d85887e145a6b8c0bd1ae1360e04a8d3a9aab09040488d550e4d1c8e3e287228db71f1436d47498fce1d22372c7d50dc9332631f86a519921efa6c0cd7d0d8535fe3298d231afb1a9466487e49af732e43cb4d798ac6351631f8d450f2d35de02080869aeb1f543934d738086022a6b8c037010d1b463b280910da21bda378c6f1012135be04883cd0de21d863e287609adb10dc28d43d1870e12141e84d6b819e1bca6b4c05f0006044a399c7d50e65359e0d0837c9acb358c04846f38de60242380c7c50e01358e38087c50de11cde30889e88de71bcc38181128573024430886f505721b3e36787369ac305e469d46fd8fa61bf26afc3d70b2934f60488d3d0dad35763d6870a9ab7069c1be4d49854e0df2390cd490e4135660ca81129aaf1f4c3904d35812a34d26aac7d50ddd354e150837c9aa306d40488d4f9a7a1c4a6a6c2ab06f9352e089805f0dfa35263e986d69a8f06d407587150df31f5437c4d458fce1efa6a1c2ab0641081639280910d9e1bd20fec1fd002e08126a0c1cd041534fe06e815a9a7b1f4c3764d3b807e021a69cc059055634de0e782188f73016415581cf04351b4e36987b89a6b025c1be4d338cc61b0465dccbb0d1134c600c802503f50b1606282c49a5f10ec28d437b887614ca1bcc37b01420de2696c65f076213cc2394d2b83b2076c3284d298cb612fc34546d58daa1f42693c123064101f603e841e9a4b05340b44d238cc6343a39cc7db0e7134861b280fd1a3f198416982fa9a3b029428c4d158d4a14bc68a87d89a37196c363868a9a3333bc0134d178cde1b0a68ac7db0f1d344e0df80ff0305344632f8453095a13d407f84749a1f1a4c3614d0d8cbe0b5408282fa8f831f0431f47738f9a1dca685c7870f2a1d3a3c0c7e70f01342606382c09a0f196c3454d05890e1dbc3bcc7e70ef11cee3e6873a9a070a9c12a47b38d261afc30b87e50fce1eca680c68919ff14ac3c8c7cb0f9a1e4267ec65d0ada1ad423941d383a607441a5426d83a209b412a449b8722126a348c6c90d2133ee1af834a99db33b43474cf98ec61c0e3d6870299ef0d7416a82f899eb172c679c6550ace33c6352879b0f9a1f72677c1d303aa1942676c6770a2133ae310862b054633a621f80a699cf036c22e4ce589de106a671c6450c96125a289c1a30a25338633a868e99bf008c1c6838f021e0bd43284cdd89de107a66dc0930136071266cc91106be268a66bc65b0d2133561648cd381420712668c7d30ed5145607881ed004d126e21a8400892b126c32384948a2314540518510999f07e40f880268c8317a432084f706ce1aea666c4f70d75332e26786a50f0233263f387d6998f075c12a4cc58f921e663ed879884c7098c398c6a50e621eec3ef4cc389de1aea660c64f0c8e06940d3831e997f13642684cbd81b6038c0c14cbb8f8e32e63f387e4996f038c0aa4a4d8c96191c2cd8595055a086251fca3f149a128c5314a3f894a129c51f4cb590aa0d544d04cb386b6243a658c45508ae009a657c4d90d2a13f422784ce995b32b41958977094a25ea656c8ab094a22ba344c6530d11) (q (ReplayFast.packedGroup 6 0xe64328462981260e2c02380268c4b189435486289d8b1f243cc85609d8719943444ec188a63afe33f86509d7b12fc6964e678342399a75dc6630d111a76270869c9d73150c2b64eb78a8a091c2e044cf89b214042674eb587520eec01340438086023a106c20d00bd2fbe1838bee97071de42444b6b97060c145b54eb383ca159a758c5410caa3322757cb7f0612305a756c4430e453aae734852c9d53131468344b1896238b231fc63f1d4f1dd42334ea589ee106a751c4c108e93a862f586c08e7b1e7439e4e9f8cf636e274ec4ed0952385a74dc78b0de93a6612e825916253a5e582825b17f535f62d78562966311342344afd8fba1e742b04afb9afa1b02576cafb15da2cc40b18afc95f72bec5d04e958a021342749cbaf17aa058458c46d58daa11a2748c7a90fd51b4e36987dc9bfb37f43e14e2f9c5e119a747c6530d121f24596c7990f2a18d42b14afb965a059457d4aed82be05845764e8d854a075c10d4e8b818e365a744c29f1d0f073c10d4e858c6218e42434e838f061e3c296422580de0a2437a41c9844a07240f54e818cd61b0273fc0c71cfb06840534e7b818e39e60d180a69cef0a741348e7583a2095256ece7515ba08a46084e758472089c11b8ad49ce7172c7264e718fca1f1a737c6d30f9d36366c684d09cdb171c2ed84009cd7102403c4d9984b601dc3758d988db71b6c03b4e698f261f7a733c2a7014d399624d8e638bb617026b1c04f1ac5398612d81cd1b31397e02480269cbb1534393c67d0ca10ad614482b50e4e366272dc4310af20f3272cc1a501ba04a26b2c18f1aca046272bc2d306ca0bea1a1c3431a050b2e060808a85870b2c04b82c29cab13dc04281889ca7131c29b4e5199721afa264c4c90d21393e1838b649c9b15042b14e45889612842344d798b061e843cb469d8896391234dc6a10d3a1a6c2a08d789c9714143618e498a5a391e3c987ec9c8b128436184690ee61faa721c0fd05f5390627686ba9c7f13b42394e3d8cf21b1c3464e3b81ae054a71cc4731c6f192c2b64e35854e0dfa719c5d70d7538c63ee86d30c3538be3ba87de9c5b19dc6834e2b8a0213642964e298ee21e642b0863908cd389e16a82fa9c4b19fc24e4e2385a6383a710c67f063d387e22984769c3b0edc23d4e1b818e14cc0d18cea9c331b2c29e4e1788a611d270ac2d305f9384e25d84729c230ef42b94e0f8cfe048c18f4e0d849a33ea705c5450b7d38261b583469c0f19fc0918e05896e125a701c67f02463806256849699fb0edc67e4dff8d6e1ab431044d38a02134a6fec77308d137ee08484789bf315242a380269bef129c233839d083d36ce15e8db29beb0d7c35d4de589b637926f9c0ff08e937c625d85329bdf09342e04ded8fae0b3c3a4833e9b1f363c3444deb849a0d126f4c2cf067d1036038806b0819379e0858300881b110c2064de5889a13521c0c2a706860e026f1c01503f51b8e37e86e29bc3059403b4ddf8a9616fa3aac28d0dea1d541b94ddd806e02226edc1a501ba054a20ec5e90839376630685790be5375e18381128a77131c29ac53b0d5614d26eac6910389374e06b819d02e2054a6e8c1fd06ca373e0fe81ff05ae0bea373c5d90dcd373625785328303154c0c0458d8b0e16343284dcb872a0e4c3284dc986ca0be2390c4ef08290836390820c9b8f0b4c17c4dc580ae06ac0534dc38bb617126dec5450ad91dae213876a9b3b13cc35d4d878672065c0a74d8186fe0b6c1a547e185ca1f823f1c0770fc61ba2674c1af19d135fe25584531a5934ce2fc80a69a2f03540944317862e0c3c3284ce9855e33a2373c5450b8903ae03b80eb0df61b9a677c5d70b8933b6167833a99bf14a40db4cd599de07fa394c2af0c0909fe1c483e081230244394427b84fe1adc13d4cbf8b961e520bdc17b010d0e3e1c7838d0ca132ce157837e8fcf1b1c66b424582c609123f1c71903691c8e3ef87930a55024639180908fc3095c0fd43238cfe0c72122c0cd04890c6e18d864906451f6e3498d808a2b011c66f442b82021452122c293048908fe037823e87a310ac1e847d98d2635fa3eac06b1b391f4e32d8cec8f9b031c66a47c5831e36f23e0c6971b0d1efe3498d328f771a4c68b405f809a017a269c69509a5133e34a84ce8acb19542b2414f80da053a120c06f04810f3602983cc80ef01ac03b43f980e20fe21e5c05307950f3e02983ce841f0144107420d80a2083208ac04f0229045e02781168233013c08c4113809e044a03cc06b00f10bc632c82f088d7195c235446f8cae11ba236c65708d911a632b846887f701c41fd46bf8d261afa19dc6970675135634a84d489a31a5426847b18d2a32fa19fc697067d0cf634b833c88cf195c23346c18d261b02362c6930d89090e03782428f5f32cc42a45678caa159a2b0c6550ac1158e32a85628d17196c34547a98f9a1f023d2c7cd0f491df63e6877c8f371f343cd47958fb61f623acc7c50f511d0e3e287428df71f1437d47258fa61c923a8c7590ea11cfe3ac873e8e231d6438847938f2a1e4a3c3c7950f0d1dfe3ca877e8eeb1e543ba47698f2a1da2387c7950e1d1e763dd879c8f5b1f9c3df47a18fce1e823abc7570f611eae3ab87aa8f1b1d5c3c6476d8eae1db23c5c78b0f5d1d1e3c587468e3f1e2c38f47458f5a1d1238cc7ad0e31) (ReplayFast.packedGroup 6 0x3fa6275884e9fcf138c27288469de319f477849579fce255c27588309fcf138c272882a9c13348c0a58e0899ff33fc75d4fe58ba61e52753cea70f3d3f8e2268fe18896296a7efc1e903ce21fa7d9cfb310513f161ac8fc49f8713a47e1407d89ee01f27dccfb90d7d15662ac8cc89fbb17441cf8e2e9fb7039c1784f899f1228427ecc4db09c227ba7ebc44d1c5d3f561cf8e28943f136c27384e1143d3f4e05f80869fa30b6c1a58f9d02a93f3e19688b09b0313bc299434982aa36041a44fcd8a0a1afa6d3cda70c553f2e33e83209f9339143b78779060e122268dc6771a3532ae2828caa9f8f35c41fa4e2f8cae38ba7e2c35710413f0e270884e9f8319fc09184969f7f19ec1ee84929f7b19f43464ec7872e3b1a7ddced70b32189477b8d3694bf128c2538a5e9f7317ac3104fb79d4218827d9c35b11e1219e1ab890284cb1cc4132440f80ea1f7c3b4840e90bf2754272884890b7217c7d9885b09c6219a7d9c4e509d6285242fc4e709c213a442f4efd9dfa3eca7dac86b09d628627d9c9bf09d621227c2c9dd1f0a250a79ecf3d10513ec619688ae9f5f0ca44c24fad925a0cac4444fab865a229a7d4c4390c4d3e9e75a856c9f4b19ec2ca4fa385b639727d0c5051d5500f61f5803d07e53e7e052837e9b0305546c04f9d85b60ddc1a24f9b834e05527ccccf10ac53e5e15786269f2b14fc2b64f938cda14243ed4f919c8e14aa7c7c0a306fd1e4629687910d1137ee27983bf1bf53e361a889a29f170cb44564f89865a22e27c3c01904013e1619489749f070ecc7684f8186d6343a7bfc65b0d921aea7bec459004d3dee0918f1a9ef3039c72a4f2b8376029a6fbc4f70f921dc46fb4f259e4a3caa7bbc2230b05373627786cb1b9915966a285649eeb11b47b9c7750f3d0e661cc838b0ad93d1e0ee8f469ecb3d944a84f7188b6009a7b7c5a71d853db61d98eb89ed717b42d387be9ed303740aa4f67873a3ae27b2c35910ad3d8e33585ed0d7d3d861bb831e9ebf19d42ca4f5d86b221527adc8b5064e26027acc35910b128de2808505146d3d5e35586209eab11342674f5388b619427a8c6cb0c413d3e2848a609e9b1cec3c24f4b8d9614e27a4cf07028d37a61a88de899571b0c7238caa9e8f07442b74f458eea1f4475d4f43822212227a0c76f19723cda79fc049083d3cf6194883687830f0479dc1f70ae53ce61d983ee92cb194c32b89649e6f17b47404f35833a029a6b2c04f1ac93cce2f688329e63127c3474f2f8d261e543e48eba9e5b1f243444f2b927a0d544144f2982860fa409f4f27876a107a6f6c3510d2e37b2792c35106b220fa74cc4a118f1000e1468002841708a410540ed806a03b26bcc5a11af1160633585809b3302bc6cc4e979d323a5a6ecc4311bb135f62e58d7c9a4b0d546924ee98bba3ba2760c65f1d81072601581c89cff0a8473f4de1805e37826ebc19b1bad134e26c84d2881b17342064f238d9618aa216c5e10c5508fe149823e87f710b41fd43d180a60f423eac0290fa91f4e34887d29c2713b47094079805e01e2768c4f71da13ade2ee8eb69c870d947214e738b4239ca722c4e11c891f1602787c49e330b5478c4e0b8bb2382a258c6c90961331e1528cc69e430aa40534f1f8996335a6bec1e71af93c7625584729e3712dc24a4f1986ba0d1278bc5a503ca174c7264f15853e087a076c46301d93c4e0108015040109de14f80c104ed05ee05f817a9e23073c10e4f0f8b961582786c5450bb215ba736ce6d0b813c2e32783209b4300ec6d04f0985aa0d741a34f079a2e0522782c43f1e0706bc28b4f01808a043a77fc99706aa212277ec4db09d2139c42e4efb89da11d254dc6710cce19b454d4ef9818e14d277bc67d0a86165277ac0c5059128c6529839f14611b6e01486da9a5f123c697472b819e0584056872a9bbb02f46ee4ef383a207fa692c4df1a493bc6328838f1977153c01348338cc632ec35f481f89c2129c74746db81561b6c02f48118166017a395c18f0e56375a407c5db0aa20ffc2df41e3901e078c40f81e71045078e0f181e51065203e407881b03d22042777c2c10bc60b22776c97712f612844ba4eeb83560dfa774c24d04f935e62a08e730bda35e2773c5d10ac13b9627b81889dc713cc23c4ee182e6022276fc4db089a119a734ce690a611f8e05687e29dbb1174328427784ee0b0203cc165015a01e23c6c64b08f1142e285878d0e0d16062f685809db70d840aa4ed9831e06e2742ce850b012cc626d8b3080131d8c3b087030de2002408a4ed78a8615ba76ac64b0c8a1262666c661199916762a085608b33167432285989da7198c35f4ed18bd2021420f4eb383d2174c2b34cab89c214b2649c5df0ad9309e2e98eb2983b13643ed457f8896119a2bec05b00ae114c24c409f89961a3c265809f0cea335c363857d1001027e04f809b0a2d15f604f809d00b601642bb86050afa309460e8579184d15f62be8c910af6324a2bec57d0afe32aa72ac3671ca933361b28ccc9d9f09a41604d5d8a86166a2dec5bb0b7a165200fc019003e009465884769aa3152c2ca470d88261ba61c58400829f06446a840059a560862001c33904b600140a78003001e3662002c70d1aba1cb4374823f000a01da766c361199936661448d989d9702fc0b980869d93066c0658dd69d8f))) (q (q (ReplayFast.packedGroup 6 0x15240f7856ea23f112c84a4a6585be056a51cca65147229e288ec02702a22f5a827c2db1a4d40ae33f904e95372a6c815511b8a0a1c8a873c1f921cd3eae78481a11c693d567d589409dbf3b7c7aa511983f6445e0e78d26a22b3e2c4a3511385a63972888c5fb221a189a4d9c6950d2e26ca887c5f70b813d4e33d8f52985f1ab40c44bf797ee293c2718a1897ef13842738a26962b177c2b74347835e0d1a587c6ad0c452c1e5838c2f162a09745fe4b07960e09641308b0e960f2c1c12d8bf6a20f0294883510d853a0a8c2e0510b853a095286ec5450ade4374024856c9b3f02846cf51099a6a0a84160510781320b026f1c0211bc50e2e1c58026a20b032c08a4ced86a233b2881c3970801439632782faa0b3197475f865d21ca4162849c0952125259632c8964a1532a6c85450e786ca439a880c1231a4e388487fc2ab043543f62a285df1c1617140e890e09d7f0b4c75f508f92f214044bd4fe1a11e3f8452350c7a18e03dc1b0815101ca04cc0c150e7999e436c87350fb8cfa435432850f98712436a87bd0d3112543d62ef90e11c1543ce233844b21e32514877c32d115543b68148942a1d7312c6008259186d43a619080e10ca1439e07a82faa1cb19fc7a950e38ade193417c50e18b8a17ec12a50df81ea009a86ec5450b8a36a42b750db85ae0b640134d4d835e353286ac2dd21a942be02c809d215d436608d8140a1af32a463d86bd194d435616f8026a1a70db444f50d1855a086a867cc4118f60ce45dd417582e605d40a450cd93460db44c14a398a0a296a51bca371471432e7d889489f133e244a950c98cfe116c16f8650a18f13d4658802701ee11d2740c189030e06ec0ad4a7d823e0502362c6c51d0229f42808a86a18b021475250c382460c6a860c0fd060142fe327831c9bdb19646f64a43838214d251cca390a12290a85ec99706da25d285dc9f70a0227f256ecadd047608e41158acea173036406d8650931b198c4c64f2b837e3caa20ec4f708391f5657587d5164542de40390b58fde16ac40050b3835a0c6a858c32d11693ec67d889fca15f015c04d837d063542b62e68d8ea05719945364fad865240ac4a8432986523eb22c0c3570b0142ae22684db209942a63358a6aa14f025c04a837ea14b07a40f38886a147070429e4fb78cc61fa47db50a18d96424284fc2a106fd427633e8596a137131c70c509983ca33ca826d04d0fad425e26383f4a12b19b484386be931b19b4337898c9b1b19b4284844f1b1a1afa849c0990a353aa633c86c91d51424627881c11a81423e226844f148128ee2528a3a9d4703fc751508d89b227da845c67b0ca232ee2a68cba9fef3fdc0134e098a123822844c3ab08f1421e6c58488a10b18f4268507d81ce41f2841c44d1c131f243e3878319723824268508182220c6a5c1cb830f8d41fe24f907d873a11ea70bc4ab1c2d41ee1ce90149f5f3ebc4a950798bc21882693c67f1a4d41de22c8e5ca0eb19b422785091b1a343a800d001129141ce3c184d0a0e302047724e499c92343a7dec6c71f7941be31987b09cd3110c73444b58cee12d2836c4cb0d1d406e80d895294b314042828a58a0231404808506b8c8e1a3a834c6790d1d419e1d89014a0cb009422e50639dbe40da830cdcb07c13dce7b985669b3307346cc4497892e126421d8516a0bf0e74649505d855a001282dc0990a31416622c8ccea0af0acc454505588b20f541cd505385aa390a7dcc7e91f7141461598618a09f1164328504d8f02134276fc7850ee63b7a7dcc66d0a0a3ee2825c5051ec51ef63c987bc9c6b0d2c71a8346a0930acc45744b5896a1a3a823c6c70d15403e1d984149edf1e543f486be9cdf403c7378f6ea08b150c81e50398cf640e2821c3dd07e5410680c89dca07f150c2b8503d87ba3e9281dc5df1dad40e61ee859a943f287c50a5037889a1ec281ac183030e02fc0454a15942a138c26c8a12942b285426e8a42a06718cc71747278cba150c3934e95889a3a52818c3ad0ae53fe67fc8950a05f138426d8a78a05b0ca4815c983064e22da194c32d0652224a814c32d115114966508be70a4a329a813c2e10689409626c8a46a047151c2b64d1389ea03fc6898d73030d4086354856ca03f0f5c2cc4c738342060a5ebc2e1068d2f4e5e98c730a522f5a5e9c5230a422f4a171cbd518e2149463c42e185c20b8c013501d8cd2199c4bb4ead89c63ab23f2c36b0fc93c762298f1ca0370d5c4894d6b809e35aa80cc3b72029405e28284a51f223b4a80ac4f501fe404e260847aa02314144f0500f8bda169c30b500d876e3fca7b6c5e51ed9402e28284a5106513560a584d4897312e46705009899633827ebc6770d1d1f3e34a8fd68b0307a4679447f8a8239cc3cb879d19721e843e78f630b0211fc7b74e518cd617b42828e50a00f178c6fa50058bbe15d2801c357121940061ab89089fff0a7c3114ffd8e763fee31d82f09ff30d5c4884ff78cfa153c3284fd1807e03040434a658a1214045324f8f85b63f4406b834a92d302947c7482f905e20c426f8968905f1364272882e93df3fdc4e284dd13dd3fde26c84e31385213e42684d9109d363e3298d8e9fdf13b47f74ff589be13944f74fed9fda27f27f9c5df1d713fc633d86509fdf1b2c6f84fed89ca215a7f5c2db06ea0d127f3cfe7138a) (ReplayFast.packedGroup 6 0x47e686a8e208443164421e822107c20e561ca8ceea3ef0d5c1a888f6a3eb13dc20a42218bae164415685c50c9a076c11081271c4147ce1c28e5aa3e317dc31051ed887a47b28f7c65d0cc2073c10051eda2a6164401283e0a3d712844ee51e9890604628f3c0cb0de5474e03791d2a3cb00fc08751e3808e043a031c299045a018a757c11b02891d5e2fb875697e7358c004801107952b1e7578bf304762b1a757c233046a2b525b3cb671d5d33ee67d81a7068947860de8534a3bf13842728816a3bb22247ef88b0a223175c888472b977231d45ca8be30e562c828edc3b32395465e1d991969cd3138c7344531888614c2174c44b05d1476622584a308d1386625d8e189c6f0edc71b8e12a3af0edc78e51d589da12ec70e51d385261bca8e8c6490c9a1652834c4cb20d1473e3128eef0c4106de0b081b687a31d841e641158eca1bda067c195019e12141e887630e0604528e6c6b90d5a1adc1d9841f0aea364c21651178c8a192488b51cb8bca15b28e4c0f3023a12b40a2478d89e60ef43c68e109f3f472436685190cf23e7a8e4c6770d9935f641488551afa204a8e3c35f04d60a841a581a7014d3fd643584e110e921a627284e110d1213e7fa884e8dcf1514011824d1bde1b9c79dc43908010f0e2f383c31e754716126835f1dd2470e14180c10111470667b8e27008a46aa8dfc35b09ca1e528dec5330d6a18828ddc0e7024612dc0a151b988721ca2877d0ef13d546de0658116a36b196c3308fac9a8b35142b04f6983364412358c54115f914de0de850f0a6d1abe7b48e348d4f1ac435386af1c35332666486209c373c8c70d8e18a367070c29e51b18cfa0c928d7c5dd235b152c2e051ab849a094c0ff51a9a172009a8d3ce291e59469601f808ea3470b5c17c51a18bce07d476b4ef189e60ef42394cc9887e33221a3c1a9068d2e7686a8ef0833306540cc8b9c803b009400e801706c2409a8cfc453233b19fc09184989a03199c27e8d00a10f19b48438d0ea337112c33686c30a0a12848435139806e44e2701c4531c05466674e84ed0952011c2394d058afe112c6824fc58a963f128cbc5e50ae9465627a84788f6716842f6866b0f6545462fb8ddea17f191c85f4ba780de01b45d3506f839e0c4c15582188157120c8a8405f8156017a37bc19101721bda5f6d06f047208d41158beca0df41bc111822f182141be5ff822717e52a662808cb90f0241bc35f4a9189e611ea476c65709d21e52474c023025123864708a9911ca23b42d088ea91c32a4447488e30b4e2382474c5a30b5a23a2548c5ab0b6216cc5484a9995322a542d48a92953316942d78a98846300ac1185193886e1ba25a7c191169d08c6118805ea3230b4419e4af980de01b457c4b5b860a2d6a8c7c03b040207ec2f3856c99bf0c9c4a44bd38172337a171cbd305c546360eb82a50431462e21a839107c1462621984270a5545d62ec91748b0b168c2c25187855a087a8c2c123028d460e0828300a3030f6c6e2517fa1b6009c07882faa2fb0d7417f511785f21adc2b751138896128c7a284689f530b4c88b91009d1f195474786310c5e3e62748c105098211da6bdce911a1d35d633091128beb35e418285f48ecf13cc20f47578a96165a23fc5a708fd1cbe7d485f90b7d1bbe35c84748beb3cdc6bd8e72880f131c521440586aa1e521fdc04907150fe63c787e90a56183435f43359a16134214ac05717ae037401342439172254c1938984800f184405d8295084201b400386ef0ece1d5c6ba83f907f617cc2fa8243080a101c266866b06720cd43ed40078e5e1bdc0038240a2f734ac10e517983f6389c6815177839e0862732c3911cca152c1f046e3854a029a214c429070e0f2a0eec25503ba16fa03cc0790dc61f128bac5450b8145ce1db85e71d7145c62a58deea2df108c379516da2da027e3ff8807013e19dc3fe8505101545b63f9916b865a1fba228c0cb08a212228b4c5c1047a37a26f9c4f51be5459e0a68d9a9d4713d475140d381a6032c2345165859e0d4419e51638896121a8b0c3b719252d9e183830516cd33c66788ee6a1071404841515f80b2015c8aec64d0c8a0c8236ac6d50d11456e3b8857ea2b319f4892864d064937ae1af8deaa2af093478c4def8bba37ba8aac3b71d71454e2c890d0a21f08040ff90c186c6347a7accf5912a535e63358d789f8b175c887441d810a10727e1c3652181217e7e1885e9f673f147d943c18bd20f02708c5e51c213ba61af8ee89bc302b46f0440d89c61032890c5e72241389e1ae8e268eab1a4c4d946f3809e1bca20cc1910ea900260278008882f106435a8416a2a3063c882514f807634627f2c6551fc945362958e471a1d452e1ee84b707e52cb632a8b2ca29313743e1514786c61aea839c7c9029a41ca856c4bd1df53e562d390ac99930a8c73d42e98f861dcc2348e2f05d20e747ca8cc89ce339c475d51458a021eea8a1c5c1198e167a8a0c125064144fe08d83209f83048c7e0864f1c4144f6323864901c944ee2fd8624a27302f404551378a8e0ebc2b64003815e000a3e7c4db0f9d44d63268645063d44ce18e811f06f942a633190a8a263163c328512f889a11b2896c4fb0a6d44ae0d7837ca253359c09f512787124352892c67d0b35431e17090c6a247115c0ad50c789ea32c48638026a243)) (q (ReplayFast.packedGroup 6 0x130470e526987ee47d282fc4490c96417c233526795de0cfa298c4e30a61499610d8e890a9215ba931c50506da1f6a930c6650b46174c6c74ec59b1e1a2431a8ec484ff0fd413f83f29e3f1b1c78f4f4388923d0c905525f82060ee423b46178b9a185a92ec21503bd37f632b8dfca4b70e9c239525981fe05225c1cb830d11413626f814d20993f562738fd49beb17a46fa4e418cbe390292bc6cb09de14e292ac0e909d205a239ec5630e7a0bc27d7cfaf1421494e33d84988e6345fc0808d1e8327064c0c88e7084cf0d6c03a84eb0e62099a8dfc5d5237d49462a28d558766324a154c5c50b7e0aa43024cc9999218aa578c4f308e52bbe0378d5484c309845778af0a47b378c780511984a6077a178c2cf06a20bc2450c31f06420aac450505985a64162766c5db1d9943e62ec85749a63048c698921521aa44627fdc4fb1ec53a8668f8dc7020236ea655c4a119551ce62e981e90f321ce47fd856299df14fc3188ea10b812b2e650822b183d10260c08cee80f3102403c461fa47a2b2a30ec61f0c3a1aea842c64d05be0b7475a8c929d0b19c43bc87a11d09348e69187e90e961e0c842833c97f720841a9883e96db0d6c1aa88fe96bb016c87c426180e62bbc5ae826116d92b665fd823315b1023605f808c880b1a5c202524f84d200ec73b8e271b51399e0618e66a49b061401f8182a497011402081869efb036c7be52498a1a14d27fbc2d31aea3fda8e4c3d50cfe114c32f83b907ca43548e48d271a56009a8becdf903ea45f2923c0d702a9491606b819d02a9490e05f8089807e0222920c6cb1c6536e625b8db89d0713642808e8309a139b605282a3053a39b2386c5c5050610e4386523f94722a3a91ec22b158d2b2e563822904462b2a91dc02504aa0aa44075239894e363a91bc021002a07fa91acdf90ae148ce2ee824d06be0a0a30bc4430c2d48c62f086cb198539063658e409cf3041c73c522f8bae45447e2849b0b793d8608f82db1ec148b62fb91709a6717ec6995117a22e1a3a915c36321b60bfa914c5710aea193435b82fea44f0e7c7735225877e3b8a911c5db0bee41e4355841ea4430b4c08082fca43f18cc31784e91bf948761b38182a433048c259920f042a085c90d921908b20f7c24c521b85a6383c2598dc719ee0df429bc6ad0d7214da90cd2152425485e2a683df0b294856022803b0289484e01380f1221d48462b786b71b8d483e1698d26a41b0f746ae4edb99ee34d26e2cd351b8939e60f98bf297f3070c29d4b119db60d12585c4af09292a0621b8e7884b32fe458b8b0b04b22c4253ac60d0c22319a538c4fd14e1295e52b850514e929de53b8a591501299616d8a64a417191c327831ea40f01645e4520188a63bc2207c35b0baa103a132c35b0baa01d42758264a28f19848a34a9187622a428bec5e70ae538262278e08a26317641298eb51b7943162d888cea157128c225839f09ce119a817c6491c8540960d7851881eb005407a90349feb177412685c49d9f3fd427484e5149d39f60138cb10756465272fd02f204a293a702c6950cae42aa700c5e9218936b651c86be9a971934322831c99db0abc73e488b816e222a5fccbf9186609745ff4bf984c2096c5fc4c2f8d5630ba616c60508721712602c67d063d2fce16a917c9793073c10649d1894a129c4e84bbf9b7643041004bbd853a3b3a522d18d1a6e0a0a38fc71f0dbd2286695821a87a30e1c1e8488b851e1bc2006c0c51b590026211818f090600240068bf28013063c24180088f170a8468446ed8a3a1462246c58b0b2619421e5c58922610a660c9848c80c302cc030400980120f2a116c11102850006116829900011b4635a862a846302d411846c58e0e1d941e74485890a0f3a360c1b1022204fa1f0c43d07c117ce0d581288af7066c1a045278eda1c1a28fc059062219441c780e1196211721e6c387079912362128d4a872b0154376434180de0a4c378420d871e397a031c19b0da1002e3c585f2800315ec03180010016083212fc34106ce340a03dc36700f60622093c591087a049c1f0918b0729049e09381af0342411c12f84af0a69097e09381af0356068404a805907aa480418a830d06ee175c70086c50892192c246845b19de0fdc24d8e05004e073c522825f1b92371c0a386b906c60f94905425f89360fdc3aa836b0b2217ac4b28f8921961b040a381430fd20f9408787831da2133c8848907240e097c28f8bbd0a46301228fc5290a422efa12fc74b1116228412f87950a3e149c62e48a1979214a4616488b845e09644458ced1141291652280e70285291602c8027039e164418685eb241a37240a3836b07ca36f476887551f12432c36087e90f06133c4839207148a13848768a46948b1dc42348fe51489483602c8027039e051c0a183e5021e371c35c83632417021c20f4e05802e454a362c127035606bc90083151c091b0636086630d8947de8fb920711e138062298e00a41327ec25389d6a40f47dc1a9893ca40b25f41b6899ca40723d447b836d122548062c89186a3ff43345084cfba19a42f42538b5f92f60db44cd45858a821612110c9df13fe129c508412780b208841c8859123160ab410f812722a6005c8fc4af386be33ea577caef04ba09645794aef95de096c5af51fd93ba215c0748950a3f7240c48484a71221) (ReplayFast.packedGroup 6 0x1966324864d0b2d106e20d8d690829157e2af8a2d0baa249a2afc5d30ba22462281c5d30ba2240227fc6b90d5a1adc2638e1a89a310e437444b99de2192c70843238a8a4582110c4c11521004e00983230d5a088434589fc8443088435680131a45088600992050442277435c91d700264814502822113ba12e42e8871c89734814009822113ba1ae425c8a0b1c2e039c26885a5116d134625c80131416150412b8cd90abe1cf422fc1e7116d088635684d1093e38b422f855f00260c8c1b3836304ae336442b814d04421d3c81b87890e2239840d8892c8443004c12b8cd90abe0d9c42b814d08be0d8c8fe874d22ca0c8c1af90cd044113462af801306460d9c1b1825709a2481466c814d10ad134642786ad0d16113422f8cd910ae20148fe874d166245946f4876f0eee0a4c3c087110e7e134473082f109fe140c0d981cb15dd157e902855e8c7b1a5434b893e8abf0d8c00989508973004c1b1920509722542269c74b0f060cf431e87b089730c8c0098367240a3fb425c83630d6e0d3c12b865919b227dc4fe8697029a134c8fe89dd089a1d3c81b87850f0e1cec3b982f108da078476b87df0abe28123a7d0bb14211d363a6874f0ee61c3c3c38b311cc2148c81b44d38026481412b8cd9097227dc0a6832313fa0d9c7f686b7142220bc26985f7141e172c2e68a05139a12b490044d3a35e377c11e83f71bd2342c269482f84ae336434b8659069e37b43eb823d153217ac8d7471d9afe273225cc367002612e442b4669a4fe1f220b4c97d0ba225ca009c3230d060d8c35c801302d23eb230dc4430c3505a6255916d1d05004e3348013065a22a44178013065a0d9c0b4871d0d060d8c76087770e2220fc0d88fad125b12dc09181432322008422d80d91b72440241fc3671a4a204a417cf8b002519a619183630d06432a1c4c3b31b7905a61af92550025006e2298e17095a467c079838908e5004e191836306ce05a4009801b00aa015c66d813f028e12b4087416986c60d7c49e883f06460d8c1b3882f0e3a1ae41a784b71292251c0a686691d06250c760876f0eee1e04388903702d213ec0d88e0708b64642334c83f06c6251c0a6832312921a5c341871d0ca61adc1a7892d0cd20b445f28f85089a3b043b787810e921eb46f2833f0a7e3c761fb823d0b892f963418363107e251c0a6869706460d9c417865306be1ae41a78d7f23ae25044a585d10d4a1d445f28fae9d83129c5984e8388a6385c78e9245074e3b0407990d503b6349a41fc36306ce20a238ec32306ce0d8c8149287107e1c74414483f8d06432c25390ec8e3b1c740d891bb25091c769438363064640a441f8949128e250c0a6844d1d06254a0f5c71d03d54a161b19029250a24b2814c367205203a41968812a05340a4943c6b901ce385a41fc35f06ce1ae41b180e7107e24f40748e17132d4a161b1830306514a0e280857c9f2f0df41508f9686f71ae4356837aa3cb0f748cf4e7b9cf615b28ccc67f233146460918143230a00e4087512787ee17ac2df4ec1a33e449c76050cf930a0cac45c4fa78c06377a73dcdf903ee15d26a1d1211f4d348e34589f6866b13a40a6844d066a46422bec14d09be348a191c35f096614dc94183230af9126624d910309310c8e091867f00b2016c04e849906fa193c19146b391c2433a2bec5370d5a1ae425985330a7a14340e192830afa1acc091867f028a350c73d91998932447690582ab1e1539ee1ea812300ce1b8a6a1c1c3014d15f6091867f038612cc88e92810afa467c1c480a70dc743546a146b386be42bc1b383630d6646641be8d490556349c16f91e51e0209ea359c12306ce0d8c35991352186432437191e51e0239ec13d485990b220fa941c3630d5a12cc7168fac8a6f12cc29b400382c6000a42cd28310b1350e33f8d4323f14a0e1b68836a503114c71f527f8ee22cc25f2c93d0f8224b25e8c1231b7120c6270883097972f445e5860f17c92f4630a860d17a1256e2e5895aa4fb193416f8fa6917f22fc2e588c0a4f700ec09f5279823a3b528b6d16d0af9497e69a81c4a4ab0cb444f52058d5a1a2a7ead205140d3f3606f85f28f770db43dd410394722a0a079c0f30206009a5cec11b173906de0c681b69be313b46f84e658ba23f52730c35924a936e633d8db8890b0a2c730442f885e1212004c0b9001119963368fcc8b0b19942c247b38b961eca397c5d70e5d10d621a8e648007065c00152458982497a733c0551ccd490e14f821aa42f19ec90b5089807636ea390c4f32111017e2f08720805300a402f519f895a467a8ccc2a11acd1b8e02c86e295371a0c54d515182f2490a8a7c171248936f62ec8dbc95f3175c8a8406b80d62be288ec453233134fe0d28d3e9f2b19947ca510580aa453a31fc6570c7d43a61b0911ca1c30b7c8744f2f8bae4382790c6531e5d106605b84189d7f198475f4a9b8cc62a6a6a0c4ef1a813a5626d8e948a17142c8824db18b7e171421e8f20817f02fc6d84ee1817e3b8268cc0451a3106de05681b69cf70a7c73d5277843a086c18182870de51bd6027819b0de949d609183190a3d05de0d480d702ee0552785c6471e153eee2ef85fd07b63eea939c10901ee32ea807c4ef0bca403a6c0c6cb1b0149c6155821ea4df138c1cf84a7234d49b60828e16a4d7138481992389c3b)))) (q (q (ReplayFast.packedGroup 6 0x1c408a83cc822f001c01d8205022e46347889175235e36ea08bc007039e00ec019c0331d1a045a102c2ad22ee13441d9807881db001c744924f1f8a0a7c77a40c3807647bc02a8c89191a2d045c4813120de2f7c63680b90a5206440dc87150e361b943b680c3018a365c13a82571bc22c72061cbdf017203b418c8311039e31540618c9521a20f2c0708bc881db073c69b821918aa0ab464a80c3884e1844223406b800e0fa41f281cf00aa0444035918d1a6e086469c8f11149a0ab492980c319122d0464a8c55187631b406584270176066c18391d2818718942bb804f040a108c076822d09060f3c3b08279166e2cf40618b3e84f346dc7b48c7f189e18446708a6f06562352116cb471d9231ea076c4230e0e1c043b280ed09060f3a102cb43194231d465284831ed206de21886c480d7001c1f483e50076073c181806b168632846448483236e443c38383b30eca10a464b85bd09a245d2035c007039e00ec0358e8d21a2045e8ba910e81db013c6318c4118f6030e05d857a80d703b41f480550aee085c08b8423036e1c1c3b2806b085e0f3c2418be7194e030c54041b780661624181800707d200ec8f781cf00aa356488781b7236e120c0718bba836f038c597411780661624076800707d20f9401d91ef039e01545ef8c8d1682030c88783a90ad60ecc08b814f9e761712071c3a91d6a038c87d4117875219f408885bb24fa3ad487d8c87063e038c2108ce9176606646488481099a1484285406b884601aa019c67d000e0fa41f2803b1dee00cc2ca8dbb0d6a17a4325854d08ea0f12076c3e9000e06c41164007839e00ec09b8279051e044400382df01ae03b407880ef01b6080487f83b31bba1caa076c00701ae03240118117051e063c13c830307d20f940e7803b00aa044c380871701da32345d9852917a606dc0ae8b1d1ae202f4044842b07660802076c0c9031e02e406b82df0076073c21180db1d1a2e9c93b400780aa073c01d91ef000e03b2035c3cf079a120c64d400784f200ec8348055039e0fec08b828f031e04440278303026e0fa41f286490cfa0c546028e8d0436434405082870c4a3ad40138dbb04020e0c1d2825719b203f46ee8e3b0e5601ac1028007029e108c00486b30831001e5568c951876321c0038bb2840b081462a428f84f2045c1f483e5051e04b4149819106d600ec8f781cf00aa2e545c4887716ee108c05c8e890aee19f489a90b907f606e45c783d10e2d0a4e01d91ef039e01541528b8121fe0c54186820d01b7036c078872704010a3e13c811707ca00ec8f781cf00aa02dc14982a5172a2e245c0842300a643fc18a830d041a035c06d8b530e4e0f2c036818d1b762e7c12b828f05710a9601d91ef00aa0354188831917910a4e09683e517122e5408b828d032202dc13c83e9007647bc0e7805500a6108c14982a50cfa3a1a152c36b226a42e40764293854a04b45b8887700de353a13cc11707d20f940e78055231a34dc10c8d391e2204b45268287055a36e413c8b9f172a2e245c0887716ee2dc421380b90c22014c0c8806f19a109e63128293192a322462a827918d90a4e312814f040a04f42418ca9194209e618386111301081662f800918c5053e63a800918f5045e09b83e907ca073c02a8bdf17ce04b45ac8483022e34e47888a4d17b236e409ec30712ed045e1f4813717ce0f945ef812d16b2120c5f18423007647bc0e78055022e490c10d90d1179e46645f586250e6d045e18185770cfa0f3c3b18703022e0324076c20d1d6a0bd41004033806601e60e7803b177d00ce77b854307ca15b2008c079002204dc5f58c7f01da3254019812d173d00ce0c883070066320c1f48ca5195202e4294820523d100ce6d082e52112155401d838500d204ec07e8ca9010e47a459386ff0e0a1c04056875b0e8e1c5c1978ed9094e00cc1d140eda1120f946de401198fe04f45f581911b420b9484485551696053c1f283e7194a320c65480b9006a14a423181b90e2e1bec3ae80ed00220e8a0a7cc951b42389c6638c45169604f45f59089029e2c9c89c82791eda3c420a7c053052601bc0568165029e108c652413d9b420b948448e8b0262030c09b8c69173e04f45a58e27051a0c1c0cd8ca901963b2466386ff188a1be403780ed19060ecc1f28d73194a325459380b122dd01e66d09089039e34e487f8ef70a8601e45f5813707ca10d668f86b70ad901e669c8ab9061a42240e790ff1dee150c181906f173e368401d805519b641645a5917904f210d45938ca500f2327a66dc67d1dee150c6e5882e980b3a240968c0499b3073c01d805506be3c6481382010046151c2f38d42902308cc4084bef8a7a068c2994be588e2339a5d0c4e709463e525a7cff5087237ba5a6c4e31fd12c46349869713792bbe51f8a8b14de128452a4a998bba154c12585c0832f065c0ca818f03362e820cbca99031a065c5aa4a99969e2d321a6cb11069916f68c68e8d0cfa16f2514c5510aa603ca49fc65f1b39248e1848bee90ef2e642948b948a4b435c5918525124621dc03a8a2892331484292483f86122e02417c055007246a20bfc0ef02fd1ec67138d1f06f11dde7da84e909ce218a3a7c37905c238d2075c0cd02c603aa13ccd1f1cae09e46b8474d8ca20bec06d820c8e7b01bc14486f08e3b179c73d91211d69) (q (ReplayFast.packedGroup 6 0xd340ad4007802208b40048111000e073c0358f111d1a43fc8689135231e0bd488083eb2316171a143c6670cc627b213cc5af116d01ae01d8011039e001c03580f1045a015401383d707d508b609d8010840b0d7c1a2401180223c4401d81cf221e43fc0048111000e0812112c6ff0eb60e820dac9eb142214244fb419d8caa195c52840b1816202e457f413d8bc63c8a08ac4bb09da11ea071c385036d037e4bb89eb065622aa008c007039e00ec02a806b00220b4c10c82ad0369002600381cf00760154004812d01c601ac00880df05a60bcc10c917f01420ab490b812881c704b40e7803b00aa3c4408d910f1bf20672004c007039e045409e92431e223a3410d90ff21a2002483480a1044a04ec89a918f1a4238ec1168b9b173e038c5bc422d845a2e045b88b530672267c4d085ed134908b66de88e0844b04f478881cf21fe001c01d910f040b44d40cec435231d04f600381cf00760154035819d027a04dc00881b5a3a20f5c86d413d800e04f40da83ea836f014c2188d6e836b073c01d813d23de164c2c583d7105e050a0cec13d000e16441f5413d839e001c035803b07ce04ec00882d30339045600381cf007604541f3813b027a01ac7f98011221e06768e8818f855a086209ec1cf2486434431241178cfa037208ac007039e00ec02a83eb22a618947448d3700d63fcc1eb921281d703cc23b40dd85a60c7a067c9e309462752065c0630e61030e6dc84591ee102ee26f89d281570d544b88db5113d01e64be8a05065622c2038c813106e0cac42b406f805e03aa035c03b0402150c8c74063872e35d2008c19905f61adc75c400b8bd23372004c1cf21fe3a3401d8f1919b207ea003c1cf000e0024788906921a2490c3128e8d22ea2382004c00900220154034813d0cfa00ec1f2800b075243540318079063d018e02a803b039e002400883a921aa3ad409e83e901b6050a019c4a3094e233a008c05500760f94004800b0b1219f48f781cf1b760804887836305ea1d32005c67d039e3bdc2ca8dbb040215341b1873080130f9401d81cf00aa0864156800b07f632ec7af8008801700ec0378dbb039e01c2004c3e5039e086415691d100de002c8c68d39007636ec100813d07d2015452692531a6e15dc00380090022009c1c18032802304f4078801101c900ce69b8d39039e00ec100918d1b76336410c82ad0c4a0294050813d000e0fa41f2806301fa054c0ce8519017a2f2c019806b18ba31645d480cf18a101ae061811680c734dc69c81cf04320ab43128287231a04f400383e907ca02f45e5803300c62cec3078b4480c702ac06580c300d5002601d862507ca0fa402a8a4d24a60a1c05280a10aee01c401383a70011002e01d8137033100260048063001501c601d820106c60154011917e80df0f940e7805504320ab42b48eb501ba1652031c19d15dd002e0058be917c22f545e68bdd16ae109c03883cd0176014c031400b836a109c0058b8d16fa2e1c03883cd00a60452005c4270172013c0c7806f18a630e4005822480df063c02780b900de312c6378c3707a21cf2037c04f00de081461e406f831e013c05c806f06820a6437b87610eda0f3422386ed193106d605c8c7d1736310c6478c9d0322013c03784231b6d00265e586150c1a002463240dd827a06d407880dc836b004489e40098c2a18345bc800918ad04f61f281cf00760154096813d231a086478882ad23a245d40cc419d8a3614ea0ccc1cf1b7608041b182fa83170cac4c0413da21e046c75a411798e2038e11c8687116d01e63008cec8023073c02a803b00f208042b4801123de037407180ed8436434475b40dd87d23c446708fac80f300441f281cf00760d8c0fa910f00f100460e78055211236841d4801107d203740a187311a4206741ae815681bb073c02a90891b4200ec1d490db231a086469c8f190142390c0ab40cd9126227c1b688b881572dcc62d8c5118c202ac24181b6818702f43078b971946322c241813c817b280c50785b1116901ae5bd8c4918d631dc61a8c71031e02dc218806f0906358a019cb8516de2dcc5bd8b9700a6396c037819108621d84445401187ca073c01d80550179001e1f281cf00760154003806b00222e540198bb9017b037475a8dbb04020d8c68f807985f6086478882ad23a100ce01d813117c641bc63a8191168647bc0e7815f00662c8405e80790e121c4c0da80b718be09d46cb407982be03346c38c3f1d1a46342a592748067057c06680ad005e351c3f087e28023001c00882ad22ee01e400882ad22ee073c86885890aee163c076811707ca0fa4003806b0186108c01d91ef00aa0ecc0198eb52192038c28f8b2b171e2ddc5a983cd01761d7c372818b15ee09bc89c418b805e058c7354033875200441569177039e43442c480ed022e0f941f4800700d6030c01d91ef00aa3ad401980e121f500ce75a90d10b1215dc2118053171e2ddc5b890c901c601c41e680bb05122d4c3b086f10316066421f851a8023001c01d81cf006603b408b83e507d2001c03581cf007601548c682191a723c445268097014202948e88ce1045a1adc35686b91f5a389c721836321120044043841b0ad23e9413c813116ee2dc45c08af704b6480a13cc4750c4a14f428b852515de32b453a8919247d08b61f48ce107ca474417d8fac840b) (ReplayFast.packedGroup 6 0xb025bcc69309c2141432987d70fbe1f6c7558cb90ef21dd40c88b790cc92dee1ce857e88b71b2c263845a96f34764225857f08a2121c244811319f247ca246c3d708ba12325b9c49f14fa1b2c22dc45b0bfa46f257fcaf71656116c3418f8901861a0c86590ed15fe2d8253eca7d16e216c451dca3b14912dc646284a5118d2d2e08f831a965f28dc7694a7d94be128c25390c488b71b2c2638bf9237a478459740c38cfa0f7409184b70a1a3dec6dc8ed508b62d2c8928f051b0a085471181a30186019c53e83f101f6478a5b7d0b91a3d2c3e35b8b0e86eb0dd41bb80a694d3198c5344b61915616c44f24b5b911216c44a54a698cce29a42d888d696b30b4c33e831d064244940d5854f0a9a0df41ae873095fb043457e43ab89e60efc23a8473075603ca1dfc4f308aa164407983bf08f52d5e2a78b568ec713d4325876308e92d5e325854d01e611d25a9c6cb0132473a491c27d12460a025a5c64b091e16525a2cdff0e612d0e325858b09392d063659078967f06f40a346d18d963be4368853296771b2c2f0853d9b021d8429e4b378d6a1aac3114b2f8bfe029a595c5fd07b61662382c0ff0e091d9e2f083b10ecd20c62748830964f03ec3194b2187ba19fc09184b71b723dec76a920b1e0a165257bcaf70b5a1a0c05e4b1d8382496258dc0d702b1024e274809295ff112c28284a50cfa2bfc3268d4b06420dac088919a95ff198c33e91250b2e0f1c2f584871b163b4a049c44b012514360918db907ba192c7bd91250a1e143410b80a700d2452a133c5d504cd2bf607c802695ef280c2d988b089170f1c088848a95df424c5fc4ab985be44fa1c3c5cd074106de1c381b687f3141432983f88c27141488f46098b9a39a21fcc3f90f2a184c304901690e721a42748872955b0d8c16990c108560be2540c71b1fe129d635a84728e2711643894a6f85aa39e470681510af5134e1aa836d228a14040a684d30fd1299607882fc895312a49404a4d86aa4a0a29ec6cb09de14f2514c501183926960af87c09343053426f87d70e921f022c7c4ef0b1d135627b84d48c0713c40e081831a7e050a300c6010c06029a491c0410401246632a8afc91ab0d946f3488b800e04fa43bc20d05f920fe0828e14905f0d8c8c182fb03e607b432787210de1202e04b8cd28e0b37ec382480789b23402400c367010a3a02290c3670a410a0e13e82830fff030416447fd8092373a3fdc1a718e51fde27a84bd2145032e0aa9247246e2fca02ac055019503ae02a80ea8187015406147f380aa28a200dc05500351fbe02a8d1881e70154079471d80aa1c7227fc05509fd1b8e02a86e28fc701545ce474f80aa1d3a3f0c0551b611ef602a8d428edb015493e476580aa34c23b1c05524e51cc602a87308ec30154664440980aa10223afc05523911d7602a91308eb7015491a474d80aa42123a3c05524311cf602a922a8e6f01548be472b80aa484a38dc0551ef91c5602a8cba8e270154845470980aa3fda383c0551a65083602a820c87f701541fd470580aa39f2381c05523f11bfe02a91c68df7015487d46f980aa37e237bc055204d1a9e02a86a68de301548bf46ed80aa43a2375c0551e551b9602a90c6871701541c546c580aa439a359c05520b11a3602a90da8c67015486a42e180aa0b8230ac05517ad184602a8eb48c1f015473f460d80aa36ca2e3c05519d116f602a8cea88570154215459380aa333a053c055014d009e02a80268b23015465843838cc20e0a2c7c5e9228d15ee0c08dee8127024c2ab855d0c7d15662d686a3073e14a431886331d4e3c3a04ec4e7073e027431886331d4e3b9a294ce651e5913561b38085083a061c1fb84d48a4b152c8a145218bd20214141451f85a6145e1b182f88a17008483244cd811e010c02090f8858f443406082c6890b19440c0c0550301111e3de8616886b177435d425d8bc2337211fc695199501de1d58af0806300c412e81cb00ee1bac11f40918122121215ec055020e437a14ec055010a027c15e82bf09ee39540c38f3507fa3802063c0c7053a0b22217c215213910a64918b5b16c1059e0b38d8e884318bc31b86d48833112c6fe440b83ea179c87143e78f02459a19ac35506690f462ee85c0879f33142ce43cd8c9e3bea1d0c6952291027e1b380850bd20a1204ec5d124dd026e27483a08127156471740598ba21504678405782160d94872919480ab015c04e809300b201543f782c915b9016e8d582d50409015e02b880100b2016c2fb859880af026c3fb915f00b2015c04e809300aa1fbc30f8add177a3bbc2e0409b879a027a02bc09f00b2015c04d836b06361fdc1e6c32b0fdd0f2e183830516d1026e04d87f707960f3c1e687f2879f457c02b80591e1617ac04f8ebf0ffa202c85787bf06ba175c25284a30ffe39043fd43cda2d6027a1e5c577216a027a04dc577013e1a0c85b8303013a026c1bf805900ae0e8e41f8c18813f201c36384c9013e1a321d0c4a30afd0e162a085a10ac10e0e1ae9230868313b470c431986a60d5441343158c9a1924327859b20ba4742188c3e50b350c361db84bf1a0e1aa43558e3885e719e469442b98c8a191c25f8cfc854b15240e7856e853312cc8f04293a0223e22147c4ed08b908b66de91aa80db2c6c642840b190101ae0368d6a802310dc881400994ca))) (q (q (ReplayFast.packedGroup 6 0x19742a290c88c273c3401e458980a60c6a2bcc27f07e602642c440539d1a43442e04043807a010c02985df1a4215e40fc81f10186324c1d486110de2046c078835d0dc115e62b79221018515de30886f90ad9014e2bb803d2032010c01e8b2b0c26014a18bc5f90dd1014e6de839d062e1cd454d86831f1243b486590f1089614142bf8d050ede1dc40298cb90ef21e3c3618665091214ac296829b231215e46ec819b0172200c74d4317862e1b0427084e30b5622ea462c67f0cba15146de90c90f7a19441dd90dd1b521eae88184390b810c5e3d5831709ce16ac51247a7824a22823acc21b21a23ffa2bbc03d0bbe15dc1db84c114f915de02185770c261cd639a87a7094a1eaa39ac4a7094629842d588ce8c27010c462803c8aef010c01e85770c2623143ac899f0ad22d3c0518099038a441c91e86251e5217ac39a499f8bbe15b42a380c300ce07dc1f7910707c218923acc043007a15dc30988c5014602941be899f1926274438e811b0eb1274688385f90c49267e2a4821b1a9523163a685df133d184e01e80430bbe15d42b783bb018515de309803d0aee1c7408d80151656010c3a685df133e030c58a86e70eb300f489086e101ce03b418d836b0d063e2487690cb0d3a43c2370cf2915ee202c3704613807a15dc38e811b0086177c50b856c8aef00f4021874d0bbe267c54d85770776030c58a81fb1b520a948ba85eb0eb2184c87647ab949616ac46347a7947a16ac4624377823e0ddc18d46138c26044418d836b06ea01a43c5c6831f12432c2c590f08eb300f42ef80430e9a267c2bb83bb01862c5491e8da922ea17ec2f581fb054a1b8439ac11121da184e3418f892196184c87846e19e5216d66b3831a8aef010c01e85df0e9a267c32e856d200a192c32285471bc6418488283ee8187285c08d86f8808700f42a185b50bbe3ae41d4903b0cfa010c2c980f11c4e046c7948d6701b9010e01e85430b6a177c75c867d20760adc7dd80c300861bac2ff87bd0aed17fe07790d88b6b19f42ff82170b2d15de01e85df1d720eec81d8da91f890ade1f280071ab9033e4e880ce808700f42ef874d0cfa19742a180430f7a030c81d828982360c84003820fa1720512021c03d0186403481d85df1d720eec7dd85430cfa2cac3a686070aaa010c0fd8da9247a071c152842f1aba17fc1f28145023e029c054867d0aee0c0c18e81490f162b742da87a70eb21eac6ab87350dc2083c0328acd157a2b3c144825b056d030e01e900d0186177c75c85430cfa2cac3a6865d093e0f8c6ae82150c22046c85c8683143e0c7c7948b3786d606c47c486830cc6432c8088e48965735542a386450c960ecc8cb865d16560fd40038ab922092cae6aa91971eda177c50b84b71aaa15242a38f6d0766046c09a802715ff3ce4020918b082d2bde10d8007101604fa53ed1370ada192c2a480ea942f19343228a1694d303c42c94a1786420c7c15290fe933f44041528d268fc7026405181c48fc3010c89c83f487e3001c1f846c189c2138c50b45fd921a0d4c4cf458b8896141427090870d3a162c72445958d3a466c655858b81ce1b022c4d18b0fc100f601e845b88b628042d588b08b0f2fec1aa835b11ed1576012801903fd116e2d185b1116507760ee85c2864b44d42ca431789c2139c45e426b812a416a0a0c5d723e100f633e8af704d6197c01e82d3020a13048608e151a1a347c91b86b916ae11d423d820d240e10bc595831d1e1617fc6e2404ba3da0fba01ecaf704d600f42fb84c10cfa0c9402580950c4a3bbc31086ab16ae0c5c2178586809719f4312804b09820c94312865f0cfa2cac2cb860f072a192c2a7854d07ea49143f180f302810c9633e82170542165c59b8b56807b09ac26091e5064a162c08f855d007a0fac8ac83a7042a162422d458b95ee09ac8f283250bfa17fc260865f014e01a41f983f507ae47b42ae83b9217e1f8a2aec3d723da46c432792450c650c9613584c10cfa2bdc1928217042a157404a86251dde18843558b57062e161e2ca83d708b51576192867d0c4a012e6a88215042e0f5c1ed858b01e618346d7839508b607f41dc804a864b19f42cb86590c960c94922811b0e29116e32f85910df50c5e1dc83f5007211ea135caf701860c5c135855d035e116c2ae81af0a360f6c57f8b2a8abb0b4c33e80dd063a06b42ae851b0bfa2bfa22dc5fd0a3509ae57b85f715ee030c22d8217062e09ac5a9851084d72bdc0618a6908b6085410b83170cfa1a0c181851b012a068c0d48dff0c4a367c7778f510c4229f4355858716b63e245b0826b2195161e90e924d01de1c546af802688b70c5c22d81af15ee2cac061851a88b72bdc5958317018642cc28d431788b60c5c57b80c30aba17dc57f431795ee116c1698661018619f418e832115722d142ff8b5907ae161c22e831696f3222c70a4b73800e0fba5a2c67d0b2e37fc2a7854d0e612bfe10a867d0b2a15345a2455d842a0f5c8f68b4488b72bdc0618b7314d219f4341830308b6432c7c48b6115fe2d6c135d0ed09c214142a58fc50bee18942ca83c71a0a0e741cf855d1eaa2de4911826b1f652d6e7e78b5a95ff2bdc87680c316c22bfc5b98a6917012e1e8ad87e897032bdc22d8683219613847c48505042e19f42eb854b0bee48bc3128595078e34141ce807d1da2) (ReplayFast.packedGroup 6 0x257e2f284c71eda0ecc8078cdd231635c41f6495d92ce2574252895e8e43136c42645a7a3160fb21dec3bd0b4e1c845308ee2803f041426083b708ee007c5308afc977306a46b647f78d5a1fda085c05702152d0e34682f8963b027c063852080af015c1d786c481ef042407b86f88ff705443fd874e91ab34e48c68f18821723540858057009237423c6cfdf23ba079447845a79c22169c3c64807897a2c7239cc64516850276253809c853b0d9c14e454f86ae1ce2287c4a5100d10be2a7842e870b172c1c242998a1e0a625d9c38d17c9204601588109177151c45d419d8ca60672187c30f1f991c8622a8720975313846fb4ba78d2e41323a3c4a724d51c3638685c08cf719ec3a3472b8e5608025cfc6931af5103e275840e8c5b18b490f4b9d89c248e2384c6610e1103d61b280f4835f06bc7cf4b978bba47125cac2d322012e3e2ec90dc8d8b1b140834b8d8d96401a5c4c83706b623d25c0c90506b6212a5bcc97106aa20da5b9c90306b621225b8c84706b624024cac99506aa211a5b7c3a519b92d8685e89de885b10b44ed4b5b996e38d25acc59121592bf623d86b90601267622a8afc92d722241ab887e90cf400c4a6476390ce250a188cdf3202a1d8c323831091f703fc27a921c90831a8c1a790829047208c420835b11f5208e1a98355104525864ce835510a1063e463818f208916ae4b584e112c103e61db91d51c2616ac07c84550b252d4e35486ad04f90b2e0828e9c84eb09d41654955889e1424826482d9e9206ac0a343158cc20c520c5c18b11690c5618a83d70d1920ae4aa882d09ce20aa4aac4e909d625525a6c0e923b1259e25384a312cd0d664a6835910a52d162558e1e8c1b0b5430646598c9e19240028658966f0ee4022847a9657164426084750982496c0794a5d9662476452e43c587e60fd41eb83c4961706f429d4af784d23c62306c60d04d22bca566c71d06c62b32567c9ed0946277a566c1f514fa03c417f4abd8c860c5252fc121068e3c6a448c839112128ee52f8a3a950307c42bb80230d89295e52b85011e9d29f632682d705b228f63088c9291fb42ac4f34843947a2142412c843104a0d5447e484386b60d4c4214a75941a204a50dc10b06ca015c17d898987720e9c346410786ca372418081070d190af61b2868d057a0bea436c97106a623d23c5c78b09ca13ac4c44865943621b42738864943713a42758a1a917b20dc2748974902b2d3445e84e5102929260ab8aec90730cac44f478b9072138c41e47358f1613a439a48c78cf64832439c9c709d62142434c86910e6292240cc81923be231a205c363081515e60f0857894c3115c2c9493f8bd224fa525c9cb09d6215251fc6ef05f528f61ad890a944b1a0c03c4a1f8c6e119a40cc4e909c22062506c35b10fd282638a8a8093a31c542cb48c5a272062245dc3ad2395135e74684d681c3038418f4831808201140c448179026227c0a688ac900720c441684e512bd1ef632688a08c27048c58543f989ca0fe22bcc5710aea192c2a385490d6a03cc23c4533a42203c437c446f93961754487442d894627a206ac5d922a9010e2c88802807b010c01e846f0af100f601e85d901a90a2609c853281ab0a2401e8543242207e40f8867d01aa15b42638577056e03c47574289851216cc021894f065a0a2602185790c2600f4144856b1b790a2630980d5098e00f475c83a9009218cc2a1867d0cba10b414487bc885b3ae41d480491eda07ec216840121b91e2e45d84eb102d1cd627388148d0b04b478540d58086035423786848d8315c42ba864b14e91a1602180d50af315e445a45ab8ae248a42d3c5470a922bf22c6c5e70f7915e62d388b2818707dc061856c89af086c14f827c88df16cc2d58a0881ab00f406a843d876e36f206ac043007a10f426b846f0cfa035415b8f0c89af28fc2d9803380662dc206ac03d08de0ea433e80d51e1a135c29ccab90b25135e01e85430cfa03542cb846f07760ea4319865d1aba163421e90bf06d61a143c590ec81ab00f410a80d5234219f401e85430cba11bc1dd83a9004e42e437d8f6d143e046c21e86831e522cdc90540d58cfa00f42a1865d08de0eec1d48215004e046c85c861303f6035408b81a116f111be6de803c887b150c33e83dd1aba085421e86c10c2110f65b98570885b150c33e82a5085e10f46ae40d58b2607c46908731023603c41ae80dd24be04fa021c03d01aa1c740118aad008600f42ef8f5101aa1c74011846f0d820f8426383eb073a046c79186cb1b4e49942168e370d061a1c7c490ed06363d541b584e70e6911be01e804301aa1c743a6867d2076150c01e865d098e0a2206ac03d0bbe27440218f511e461b2c6d382c10a8a03146cf8f0d118a1acc2bc849f1b7a07c40fc8577073a3554883853909ae1ba4797803d0bbe010c79186cb1b4e499471b8a0d1c4e039c06a831b06d63edc3b8846f115216ac4ec45398bbe1b2c6d382c11a12424c29c4a0d941a16ac45c49d1807a177c0218f230d96369c16080c51a12231432e8eb90cfa40ec2a183a90b26274484985390d722dba4e8c4af2085231601e85df00861b2c6d38f230e9a0b046cf80c5133e15147868d55118a131c2bc499f8d960502401c0f321591cd67db877121e51b860de813e885b1b2c32e842d09de3c3413992408d83)) (q (ReplayFast.packedGroup 6 0x6743bb80b101ce0e7462b49b190fa28d449589b100ea2c12589d1ff06f2469481d82c318ea2c4c4e6807100ea244252dc47105fa043477e80e714b6433c3498c6f123a0be2637c5870ca624543e1877301be47642854a5b8bb23b5a51ec5f71f8a2be48c6849b0b3126c654b892b03ca23ba48ec6ad0281142e454832b12e90b4646681e51239043608682fd0d02198423882d10202060428542d185fa23841618915020202ec51e8c6f05a111c608282fc821b0bf4340866114b6198408686f905f21adc23885728a17194422e850b1d8e26c2646c9011d0201045dd470d84961c3263acc75116d296e2ec854514b5322e0fc88849707199c5c14c899ae235848c24c879c2a14ce910853298ff15746738c7e990b01248094c838d5a0bea640c2b317f931fe3308cd490f716bc43d4c558bbe3c8a313c6b70c4d2fce62a8bf298eb31d45074c6987fa029a52ac0f10202009a1f0d18b07c129461f981370a75170e579815487c30f842e1499585aa0d741a589950195240692590348ce7232c52885af14a90b460ce8b111136228c46188cb11b2239416888ea84eb010413a42d18a82113433982d118fd11be480846e917f31a445f88e298ff0e7c6a24c7788a63a4263ac2b3122131ce2e685cb138d31be32988a91166227c40988a70eaa22c41aa8058917f173445f49bb84f2283a4dbc8a3137616bc4db44dd98de21c426e886298df13ac26f8a228f171e2c195881498db07945154c6b843a3c448d14059873e016228bc1f50a2d262632789891d2131a62e888be98c3053446c48c1a3160faa442c1f111f10a962ec82a50439220644088850baa230251ec2f90d6e2fb48c6918717c124062e785cd120123e637c8a3c8e3f1a5434b88f88a6348dc38f4447888e14c2440c5cf0b9a220262fc6271b2639dc20f804917c1293e527839f144d31768b389f698b7215c1aa89a298b321ec2728a8a98a709346224a5b98a615ca523ca5b1c8a29e2520ca41148e459c5274c5796221f0c3b989dd1fc611b2620ca2b0a82282a602cd5b1ace0612360c3b70d8118de0528c048c6b18d431b4a6b94ce29447228a84935b29ac52984a1150d18de34a86970c6e245c4d38c41135931565cb803f246511c6238865098a70e3c76e4b738e0e17025b8cb731cca2dc24f6c18113da009a5a5d0930a36171c5a5428985123d2a377c6ef1a3d2e065b984a3170126ce00381448b4f3c844d945838a82160a154c43f055110562d3841492cf259c3e44a0398a6173c2e98a0298a7243c2e5890a96bf174435249ff96be27fa628c5f70a9640f2624c6930d2a2a0a573cae7122131161a58995248d31061cf8f75244d1cf61cf873d244d05de1a381771c6930fe2738fdc987b25544fb4c1d810a0e940054929925232d259ccc4708c62ce251cc34506fe26561a281a7069524a677f899512c1249e51c89290b96249a43bcc1d12211b66330887683d707ac36c4c3b898e1ae435691b2987314fc5154c358a963e9c73a85c497772eec7404bc396aa0c245e14c1d86a6268a5ddc08b012a056a24ac3d509292db6817868e95132a245198a9493db48ec411497793da25dc1b6899894e71a4c7b74a5794ae29ca538c38f07d9297e34a89f887a70f5452f439187220f4c1544a338b961744519427da38609f24e5c5cb0ba2272a390ca71148e137c43540bb8e4202ea1e6c4bd020a0f3223ac4c308ea1ebe3558d068ab31ebc4218b710ab22dca5aec5ed14152d1e2ed8cdc95cf0d6c42b4abf8ba6172c4874a898b9a172c51649958ab226521e6c3cd05f529fe2e28fa704a929b616a868d24762492515c6551f3126c62eb8f2f0b7d249632688230d19245e34a86971361209612a8be28b371a246c787c90f32166a1edc0a707b60fca411c3ff1b85166e4118e7310490fc61eb838f07e2166a39cc7390e25245648b85cf0b9a172c48a4917922e24942ea8a2a922f17442e9891694af295c53f84fd14d929ce52b8a889473173c2e98a94820728e491f810309fa29ca18ccc21044e318a15ec5db17c5041e08381ed03e60af2058c31916da2112023c04716b900c65618ae115ce2afc56b8ac9158a02c40b080308007318c5dd8c4118f62d1c0018b228e273d4c3898026980b1ba415445258bee14925fdc1e504cd2fae284823e97cb1444653471f9de62f820e4c71f03912f8e61685c097c306042e04a8d951a089c1148ada951b2b4c11b8c0c94ef29dc184830516f929de7278c1492ab0d544aa4a639ac22c1a023c04700920c0252cca5914c529c627484db10e1298e5318a8d0a1229da52cca5914e229da50aca1513ad2f7e2768e3f0d963fbc1f58bef1a5d285625189e4908f28544e184df108d02ee05d88488df7397438a86fa8c5b18b46c74bdd8cce12946c74bd992e613ac41b498f85f20bf435b86ad020233740bd8d40907b20f426f898e85ff0d8c17f4bd7894e25ea1dec10507792f4e0828220905f041441745618ac21cf631c846c8e6f128c29443c188962ea217fc1f505fe04040788737075a2d0a17fc1f50bd20bfc1e0864d20610f060fa82ff0e7a19341e0472189d21c825e5c4f324d901ee0df807a979312b42298af0977f0cac4534afd902e1f02530c07119ee02aa50ac4eb09ba21324e2cf5d129d259e6c78a150ca61e545ce84e713891fee37687fb004d) (ReplayFast.packedGroup 6 0x62a2c2c5d10d060ca400c81e10c5a07b41b181f300e2433c37883cd09d61a4c2a8850b073e33cc2c280aa8c5b1a0c19485d10032078403890cf09d61a4c3098e8f19e6127c1ce839f0a1613b4082847a8c271a0c0388b890656283225dc4bb17bd161616a824d1c1a293c579802302a9126e71391c105aa3112229d1c113290f661ce8b4480333c3400c89c708a63c3400c83d919ee2582229cf0d00320f6424d845310e6289428fca07007a3c8441f8a148937126c1ec85d500323c3428f890a8abf1e0c8b389f089373c3400c8a2488a70f6422980191e1a1a0c41f807888a70f6400c8f0d08a625845f9884288a73c3400c868307b2281c34989d710a221cc03c8dc71c2a00f41b180e705ce242c90485d50c590f66786801901273f3c4a5405980260da200cc059069e00646e3809285a3199c39b409380b23c947d980930031016600c82d1107e3bf4168801900b220fc70a80e7007a0f644e089cf222626fa1ecc2d10032371c1b186b719ee388c9078123096e0aac663912b1ef6338c24d85c4879f0f3c76142d180b23d52103c6691d75016602c8fe700b2006401e83d91b8e385441f8363234a081c06785d10abe3c841688e8e840f38540738dc706c620fc67b85d1007a3c343298e23241e442410382ab198e44ac31a87950f861e8c3b98f7b1c0e0f1c1ee84490b0a070c12c891a87b30f6402c85d1003200f4341869308a6184c7d88bdd21e1184e4a48bdd1289114e32985d10d261e543d18019007a3c8424f81230c26114c8cf8e03078e13ec3ec836b2186081c2c28e9f1361184e34980590ba2006401e90ed073e1d1a02cc84700320164309883f07b1184e02c80190ba200f41ec82e713be2b3c2af43d98d063e2202cc01900b220fc77e80590032371c1b186b719ee38541698661244203c41ec854b0df60a44013839714fd0f6600c805905ce00f46e3836302d31a4c2e886530f861e6c0b4890311523c5c4ec42e79c46486c155920e83870e7c2364059908e070c00c8059012600f417389b1133e18ea173c5d11e42127c34986530d620e745ef863a8387006402c82db0ba200f477e8f211056383c1b587d9125a13ec0e183d90c25016642380590d26174400c865305ce4794878873b065a204c44f895511591cee3498829127a25544a3463b8d26174432987c30f361cec39e832d0c7621fa39ec82911e2253c411888885cf174400c803d1e42127c3318653136212a434987c30f361f5c27685410d6239341ce847308921eb41738829127a251c4aa894489531d7c25440598ba2006401e8efd1e421a4c329882b21da048c02c89b11b720f7488e920b2256184a0b4c6930ba2194c3e1877300b223f2049c2db172e38346f580151f350066341809314c2024c7d980191e49024e78686830ca622fc2d88329065633dc0b4897317b225c404986970fbe1f741b187750f3a0c048c180e70e7a142a45fc8a706521a0c86780710ba233dc3298893113e268445647a58a821e6c3d28f771c99162e2c5832d117d25662eb80a1054e2dca2afc39f0abd162e4ad858a90470acc5fd463b83d23acc515839d0c763f6c08a41e3898e0f6a0b3cc0717ce2adc591816703c5162e4b685cd12b10bd617a81fc80b707d402d44558aa6446218ac2d30629108634c8420861b1544411407788aa01da15cc2b906191236336858a87f319b41fc40db87ba123206cc0d901b50a4e14990ca862313041884a178b9a3ab24d0c69713411ff633692628ebf1d7c8cf41578a86285a065c0cb02ad0bd617a87fc900313dc400419586aa2e9a035c19500d51db67aa89cc8afb0d542be46ff85ba1db2060c0c10dfd256e2e8895a8b870acc1334019849a2e5c00a8019149e19342e18e0c949f3fd45a78400946b424c77c47478d0643b43a390ca92cf259c34442838506135a072c36105b60544077811b197a0392360c4ad0d81287e87884a5219526c6459832d12990c5e2a285d90b8a0c5c8ba462fa162253a1ecc3d906e9157e329855f0f921a2431790328abf1dc42af4957865a23c2415d0ed094643c23dec68321da43c47c48f450afd03de32580f723291cd632587bc821313d400a81091d011c4e39a832d1055127638980270c9e0f7c24e481592ae0cb440a449788a612b433f8123092d2636329866315f526262718e308ddb0eec1d486ec8dcb094c37240eb898203aa448c697114906f60de81c30e0d067e0a48145033e04a22afca1f0f2914961fb852485073a3410882828a4b17ac705447185420b22086c40b0219062635d818903821b32086d0f9021a0ea43624291842a49747e590bf023e3522086cc8719ee1a0c8cb809381263c342c390cf0d260a4403c832b0b6204344ba89730a062f6447a839f21310a468678079021a1cd42c385031122224c34986530d4a1d4457e410da3061ae493640b18bae1492049c093021a0a4423891ff033a1ddc2af80b101be3e4c4fb410d9422024e2388291203a194c08682cd0b0e2624038807901be3bf4867850b0d26128c0498f209313140c03c447193120432148c10d05b20b5c30890f8821b299408682fd01ce46942388a5b01621ddc588837923fe2c4c0ce855f136226343ca87c30fb61fa43b984fb00f2037c17c86c30d5a1ae451a829113ba112c23684ff149d0a461618c75188e0a445274a358abe))))) (q (q (q (ReplayFast.packedGroup 6 0xb440f090ed09da2cdc59581cf1f121a4c08a839d136211fc4e28a4b19e5045670981150d0a0fd21acc5cb070a0d6405d8ec484972bc4342847a832713b459540f3807a1a0c07981931a22432c32c90ed0bd202142538f891d762ea4224808502ba095c25b87d5233a0f94768419381e6155412581928607004c70790c305ba135a125c683219635fc87684a70dc200f425b892d0a4e06c440587e31f12198c3c884fb1f82359c3078ee88347001c7854193807a155432c8019095a149a0c4c0190227380c8cf843b095a125c78181a32186001c8c240f3807a06242f180f302261ac432c411381e61a0c86590f1094a00f454d86890f8e1de465c8f890d8614141b58f431d4503ce0c486070d06432c87884a5007a2a6c34487d10f261f1c3bc8cb90f921dc43cc83030496100c07990ed0dc239142258f890cca14148c48cff0f2211445c180b90326111408940f3807a1a0c86590f1094a2a6c34487c90f32092c0c487c70ef232e42f180f284971a0c3b68815003217440f0862883131a0c86590f1094a2a6c01e873b0bd2092c1b384f7010a0f0432f80ff0311092e01e8a9b0d06432c87884a50d121f243b887990caa092c87686e10afa38a4722862905de156c6be84050e7a24f2079cf890cca1b0c28285eb06d62a644078f4301e64894013811b226a1622125c03d15361a0c86590f1094a1cec03bc4c107620884696807701e61fcc323864f07ea092c54c812d1b8646e418f473b8d121f243cc86590e7602a62ee84f501fe0d9c80a8ea307720e9c32584570b2202a4386473b8032078439d473d85b637ac39e836b06b227147b58f58821301fc084473d84a2213c3ca473b9fce272c314472f80c62be2375c8650dd50e9636585e306c6371c0f690c101e20404690816b0302444402983a50636047c5b980a704d21cba1d2c6cb1f2e44ac585424786d639c43df84fb0bd614ec8d79171048e359a1cdc64f0c9a18cc1eb83a507fe0e6a041c083076a002a39bc7b906411c7e42f8703146d1c46143885f019e1a243e487c70ee232e43758703165e17ac4074703966247644f046eb94ba277a293c12300e6485438186330f72349a222c52708891ac604283c180661a0c87890cb21da199c1e086888b0b16143708033007a1a0c87890cb0cce1a243e487710afa3e24790850510661ac44e24585806600f434190f1219643b479286670d121f243b8857d0b0a207a370c819065a200a351c36b217d1a6606785e90d06078401e85551e2643c486590ed0cce112c27086890f921dc434c808517511a6601e857d1d1e3c9416d8f6102aa38322c5c68303c200f42c586591a4243041b186cd10b61a642e48271019e3e3c2aa89291d1d1a661b18d210cc213e435d459f8cfa3f2c18e859f023e362232cc6830eda432c04e90ec8b17162c08290c08b171a0c0f0803d0aaa1db403990f12196162c33384a509c63a3c344854b0f921e64527856720f63c9203dc4f501fe01ea2ccc6a30d3e1a642cc463d823e1b8231acb4b24ad0d261af824d069118a67478e4d06b118361be920a8bef1b8c1ea91988b33033c4b344219b1e3a3c17784208afb217c2e5857d129d161642f8f25019e1a243e487711b1e1a5c31e82ef1332266c72289968afb21544f48b4d13b509463498a5e82a3152c7e285f715f2054412883fd0dd505461b084f702a1154627b80811e7d126e27b80811e4d0aa615485be88a70ffc013409f810a0d9c2ed84f7163a148404f8e55030a091c12580d705923a94314841e872b274c26c89d482a30e540a8825281570ffc1d2855120a901f603e80aa88671f0c7fe8a2a82a30544077818287230f5c1c84253901e398c129802681571804055439581f641c2019c033065a2572055c5db1cc616fc1288c68815317745278e8104de1eac2e24073804a3e1a000c5550b0a01cc2d685b10652116c0c590cf01520002039d0cf0b0a1a0c32a8555065201c40b5807301560cac41c90d3115a205c4d0857d149a137c83a85cb09f622bc06f8dcd031501ce2aa832902d61a0c03886630d2616145bc80730c6a0e545e58cad1b1e174c41788f4872b142c5eb8ebb0f921e0c4bc8971025225ea0b5c35d093501ce34183290b0a0e542858693017601c42ed865516f210cc0c585cb0d4a1f7c388878712f225c4226814d032a379427d83f70a7633940d8807302d510ce2c2832909de198427f9240872b12f40828a90832f174c6364129829a3a52065c2271af1030641a84e912c502a62ed854b0bee18948868dff1f8a030430640018bb6152c2fb8625221a2d0462885111f8a46342cc8af907fa114c8858d9f1a123694160837921ee0084065839524461d9c0548129032e0f8c0678c7d182a2b8463c84330001183633086250cb239dc17c40c186c60b548ab80c10cd225a4306913a85c319542e981e904c503061af824d1dd248cc186808305c21bdc4b480c08d633ecc2f585ed22e20d62334c24d147118ee32a8795165a18f40f4871e89770ec425d4635907a139426c883a8c2717ac11e8e628b0b155431685850b5a116c51e818a8b0b1614341832900320784038878b0c6a0d3c30980ab03e6177416a8deb1c1a093471380d714720abc5f04635a19e198c34985d11b1e33cc656839d073e31dc28545858b0a18b65df89728b0b16142d6845b133e) (q (ReplayFast.packedGroup 6 0x244c72285050896059c073879109120bf40d88111111505a601e86890f92000c2aa816910be05ae0b5865503c2079467b88f7080a20820b4ca751032363c7478f210d2e078467b88a481e701f45e9801880fb03cc00c8003007a43c441590ed0cce01f40c98169007a000c876866703261a243e487990aaa07f406088f11112159c7268563073a26c429f85db19ba131c4cf82c71902253a0c9c6890f921e64196896b10fe174c759854f08ca108203ed0f10cce00f4079882b0d121f243b890ed00061a0c86584e11c8a064c03e81698ba623c203ec03d000603cc41590ed0d06432c27090f10cce1a243e487711c8a064c2bf839d0f32006406081691d1e19f42a58fb323ee176c7b0807c83270cb417782ed10fe174c74741699c9a219c2d58e8e82cf00f4361850506d642045c140f38032000c079816709821d9c1d88fc682cf000c0798fb3003200f43418555157e07f48788667098208841d883f51ae204dc0b384a5219635043548cdc81e7419c00c40c18aaa1e3200cc003007a030407981931a423bf400c81e10a06091c1248b81159e1a4c5158541133e05a44e442479dfa00640f085030caa091c5c08acf0d2633cc216828309460e7c4e042839092240c4df905704cd09262aa816b9d1e05ac2c34247803207842aa85591d1d064e060803d0325080e2ce879719723fec20341938d0643c43b682d121d903ce001803d01e6348414380cf0a06006442d868903c23a3c5b887c881e700f432c40c18006155432f80c1097a13b407982d3107e343408283cd246e42b423d86b70d5a191c32586d9240e2fbc18e81d106fa0abc2e040f38182000c2aa80f3029e07f400c414f89da070407f88c5100d03ce06080030fee0da400c84ed097a2cdc0c981cf06ee0b6c0e88021187607841a78503007a211c128834d19e60dd41ce837b07d50306001803d01820b4c0858287107e343408281e10b0e0bec35c8755109e140c6c7907f19e50306001855503fa03040018503007a1a0c00c80ff09ea405475190cb21e21db41ce83a70772344c22b8667094a138c5dd86891d8a1b9437b87c720360a4c3f240c1800615540fe80c1029e2a6c1a78003007a1a0c00c8361143e03ca0a7c67d245d03ce28186890f9227bc31d40c181820d3c34180030aaa245401e80f3003240541ce90cb21e21db425284e30cce3b12079c4c101821ae435b8b370aaa000c10181d103aa0094010814f17c1030606080030aaa07f400c80ff09ea405475183b91a26193c22b85911776085422a40c18d06000c2aa8915007a03040f08019202a432c87889b1073a12941e740c1898200f434180c1143e301a060c0030aaa07f2039c5e9061a09bc5b740038006430407883631b8e01140c081ed01e62ab403982d30cc21554263809f0182045657783a48183177400190c101e20d8c6e3804503022ab41c88073098e07b406083fb07d5030626382a914a1027e33e83f080e7177400183631b8e43040828d2103da039c01e8aad01e61c4400183631b8e030413490c101e201143418661013e2f84039861d0d9903ce078804505a619845048fa88183000c1b18aad0d06430407881051a42371c0f6804501ce0b4c330803d030240ac067809f0d9a1cbc54d80530d121f243b887110a22033c42d86eb0e061c7c6338c25044e22a204fc003218203c41b18dc7008a060455682d30cc240ac0828d2101ce00f48a3871100e7000c86081051a4213e2004c4c109e60ec41d583f5039e092a001c003001214340048b21000500260398009133e000a039c68300063e24878803d2196129428288331ce217ac1b5809f00e643b204fc03d0cce1a243e387790cfa112c8b18b83078e0444192407389822f92004c00921e2199c001803d0d06131c03984ef01063e2404f882b0d121f1c1cd8779007a131c55a86670cfa152c123865118f63d0c18f86bd09f6047c6548bf90c01027e1d88b2b07ea085412540738012131c8788003007a1a0c2aa876d05a243b42768aef002600641b381c1202a03fc40381430772180c5ac83110626092400e401396ae19f40398b370e5618cc217821506420c7489282af2301002601e90f10cce1a0c86584a50d121f1c3bc87c90ee2000c33e800900261a648768585163a3de4722401389e613046968b5708920efc10a8f0b09164492004c03d000619642c580a90031000e2aa80f30006004c2598527001242843539231003100262aa80f3000612cc29381230cfe00240e0809f230a49240a1849900ce03bc2fb86050bba06042df40098966048c00980190bd235fc0418303050624b42fb904f1acd000e0798003214226c42a090f101e6000c36585e3007a131c35382510a7a002203bc7611b010026341876d0032211c2e882d103c243b451584ed171a3c92001d0f101e6000c0e084f106ce2a6c2638009010a06145218bb91c01002607984c713620d9c0e0803d0d061db44e582d121da03fc80a8ea311f6180c1ce83b908ae1644660859d0492290c7c48797001213ec65c8f80800743c454d80f3007a155426381150bd213bc0418077105643b4344844b0f921e643b88003180e0af41ce87bd08d60d6417780c0857b230438540039e2601cc10081d11e0206045f083e11b860af473691b907d6104c05080090005045626390f1007a1a0c3b680191396) (ReplayFast.packedGroup 6 0x924029880115f203ec1c540c1a0d243bc0018f8d00363e2400c90cb0306155445b89a303ce03042e8876d01fe2774250839b13ed03fe27b808506ce03fc03d8ee5053a061c0dd8f1307f61c1c54c8704818341a40018809100a432c282866d0d26060c30386550182277472f84a108961f6c5398eab187e1c8c1b7837101721daa060d0692196000c84686930181006e83481830032432c00d805986be0b6c001906910ae3e24916824d1f3a3fac02c910100420d2202ccdeb06d638340a584e5061a43ba00dc00320d2215c7c490cb08be006c4d189dd23fa27dc1788f4d0251006e00190690306006422f88571eca3e242f190cb056217443b684f3057a01640898e171792006c3f9870c857b000c83488570caa43bc4d189f7059e19b42728693029a113c6c691670bd61e143c487a90ea214fc8b442b189ca1a4c32a87df05621e1c8778c5d13450066834800312a2060c83490cb000624448528ff91f120dd400c8e5f0bae0b6c34985d320d2000c5968a2b0fd214fc31c82bd21de413c707836b19de314474642bd8ba61a4c32a87df0f0e0af43324375a0d23e240c180031ff2006472f8693000641a448885d3214a28ac2a08351874e282a00cd0691f12432c1ba8003122242947fc8d1101fe43bc28283510cda13d434985d30caa2cb400c80a70fb61dec1ce849f06d63d0c8ca4375800641a448890a51ff2060c2eb8f892196215c27285d3165a1fa432a86930fbe28ac1e087870a7e18c431c82b11b5a0af62f585bf07ee133c4fb42b180d233cc07383d8830741a40018951077e41a400182b103060af472f906900060dd445b82bd13ba283c7c486cd0196282c8348f8905da0bac2e590cb000627dc85d844d074a1db41cf8f7303850e9683484f71bea0e943208bd121de14442508ab286eb0b6c8348003141e172c1fa81e7165a1fa42ee8deb049a3e241b5869306e90af632f84f520d20d9c3668434830741a415883bf0006060c72f8f8d141e172c32a8b110fbe1e1c15e8069145633d40738639073a27741cf876d09aa27da15eca0f0b96079c15e4183a0d2432c1df82b103060d4627190670ed9060e83480031f1a432c50785cb0306268c34b80c08307344487780ff09ea283c2e5865503c2079c451869711b21f7c3c3836709fa366c0a5818303622c7468a84430ed90af646588a306a20af41ce839f1da2230a1fdccc122450ac68348003141e0ac47c485cb1eca1a4c22f83c0856341a4865800310ae139450785cb1eca0efc32a855507f60d7c8658f890d9a1a4c49f87950eda1ed430b861b0bd60ac454c85dd049a248a1fdc00320d2215c272906900063d942e5865516223e241fa81e700d233cc4d180e7073a2d1461e90ee87eb41a400188b687e30fc4272887d019621e21f8ca8f01962a1a1f0c8dd09ca20721e7c87510fa21bc4388dad0bba449c6574195936a065453c43c7937a065454143c19d9e47f403443bfa0d2000c2aa81fd077225bc44788f3056607941618bfe877341a400183ab8aaa07f485282c318ea2ffa1d3c67d1f8a331c3ab43918ba20e421d2c49f07373b44700839d07ee3b7a1c1c69307050e5625088cc81bb0b4c39b80dc87230e7c15e4385a0122532065c5cb0b5e19ac2f687a50f6e186411780ca870738bc31c891886f719ac33688d286ef483c34586ad1d410dd66778a2a85e70b4c179810519050da6349889086b3140446b434d92422c44413892b11fe255448f434185be450219bd0a91a1d02662ed809907fa106a196c66d0a12136c53943258d960c461a087611fdd0c3683a89f6860719542e5824685a31134280866b0d2e19545148e05066e3ac2163d0910e410af632a8cf30f860bbc3cd87730ac10a66349911a84a32e1c332424985b60b7c20e83ff164e2002123c6710bda141453941e98a0a1eca0c4c11f167d03ce50e8a271356218c8b38a22818341ec67940a783d2006483e806880fb07a4034c655086500662e9858080070064001855500d2388c90782ab1d420d741be85370aaa000c0348019241e3a84711835d06d6348403e80c1014e174c4108909122623dc5268906814f348442f920f0aaa3a841ae8cc70d06388c88482ab06fa0d3c091803d014e03cc70a91fb1b060962079cf211d1e079448940c18182174c43f40c180fa348440c8a75241e388c091803d014e33dc70a8edb2212331c69d825910fd02ee33f8715042a1272053c55503c203cc6dd40698006006403e803d031209440348fb3017603040b585d3145615041234069831200642598123038249248c28143007201a42fb8299014d091e28689b08313000c00c807d21da1a0c86584e1094e00f4060816b0ba63a3c8fb835705b6254c75d8841128d05ae4ab887e82cf3f641ca40f39d1e127c90a407d9afe34442548188803301f41438d210032000c01e855501e6059c0b5869f0ba6280c4818905122620841c1844b0946241c47b86890a1241ca0b5c01900fa03cc0b382871a420b4c001803d0caa05ac5678b810d26064c05d87dd0f3a09242518247120909264818247984e0e744c78b4715de35da0c9c8a9094622aa0b5c003007a155434487c9032602ec0b54193915229d440988b90d2623b20b4c6fb0e2a0a420b3c2871a420b4c001803d019e1a243e487c70ee232e43bc81690d3e174c4818909120a))) (q (q (ReplayFast.packedGroup 6 0x34746805317c20844616801b837a426a009c6cb21a2086c14f8626801b002c330800d21820d8c6e381f303da004c38d8aad0246388c9078fa907be3e8c6a68e248027002c00683632182039c83482d3000634840828c5313fa27ac42b89dd134639143b783e713ed0036009800b0aaa00340918e23241e0aac750835d22120df48958cc7161e049c78d400d8016004c3308555001a19f400d92370aba01a41d380851c4d01a6009800d001634341d3401b801624746e3400d801a000c83488b70b4a282a006c00b0aaa01dc2ae800d1c46483c7d481cf000e3a8452a835d010500362aa80770aba002c009800d074e0d7439881d11f890036834800b1a42000c03b801b1d9e078457380691c4e039c48885d318920032034cae71d9e01a200dc1e11a420b4c2aa8d0d020a0bec35c801b00ab321402a401b9fda2c44573801a80ef41a4001800b1a422b9c3308dc719ee385441f92210d6e1ae458880f11d9e01dc0918e23241e0aac76d912b1a7602ec03d89110ba607945158cf30a820e7420f8a3080f723744778887119623ac46c88a30ba60b4203bd06900163484001883f1d9e385407880e719ee2c449108ae700260b4c33088b71222174c0f2800d0cfa05a437d8a55072602c2034cb11003724442e98c408027002c2aa80130246006c1b18aad1b8e11646dc8fa88037388c90782ab024619fc16986611d421adc1ae912b198e359c00d821520ee1ce452a927b2441006e39a8be28027004c834801a80ab19f40cc807d0639004e0058d2120d2002c36682d30cc2000c03490c106c6039c6e381e103e607b403b867d01e2041438a8a0f0b96004c6228055041a09c41379147082e13e2009cfe102063124767865518b6268c59687d70f8628ac3f487810ee618c41e78013148e0f1c094819480ef41a40018a11141e22dc0658a0a80d3002c330855500d2157491b80770cfa01ec082808599ce1fba03dd06900061554493806900ee19f40f08ae700160b4c7138b1100f634d403e803b01063f2c0d5837d038a0abc0a484c10b2e3b3c61c4083842e0c4c894407d83fe36ec7e581ab06fa0abc217407b80160b4c71390690006155463a82c300d201dc33e8117063a376c6dd8cc700822c5c59e8c33189e2eb419c8163108901de2aa806903c20b0c001906918ea249c5738aab18820f841f88c5880d30b0c001906918ea002c16986611b8e33dc70a86b700d201dc078922102d21c543848d03004e0e5c2e240778cfa002c67b906900060b4c18e831f198e376c4d18511020630c46268339175501a60058dc70d6e000c8348077058601a474690ff0556076c5f14077a0d2000c0058cf71b8e1adc70a82c318ea268c02c8cc700d32fb445b4059989e30cc19c8bad1c76376c050913517c5004e4358a41135d003632a8a2b0f8618e42a0877314a626b4234400b800641a44a8801320d2000c00690a1141e09e48348003002600348508a0f0b963e24349805900d22774005876d09ce0e7c1c8820305d60bb450585670a1a1e7c87787750896070a005c367098e13c40e085e9010a39540418c1d001633940c280ef1486009c1fe81a902b6154c386851b039e413a034d067015101668348003002642841d540198fee053a006c01320d2000c32a8f6510ae003426380190bc62cec3b689f709ba17441d08773064a2774074839f225d006683480190037000c4dd40198026131c006800320d2215c7b28f890d2600644ee84e907221db427785e90036283c36580772135006e27480e90d2641a400185cb08be01a200cc00d000641a47c480130032283c36585e30621006600984ed098e000c83488571eca1a4c32a85cb00321db4275801b00d241f467a401ba0d2000c22f401989da131c1d88d7f1a5a1c2c4fb90ef08920fdc26f8bea801b000c8348857002615540fe90a51222006c263801916761f843b68075116e08e4115823b16062c0455d8d9f220e003200cc9110ba6215c7b28f890d2600642e98f890d2613b425d80a709d61db200dc00320d2283c13c83b88033277407484e900f9004e834801300062542009c01b002641a400c80030aaa0fd42d785a5017a282c33e8151245d004e8348019000603cc00190691f1a3e2434990cb003600642aa90ef0cda01641fa85a51346282c16780131cbe277422584a1187e1db4768839d1c5e155c31f401386ce13d403d8ea30982004c084864b0c9e0a442c84059a0d2000c00c80c11375006e00c9069000603cc00d82db20d23e24001885721963d9400c90ef01f60fd42d78059141d03ee282866d0d26139432a89110ba629cc3ed85eb06d622dc2d78239141e0b8411e8dff0689006e00c90690006006c079c3f50b4a2c84505401ba0d200647c490cb0036177415e401ba0d2000c7b2855503fa006c060c8b70b4a0d4200dc01b11ba16bc545401ba14a2c4432a8555136e249c00d84e50d4a1f7c39f878705e2039c0748673098208841a68511020603cc3f080751611006e43d881c803341a40018951003641a47c480192196060c00180c105b648b41268e0d1bd6052c1b589f709b241d4877904f22021ee401285530a42293a060c01b20d23e2434980190306000c7c680c11a2203ec3b68bf70722277207dc12306ce021427b80fb1a6a3014155915d12b103ee09185e31c42430c89a82dd05be) (ReplayFast.packedGroup 6 0x192c2a380e081e71b8476740e9804e046c55c90ff063d038633f86330f4e009a053c125014e1b8c10d40c18c960f0c2c840538006024c02940bd8d262f7480584a50c1633fa058d11d0c19029e33f834080b3038432840198006006402c80f30125016602c80a72142006405e80590d063e240b58f550baa02c205ec0a7000600640748092814f006487886670006024c01e8059098e029c7aa80bd09e240640e090ed1056139c22586d50d12039c3e3814902861de489c8111185e44b424440bd8032029c02c816b0c5e173c3418f8901633ecc878803d016220ac3898f2081633ecc00180931e1a131c32984ed1c3a0edc6d18847222a38fc3518f92814f016426380190c5e000c049803d0d06257c05e8f6d148620ac4d884fb1e663e22021c4ed097a010c2c883af08e50236742876e803302340588059003212c46248ff91222428425981230eca07046888a0f230a27dc0a1896513ba173c01c844d09b6039c07787df0eea11b41ce875a8033023405880591d5242847fc891113d6283c2e780a700321db44b289dd09ce3aa47c489f7089614241968525047d029e02c80b1098e3db480783b31181023602c808d0a1a016405880a70d96177c62a80ff0229029e02c80b11d523e24349885712220b0c63a80a70eda01d42638f0d0fc2078454e8266814f01644af80b0811b0164058865d01f619fc25981230eca1cd458a80b10cba016407d81230cfe1cd405384b31d523e241618c75141e03040469185028600e485c810e81f701640588ea902061b2c4888a0f0b9e03ec084410380b202c475481030226045629d8c551b3e441c28d41139222283c2e7810998ea0b0c7c490a910ae3ecc4af876d00ea13ac263853b0fc213ec54e8b5d14e5040e05880591d5203ec2ef8c5501ff369c68440fb9f120b0c63a8a0f12be023648885cf03621a4c42b8fb3011a1db403a84eb153a1f7c133870f02de0bbc4a840bb8b8e42cc2de40b180b2000c2648a0480b3000c8348059007a432c04980f321e2199c25286890f921dc405d832301d243b42cc80b0817701648348003012603cc865862f01f643b427080ba81f7016483490cb0006024c07990f1094a00f433386890f96194c05e90190eda3ecc1c39114817705ac31785cf219643c4252803d0cce1a247c48f2106ae02ea02cd06900b2000c50280f3896e1d9478640c187663db42f2865d0cfe048c25b87350eca15ca02cd0690006432c7fc8911140a030402c874d064625944ee80e90eda175407989510fbe1dd42ef90ef09420ba482f86710e4e282a079c6931f1103a632e8f6d0766465c6aa88bb1bc6192c32286f9220a2bfa060d0cb1fda13848204059a0d2283c7fc90cb018225944ee80590eda254487784a113ee1a5427e8a1680b327744b28911141e173c86580e912a2000c50285e51ff243bc4fb84a109fa0162074c9dd1222283c2e790cb12a2215c7fc90ef01d2112c2508c491bf903068348911058631d40018a05076e406426080bd10ae1db43f08075153a2a7c2bc8266817b13041db85e5097208842798f6d1b46092c20a40bb869e47dc4a282db1c12251a058cb7b1b7902a610389f0814f1b04256876480f71bf43e2407380823f4a034c5b90b7643d202cc44d0f9e08fc1ce926880a741a400dc003140900362e785a90bda0032008c5cf001b1b4c828400b8a0a14ac7238f628007002c2aa800d00060b9c33d8fa88007002c0068003002234848608105155a0d8c6e3867d05a6198400d8fa30a2a372c26383ed025a068a00dcaad06c6371c2a682d3098e0f5c577859f042e001c0c483da8023000c006800b003615542ae86610cfa0b4c2a586510022041467340118aaa157491b86610cfa0b4c2a586511c4e0bec35b86ad186a014c0088df108b9014e110845c8037002c006800305a6198467b8e15244203c40b486fb004e0e4c1c6807a8007002c0069069000601a400d90c1020a2ab41b181e11a420b4c2aa807318a62c4462d81150aaa23845198052803701a40058d21001a0b4c8348661000615542ae801b05ee04040828a5503aa016203dc4c707d501662aa8ef3246e15740f080590bae48c42048f3b0a610166573855511c231d416189271556014c27785db0132398c3908c450e5228ac02c85411371014e3bb8cf3145615045184013839e004a00dc00b05a60bec35686b71c4e01a4690800d20d2000c029807b003602842fd86271aa6352c886401b9a42389c16982fb00a61ae435b826d00fa191400d85c0810b18d4200407d85a644cc06e407b800641a4005800d1a4201a471382d305f6014c35b8555246e238463a82c3116e2cf456e8d7100762c5c8878ef3030214c40e38be318660abc0508c4f02a609145d640538d721adc5888ae703c215540e78dbb00a6004c024864b0a7e238449384790e4228aa034c00b1c2a371c1b18cf71a42003483480030aaa01a403d86b9163601f4012824f010a029c00d86ad0d6e077431391070801029e35c86ad01320a245a590930582189a042c8e118ea0b0c5f68bad103a3184451407d8d721ab4681825506360284052812b0a36394a03dc00b001a01a49108e1501e206046e383630d721ab435b8cf705a62f842e281df08722d2c03d82af063604ac729407b904a01de0de853a80d3002c9108e1501e206046e386b90d6e)) (q (ReplayFast.packedGroup 6 0x19f43308eb907520adc30885390106016200dc019008603c400481010e2a3484169801b06c62ab401983d718a6167a019c0191a42010c08280e70066004c004801b06c6371c10b800700a6062457783da80a7348408280e7098e004a00dc019008604140738d2100120b4c00182c30066006c00984c700a63f2c096807680a70064078800902021c5410a8ea114aa1adc1ae8063198e1712021c01905a6430417e92371a42000c71380090cfa00cc021805300aa3f2c18e811f06fa0abc4e884c7058600ec4588077817e2a3202ac0191a4200cc021805305a60bec17e8009042e001c31e8c3b03c5014e00190c11c4e245c4b08869140a00f451d8a0300a5010e00c90c105a60bf4713800905f61ae402a4033a012002600c8d210012176400c8009008600cc0fc81f100bf03c42bb404380660064299800880670064834800900660b4c71382fd05f6161c0f081f103f2017c021808509fe01dc329803d050e3bf4047846f01262b3c21686930506128c482884b0b862702049c5a71b1d023e14383691102064c6c7407783c201da042c03312bd01de4888b1118ea27344ee80738cae099c42b405f8032017c03982d305fa389c0a181451016001c2da405f8032002416982fb0d6e0bf40f88e2701f6017c32280731e5215b2039c01900120b4c02f864505fa07c417d86b7023618442b6405f8032002416982fb0d6e0bf40fc81f101d20ea48114053850e363a019c36303ea371a004c0190006029c02980092182039c502803d142a281c05489d68013014c001800901ce017c01e803280bf000c0538a048037239401e80ba8027000c4348a05007a281c4f2911313ad00260018019014e242c421805300120b4c71382fd05f6245c91b855d0d6e1ab435c801b0026281401e8287142a21444f289d70d1213a43e48d8f0ee2175404d89c7073a026412e805f18be01cc04240538012006405382d31a1a20fc08282fb21821adc35686b9003612f400990ad217e2fbc7cb401ba46e000c485891712c2281401e885113f6281c4f284e520162f742f585d518be271a004c019014e000c47080092182039c082801b0067214450389e50126275a004c019014e238400182c3001201dc01980e7020202ec6dd8add02760302019c07703c2000c48582c311c2389c48b8053011e131c01980c1863202fe50a8a048067234447288c90946245c470881b11ce239446488e306f613a4019408f8006389c48b805300ee36ec0038049212d014e0ce884311c221a40298287019e280c6c740778006242c16188e11b8e385491086ad01ce01dc05d8bed1d1a09640478d611a8102ee468881b11ce2394464809389d2444a03ecdc70d6e38541698661025e024c19088a1223a3a345f140779c2a039c001884310d201dc501851e801300641698d0d107e041417d86b70d7200242608b370dde11ec0cc86470c9618dc03e40a7803219e405383631b8e0374556866105a643040978dcb025a29c2053c2f30cf2132c68386ad1a3e371c0808c7e80ef2a145498a9714d6299c54a8e510edd014e5428a93152e299c54a8927048d00ce2e7859a8033000c00c80331d52014c26380770382029c2f3867d1d723b5c2a182b70bfe1632053c0331d52000c02980770032030c0e0836709e2131c890861101de039430140778066131c00c80031d52014c05d80a700ed02ee2f3867d1d723b5c2a1912107760adc2c6811b01b2051203bc0331d520064001805300ee02fc061407780663aa400c800300a6179c365813d22423d443ac82bf017601da05fc0331d5203043b6800300a60edc08a84e7022e112c1dd83a90c660e747c481090032040c070835f017e448430880ff02363ca418d80e706d63d0423640bf803200cc7548117021203043b68f89073a000c02983b7020603841af83bb0bce02fc07581ef0dce1842075c0f304f903862e6811509ce112c4b286931e4a2e843e1877323fa11b2060c0331d52000c02980190766030a049c6450e69014e0498a048067006402980331642029e89085e7014e15d42b681f701c1029e1dd83a9014e1842019c01900a6179c32e80c1006619f42a191211dae15b430882b701de046c0758f2907c606ec0df86011ded00ce00c80530bce030489080c3073a41a486580ed07760ea43088115006603a4077811b227a044c149814b20c5030e2f380c30ae903ce063828481db0edc07b856c818303b459080ed00a6030400c874d22424402076c053018238f486580190bce045c191874d0e3a00cc08a811b02ae324c58a80ed0cfa0adc18f81111f1103b602980c11c7a0c8c019811501e6045c00c85e70e3a046c0ab8c93073a15fc3b78cb92242432c7c48505066e0dac076831a822f43c44f540c18032014c890801900a6179c32e80c10cfa150c83491731eda3b5c75c90cb020625943b68b210b1a0adc019811b01d6044c1f186951dee17ac85c8f2903621824223803d1ec9045687689dc822744544fb40eb8236083a060c01900a6179c06086ff2201030683480c101d600ce865803323d627aa075c05320d2040c06080f3219603ac6de411186d61232075d06902120ecc3b685cd08863e24737800b13d5030602980190bce03041db913701d504264d88a0a820718bc50740ff9d1a43fc1a240fb901604cc10d85b481d318cc07440e18cba) (ReplayFast.packedGroup 6 0x5ec765880f0e9d007601b803b04f62c1c00ac87f11e20c9c47a4013813e0de4003801d054e0abc1508a8d004200c4009802b002a067c71684b10d521ab4405804110fe45d42e081fd0c9a2c1c0ba834a808301fc140402b8062008400e82a1054e028404f837900560d7c01f82010bce01047c1880b09de3dfa020c01d054200ac1bc835f054e008404f80a1006200fc10085e70502001c5468013028a3b8471a84b5061d00fe1af827b16a61ccc6838ee10c9238d2015c379003a0a9c1508007151a00840188013055e429c0fd887f160e021c045817b02fa203c3fd4013813e00ac00981fb14c621fa009c35f0026080413d873322a1004e2f3828102f2454440586c9002500c600e80a1013e12d47a4402b808a00fc13d80c48043008400e809f016620b40cf8cd7004a005c05086ad0d921d3c0b8880a803b0dfc77581a1028d001e015800719c249c2003c031005603ac003918d003a43ac43f8b5319ad007600380cd003a0102062cb0710fd0076018802b01d6001c8c6802503b20074102887f002e1bdc58386ad010e341c04b8675043d01060158ce1043900c60158ce11e2100ae8c6802b22ee3c4415691af000e46347d680e51e3203340158d3718963c448bb8097186e21fc12d8b190082022c7b68dba8057001c8c68fad01ca3c64066902d1f8603bc038803115c200ac6c8829f002e008401281d916860d8c13b8d9f1a120374749402b805630dc0e58c4b21d607ac11840319f5a3f0c003918d01ca3c64066803121d6031410c809710fe0d8c13d8d9501120c02062c017004a2d0c1b1887e8063364414f80c5002e009416083631685001e8c680e91f5a039478c80071a6e364414f80ef002e008401281d904662d0c1b182771b3e0b0468480dd018a00c2077cfad180203bc8ff810d00f103be7e18c01000247fa076c00100f103a6075800781d2001a075cf15053e19d46e087ff1a0e0b0c35486ad1489001e0758007046a08bc6314007800e2ff411c8c0681d72b6c11c8aea81d308dc119823b18c634dc60340e586f234e467b40618006063a026c04d096a01842b885750c9a1adc17c809e80c3013425a83bb0752018435b8b43013d01861f483bb07ca01342b792790df1013603083a9009a164c059c4b5013d018625a804d096e0fac1ea8593013d01366de8007118e0ecc2b4856b009a0f9408e8f1b23260aa2026cdbd07ca15ac0118021007612d408e8f1b013e1bc452a86ad0ec23ca2016c04d016634f4016806081c3164c08740dd9b9233dc0a940db8caa172c3eb40d98006142a067c1210d5d030e3498655104503063348deb055e29ba05fc0691f8902ee001807880670b5401940b18a0a3e4433240a987960e8a053c5ed0cde32e43d08f37060a160a02cc10500b211d204cc1f50219018e853847080b3193c323800905f501262ef8099073210046de8f0d014610e402483170c4a37fc7a38e7704d201640318615052a1f8c923813e814b000c194409f80063eb204dc22b04762b4204cc5df0d96188421c85b70dd2324a032c0b300c9023e25089fe80fb000c51e8329105e042a00cc6cb0032198404c40198d6a1b2c00c806900fa3c8c7a881410b72023c25782d50d72367c04d800316b5026e16a86610ca2000c340408f85aa198404f8bbd018a1b441f9848f0922194200cc08f00d2411c04d86b5003213e42628f23013f28d45de4019857200640228ef280330ae425f8ef30092006204dc6610d8e026603e835d1c6502560018000811f17849288ef3076a010420b841f0b763d5a034c0630bc215449288ef280c7023c0348062811f01a47798045002a01f435586ad1919021622d862d0a52142a034cdbd03a202143768e7700d21892042c5df03a236f4308834304be02142fc808f0d5618ac13a860f02fd024e349898c811f36f4308804901ea07ea042c6210d5603bc4804083982608a456f407d83a2095473b85fb0bae188a03bc61304c500d6225866b09c21414250866504a242543f487eb0fda1dc43be87931c8a121c29680350f8a0f2411240138cba004a031d1c103f9016602483a903a209a49278a5503f501563d8837903a60802029c0a1012a0b22025c1770a6a453c7d54043814a36aa019ca3905423c6200dc6c90b1d006623b847b0c8e1eba009c5e5198500263568d068007000c00480190026150c35992108027002400c82d30cc2000c83b8e23241e2ab410a8ea114aa0d7401982fc8007002400c8003172a3ea42a492108007002433f80190cc2000c5ca8fa91c46483c091802503ae08446958dc719ee2ab488480b122563dec0938b0e8007002433f8019000634845ca8fa9241e00940eb8e15155a0b0c1bb807d11c2242c64482588013002433e80130a8600641698661003640ec7f981f10e4e08345d990e100b2389c019c0070105004e00c800900363ef469082d30cc200cc073810101e2041438a8709002613fc2638dc72462027c1e2828f026e426a019c0190012006c33e82d30cc2389c17e82fb218248dc0199207000e012c6ff40338d5a1adc33e8fcb063a047c7cb401b8066006c004867d00320b4c330872700a629541c78dcb207e3574003804280a7150c16981f119ee0a42021c67d0a860b4c33082150e4e42e44ce8bb301b60fba019c01905a60bec35b801b05fa07c471380090a86)))) (q (q (q (ReplayFast.packedGroup 6 0x282a01ec505016e288c01e80bc818b0d54349904b0fd21fac3c187cb22ce031c51185ed09ca0d54181904b0fd21d2c3b887ed0f2603144df82b9138d03161aa84e50a0a1284225803508d2269429640b78a0a14747f38755130e269c42e836d0f760d543f487eb016a1f2c05b80c7018a288a063c66d094a01fc34440c58a3a11f428882b90996284c1bc8e98816f21845108a2f1316134c4d440b58caa32fa059c0b900d502c60018cac805f000c01740af800618b2056c0030315026e00180de80e3000c03840918006090a046c003219d022e001902c80ff12941fc40798d2a2552032c09b15c608a460c405b8886262202cc2651e3a103a02ac3a91d710146457800319be25ea020cb83060e39c201fc4c300b100e60018990803315146aa8c550a8a177c01c85450bbe1714786826900322e3a01ccf5109a2324a01bc65b0cc2027a018c0fd1f860d940e084f11062373a014c0031305007633685050896128434986571f42106414c87df14e61f6c0c880b90efe109c14d91e70911006e05680af179d004e07e8013003a006c0668029006e2b82014c013000e007400d80cd182a01440148c4b051602d401c8bd5112622e43f8881314ee0c2c0828ddb11522ebc274818d00ca1b5c36e86df0e4a1c6436781b90576141c220914c8053006c0098007005204ac018402980ba004c003801d0036033460a82e517aa00fc02080290d0601c40a38ddb1d25010658c8053058638ec12b8e930db500be34180ec8053006c00e80cd00260b940038c1517aa00fc58c80290dba1d140178a77066100be06680131632376c749802f0db6346c12b8d9f1a2d00fe6c98fd11802095c0e48810807302d4145812b1ba62df41058bae806f004c003812d006329dc449401b803a004c0038031151a00dc01c803f025629dc4c280fd16f203c4082810116c222f402080c713020b0c3e680551faa00042d785cb07060e7c4c1801b12e501561b182ff0bce07d413e40418fce260c00081810bae01e488680991a1100e60038013006200dc00e80fd03622a3442c803915a608cc5f88d93028e2c346ed8161174500e61118305045225c45648e7715ae0ce45618ddb028d00c60098007006230541158c7a806304dc018803917cd00c601880fd0026001c0968a77003a25c4115823517e239dc604833916362e8a01cc00700aa00e405c8aca807300740098007025a29dc4b8898506e20dbc01c810512ea03f445e80f10ff21fd407382e500fe2e64020843100b501fe2118041173101560968007159602e45cc801d0026001c0968a7712e226141b8836f020a25d407e88bd0ff21fd407382e500820154565405b8026001c53b8975117a261407382e500b60cbc34180011066444c03c84fb01be043424a80e080b71d043a186fd0e2e046405881b880ab109c2128833065e260c3a090090dfa25fc6eb8119011a034a018c007006101066b2872522261d04197403f978a08a45624037982a08a4570402f802601c48ff8e92803b004c78c8cf71c4e3c2402280d7003a09a48d58885058500760098007003a312c60683051126004c00e8c4b000e303414b83051c4e039c16a833305ca2a340178137025a2f345ba898503220dcc3a98d0d1c861c043a18975117a0464889832e803b00741138e2700263c2406b82d5000e224c53b81a51c86055200ece2719ee01140098f0901ae3c640e8802703c208f416a833305ca001c60a8aa715520a3401b801d1c863084116807100b646ac11c83ad10fe099431640378d0600dc0098007182a29dc5b2819b06e61d4c3a1832e806f035c8da81a51a2e19dc38d8484803b22dc4c18a8d025a29da009c007214e0de40098cf7002a0074018c319005f08e41158c0c80571a4c2f6885313b2195c0c0857b04a624342e189c8803b22e41bc801305aa389c00e812d025606ac783835d1c86033a00ec01306f20b547218e2706ba314c018802f06f2004c16a835d005628e41578e431c4e429c67b80150666001c69d801d006e01e40008c75113630341848b74806f402402a88b4803b308c6218c65003a0244592403186f2004c1ae82d5005628e41579174805f004c1bc8e2719ee0114078888505aa390c3f38079000222da015c3790026389c078875d238100766118309173500561ae8bbd0065004e1bc809f0fce00541b08013096a06ac1bc830f1cb238d2009c09f201225a404f80130fce1ca41218007003900560098243013e25a40038015025a4024394801d805600c400e85ed006e0c9c4bf402b8486001c01788b30bda308c5cd83091125005600a80130486027c1bc8333000e010401f802f02863bac15382a1201200ac02ac5ed116500fe04f80130082001c01f801c808325a46708728807f00c4121809f0bda00dc1938ce112fd00de12180310bda027c670894c80633d6c4a7402b98462fa46218c65005602dc0e68d7104ae0ad2017cf5b111900ae6118be916922c946218c6502ca00bc6cc401d803a00861508ef4802b027c85381a1002a375200ecc23044e319200ac379002a0d7c00989691cce06841bf82a1026204dc04f801d0bce0a0434781730c8a44f42c6401d92d2004c733801503420dfc150801d06f2027c01f835f026e01540b982810d52335a00ac013214e25a473381a106fe0a8400e82af002a45d40fe8b070116) (ReplayFast.packedGroup 6 0x305423184610ac900f62258505173d00d6324864f00062af41ee83d7013644142ca402f80223c7c005832b13fa00a40b389dd142219bc0068a050006215c01789a31c4e33dc46a80e7020203c401a8a0b0e2a40e404d844b0a0a12847e4869c806b389c16a835d10ae2844349803d18a62442017cf1f00160cac4fe8a1109a600b2014c00b065628446868a1b134600b42698856802b0de4853801480233c7c04f400d80160cac034800d1e3e2542006cacd1e1a002c78f832b000607c400680291e22004452a8e2706f247fc0268064805307c4030400d9e3e026c0f881f900160cac00686ad0de200460118c8a801b07c40fc891114221a4c00c89fd0bbe0c8c53e8c8b13ba390c01186571f72215c37891bf239a2732005c00b006a00a40068011000604340f085df0132194c04688f514fa1a4c2a28dbd1c8635541ce883700b202ba008c00d006a00a4001802f12fa4284020400d806a00a4005800d000600bc4be836501fa414c02084c70c05003600880350052194c0058003013201dc046898100e223d405785d900ae414c362805501b221b44bf84e7001901de01a80290016004408681f9013201c45368e42802300d401486530016000c0ae808d130200bc3498f0d0a8a16cc04c81e111ea2e242e785c3015e0ef445e801080eb0ecc8e586450d1d00d600184cb001600fc26484b519ae1a3c356864905f63bb4009400b80d2000c05289392012132c49a87e7127624dc06585ed12660ae425a84c902ce24bc49889490942002c221803480d70d8c161403f898600fc08286470c9228fa034c08b00d214741938003130a000c8479009099625fc25a87e70fa6260406585a912fa329c15c8eec80d30b942648050805b000c4bc802d064e251c4fc832b13ee402426589f3222e27c406587e713e900b619589f720da0784193894713f20cac4fb86490c8a390c426806913e2145c483869309960ae43f391db13a627d401689c280d30cac4fb867513e627e40658f1f13e900f61ad803c80230acc03b8010809f19545af404785aa0302020c0a50082000c04686630d060004034866106ca414c7e18e4301b20de4327864905b201ac24f80b10d0e129c67d899b00ea013c3f48d0f09f63efc2498c6b07aa011c08391050106220a027c0030002390c1668fc303c21e643a585670d4217242e8833b067a02bc11e814b199a013c492406b8d0601e404d804101b2059c046866300ea01f4056806b0b96469a03ec0030002390c2aa85d718a20214055849b0d1901e6020800301b200047218fc302ce02342aa844b00ea119c3ba87d11d76116c035831503e602fa03ac0030002390c16b82d9073a0e7c03c80ae8083000c0008a1b000600043418d11011a432c08b80751d46129475d87d10f261f1c3bc87c90f06402c2828e710536198c341844900822e0c24381130862366c28780b31c5501a6034808c80d716c42d688b480d3198c03482570d06000c0008d110216432c08b8505094a01d475d900b1ce21f243e387d105361e0c3bc879302261364715850f089e366c8c480b90912010403540758006000434185a30b5a042403e810280d301d412b85550d060204052808d0cc6000c03f80d9013601c47e190531c86112c0f080bf059a01a42fe845b0d350206001808100ff02b42d686830002059c2e982570aaa0234349866300fe363c044836520a6390c7e180fd058603641bc8cfb05ea078440f90491671022634190cb173a045203fc08d015a16b434186cd0002095c1ab835300fe47dc8008763013a129c4a08ebb1d9a190c42081128103000412b8c5100d20d4c052807fa0a620e44364069811a1a4c2eb800102ce174c12b85551fca1fa403f90531f86116c03481e10d26059c3418e8f145633ec677407f811a1a4c0b38683219604544d884a724c101e627b85db23ea107c040845280eb057404a406d89563f5a027c6ab0d5a492a01ec5410b4a065a01cca590b52295a016c6570b850036349800c803b17d41758693014e036a007c50509ca00742e684430a3a19b41aa8403007217bc2f88693007a285c3ed87fd1a2a0dc43eb87490fbe1da40d9840d0bda1c3c027835502ba0ccc016807502c22edc6ed8b930dea1bcc396800f01a2090419f402d8806104458f802d1bba2ba2027c40302ba0ccc23e826b009e146421b843b00f20584208839d005a038c0368ddd15c901e603c807f1bb62ed40db8bb080ff2e2c0db8b8480f3120c3798bb10192054a027c40306aa06a40d6807916a2013c8f386f302da003c068807524cd01e60ae815f02c201ac594808915e900f628e847d0a2200742218505155d00e627285050cda11f428e866514e61fb43c9852f155e05741358ab1087e14640d48aa502be058455180891541007601e801d00f2402401c4079940219542e5807913e500e61aa807f003a141405a87e90f7602dc32a85cb00f200e205bc003132502d61aa807f09ca1a4c3c180b522ce29ea01ec01d06aa139482583030abe1fa200ec389018a2724804835500fe203405b80c51416007401e8a18803b0d5427285050cda1a4c25080bd0f1e1fa429586bf0c161eec00e40bd8ee223b42bf85c91ecd02de1aa807f0c0e28b4544865500f2288a03fc4e50a0a1a4c03f80bc807b03141aa84e502ba0ccc349803d22ce1e143e580c701aa)) (q (ReplayFast.packedGroup 6 0x32000c0010661003645b8001800600043418653017617642a28f0d03c2009400683891b7a02bc1ce808d0d26008c02c8f3c801b0094010800300021a0c05d8f0d03c20014329808d14ea01c4349800d003222d407c80d909d2006c71380cd0046173c04985eb0bda45d411e8265015e3db445940238042001443f401b8d06000405d8f0d03e207e42ec805e801b000434180bb1e1a07c40fc80250bb2003453480f1020a0bdc45d88f90d9a13e400d400d8042000c000868301763c342a28e27004635540064023800a000c71380cd06f200943418071000202ec78681f103f200842a285d900463db441280970142202c0438a488047000c341800101763c340fc81f1004200940388e2706f20014066802700461bc435c8e1d02ce02343498a7503c2194c0578881012617ac8ba823d04ca21fa013c1f103f215142ec88f90c2227b475c84cd02b220944058aec804b000434180bb1e1a176405281f91501008600086830176026404f4001804a000c0208001098e0d9c052804701fa0082012c003000201040528555006100861b28602803f0014455401b806e1aea00ac015097e41ac75e40158442041404f4011800a0332007c005115900361bc804921f9002e454800580360044001800518d6007c109800b0c9a153452a82fa8017002c1958005003e003c50880030022463400d80e51e322c440068a0f055a31ac8ba8e63235e005450289cd18e621dc63a88570caa16bc02d803113f900568ba8e63235e0054502401f803600440018017a2ee468c10c400f8022000c00d8005201231aa002c0030022463400d86610d6e003c327864922f6005c002400f8d6e000c008918d001e087410c8017855a46b2007c01b06c61ab40018011231a039478c801700160cac0e782fd020a003c18391ff16c2480c3458977003e098409780070992023a00fc01b06c60d9400880031a76025c804821e801f00440e7802100360d8c1b2800301ca005c006800b0656007c0078e971a76025c10f900918ea2b62007c01b00060044072836306ca1ab48c68f19001a002c19589111226243c47b88210d16241400784c91211008600d836306ca1ab4001801101ca005c8c6800b065604ec6b8812d004209841838e97003d008666b8910803f005c0018011231a30ac1178bf4802f006c008800d000634dc6c88017004a01ac5a1401b801601a44a9800d129e0cac4a88011000640244a680cb054a252a00ac9cd01862442008c00d001600441158227060a005400d82c3189d006e00680110456088c0058305002a006c18482270006008456e8b77025a007c6f18e2706f1007e008822b044e002c184802116ee00341118305002a006c56e803b04120cac00185f3096a007c5054021801a0054161401b97da187c60182a1058900560058011060a088c115800d002a2fb430f80211805005612b800b00220c241828227045601a4001801504d209bc56e8c4f16ee2c5c098812d00362cf4037838117590056005801106120c141048069002a027c4a684b5099233844a989451292130c8cd8942802b002c0088309044e08ac0018363004e00543d88add025a2dda013c363001600441828227045600340548065189e04b477a82fb054619341e840118022017456e800d0006014c84f801100ba2b1c56e800d058609a4139800b065601a40018065004e254401991fe804f004402e800b047602a456e800d0086014c1618ac700d212d4264802d128a14644a489530a0a3092008c0690022009c04f84b50992254c4a289490a0a1444612402780222b54006800b0656000c013802901522da41bc8969034e427c1bf82d51c4e33dc60882af1c8604dc09d801318522f1c01584b5099240946df8c24805707840788101020a283c5088c750056407c2154029804e004456a800b0656000c0968e591c4e12d41bc91ff1831009e0088ad500160cac0018ba5004e04c40968bc71c4e2cd41bc815f183247fc42c813516d9009e0088ad500160cac00180a916d20de41ae82d51c4e33dc0e98fab1c6a0404078813b0026009c5e3834707a63094240852313d613244f1401f896e40e41ee92790e290046008802900160cac11c8235001a01a44a88a0f0b5e16a450880bb14161a4c00f806708163db418a89dd12222734721807280530034034802f046a00340058003005233dc5f68379058610a41b1812d060100a611c84c9096a00340058003099640243478cd70c921ab417d812d026e004c01480530086005428c803916cd00a6006800b16c62f041838c0b035e36fc607401180162b1c56e801100ca0c1c5608029001a01a41618053005a00be4a785a9070900b6139800303da07cc25a88e90de100a6008806515ba2b1c006800b065601a400182c312a22bdc8ff401195ba00340018062801b0044330800b0656000c78f8029098e00b44ee800d06ba0b54713804b248100b627f83cc801b002c1958f1f005200340da89a3000647fc8508857066a00b2006c00b06563c7c01490a118b6268c008800323fe215c36584c714221a4c0068a050596277401682c7029a0cd43e084fb0ea2360402789cc80530034005832b1e3e281432a8011142219bc3498661000627f401489dd005e0d9407e8fc31c86414c3d881e1059a0b648ff8035141631ac10485410b4a2ccc01e89eb096e) (ReplayFast.packedGroup 4 0x9626580068003003400880010066003401281b1000a00fc0088027006100960068011000200a401282fb0c9200bc019c4cb16f900be798800c805b001445c4029801a00bc000801116aa001401f802701fa04e43f1880b0026144c0168b7f00520e5446b4029801a141478f9009116a181401489e6805f001401388ae805317b45b54025804e0014008800116aa0d943f1851300510006012800d000a00fc008802705ca06c4000802f0063127c0a180e7005700ac457402f805e0032015c8b900161a7400f4001800a225c44c889d000222543a0807b0d3900960068027000a00fc0b38011004a00ac0068025005f132c53b4025801a0094002803f0022009c0168bc3001a009c002803f005a0c2400887e31016144c5b3848111ae3c7c80488b50c0a279c2f68c1a805b225c44c84a1112900960068e430c923cc40068027000a00fc0b38011004a00ae0158898804b009c00880050612003c2888025182d00ae44b8e4b113900a65bf8025001d00460018011001a132c0068cf71c4e01141b58f1903a23c2406b80290c221be48108cd680530dac8e08f18804f13240064025804a0d64467402589fa142446f402399c20032010c0a11a3900661ce8018803701b400640078006001a00cc4a100310006002800080331384128400d800a))) (q (q (ReplayFast.packedGroup 3 0x31c40d58cb280130034264800d096a002400690090022000400d82b9003e001445988b1012222d40f4805080233c7c00640018006003425a8013001a00041bc8e2701ce009c0028011097e00aa009c00d0002009c1bc8e27002600fc004c0050016007c25088ae80030034265800900021a3c66b86490d5a0bec0968d17014609fa004d009001900060068001004a00040088027093e00a400480970142008400b81c505c5005e07e89b31f850026006821f002e19d40044029801a001400080290022009c46f8f1f201222d410f88db230e31ac04b80a10bda2f6c1b281c480530034013803f000a00440d88031001a) (ReplayFast.packedGroup 2 0x400d801f005a10f42f380090026002c3228051003215b2012c005116500764448005112600744594021800a22c2006c0750019006e7eb800c802f1f9c00640138d220032008c4cb00190026347800c800f0034265800d201200240088005000600044598893012222d400385ed183e328c18483051722)) (q (ReplayFast.packedGroup 1 0x2400a800d02ce0c0c0104009800a229a001c003002e00040118025000a00b445a85ed00120084009805100161364007400b804a1684002801c8013) (ReplayFast.packedGroup 0 0x440118013002e001c001801b005a0004002801f004a01444b588b50886))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24826 : (runProg 6 (evenMask 217) (s24826,get4 s24826 0) p24826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4450 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R (R Z5638 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1919 u69 69) u109 109),Z7535,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u117 Z2863 117)⟩,⟨⟨Z291,(R Z5062 u84 84),Z291,Z291⟩,⟨Z1126,(R (R Z5836 u109 109) u127 127),Z1126,Z1126⟩,⟨Z2196,(R Z7798 u104 104),Z2196,Z2196⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z480 76),(R (R Z5236 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1340 u92 92),Z6946,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2404,Z3425⟩,⟨⟨Z700,(R (R Z5440 u32 32) u96 96),Z700,Z700⟩,⟨(R Z1605 u127 127),(R Z7263 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2634,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4924 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5726 u109 109),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z7628 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z5107 u84 84) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z6081 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R (R Z7844 u104 104) u116 116),Z2243,Z2243⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z526 76),(R Z5290 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1391 u92 92),(R (R Z7029 u104 104) u116 116),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2459,Z3498⟩,⟨⟨(R u71 Z739 71),(R (R Z5518 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),Z7298,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2667,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4973,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),Z5759,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2038,(R Z7683 u116 116),Z2038,Z2038⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z363 71),(R Z5145 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6751,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u100 (R u76 Z2283 76) 100),(R Z3233 u64 64)⟩,⟨⟨(R u76 Z594 76),(R (R Z5341 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1475,(R Z7156 u116 116),Z1475,Z1475⟩,(R u57 Z2509 57),Z3581⟩,⟨⟨(R u76 Z797 76),(R (R Z5599 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,Z7412,Z1757,Z1757⟩,(R (R u117 Z2767 117) u125 125),Z3837⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5006,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1088,Z5797,Z1088,Z1088⟩,⟨Z2140,(R Z7726 u104 104),Z2140,Z2140⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5178 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z6852,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2360 62),Z3359⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨(R u126 Z1536 126),Z7206,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2581,Z3645⟩,⟨⟨Z864,(R (R (R Z5617 u32 32) u96 96) u109 109),Z864,Z864⟩,⟨Z1817,Z7475,Z1817,Z1817⟩,(R u126 Z2812 126),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4463 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5644 u32 32) u96 96),Z926,Z926⟩,⟨Z1928,Z7574,Z1928,Z1928⟩,Z2879⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5075 u32 32) u84 84) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),(R Z5846 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R (R Z7825 u104 104) u116 116),Z2212,Z2212⟩,(R Z3092 u64 64)⟩,⟨⟨Z484,(R (R Z5240 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1349 28),Z6956,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2413,Z3441⟩,⟨⟨Z704,Z5457,Z704,Z704⟩,⟨(R u65 Z1689 65),(R Z7276 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2652,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4939 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R Z5737 u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),(R Z7632 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z334,(R (R (R Z5117 u32 32) u84 84) u96 96),Z334,Z334⟩,⟨(R u71 Z1171 71),Z6435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2269,(R Z7851 u116 116),Z2269,Z2269⟩,(R u126 Z3201 126)⟩,⟨⟨Z545,Z5310,Z545,Z545⟩,⟨(R u28 Z1398 28),(R Z7048 u104 104),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2472,Z3521⟩,⟨⟨(R u71 Z746 71),Z5536,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1741 100),(R Z7348 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2673,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4981 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5768,Z1054,Z1054⟩,⟨Z2083,(R Z7700 u104 104),Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R Z5151 u84 84),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u96 96),Z6802,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u76 Z2287 76),(R u126 Z3302 126)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5345 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1497 u125 125),Z7169,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2542 121),Z3589⟩,⟨⟨(R u1 Z814 1),(R (R Z5603 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z7423,Z1779,Z1779⟩,Z2772,Z3859⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5015,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1103,(R Z5806 u127 127),Z1103,Z1103⟩,⟨Z2159,(R Z7732 u116 116),Z2159,Z2159⟩,(R u57 Z3022 57)⟩,⟨⟨Z459,(R Z5184 u84 84),Z459,Z459⟩,⟨(R u28 Z1291 28),(R Z6875 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u62 Z2367 62),Z3376⟩,⟨⟨Z675,(R Z5390 u109 109),Z675,Z675⟩,⟨(R Z1547 u96 96),(R Z7225 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2596,Z3677⟩,⟨⟨Z882,(R (R Z5622 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 Z1859 100),Z7485,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2818 126),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4905 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R (R (R Z5652 u32 32) u96 96) u127 127),Z954,Z954⟩,⟨Z1950,(R Z7586 u116 116),Z1950,Z1950⟩,Z2888⟩,⟨⟨(R u7 Z317 7),(R Z5088 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2232,(R Z7830 u116 116),Z2232,Z2232⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z493,(R (R Z5245 u32 32) u96 96),Z493,Z493⟩,⟨Z1381,(R Z6980 u116 116),Z1381,Z1381⟩,(R (R Z2448 u109 109) u127 127),Z3458⟩,⟨⟨(R u7 Z713 7),(R Z5486 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z7283 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4945,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5745,Z982,Z982⟩,⟨(R u7 Z1996 7),Z7640,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z6685 u104 104),Z1182,Z1182⟩,Z2274,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z577 76),Z5318,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z7073,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,(R Z2480 u64 64),Z3531⟩,⟨⟨Z758,(R Z5560 u109 109),Z758,Z758⟩,⟨(R u100 Z1749 100),(R Z7378 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2681,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4985 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),Z5777,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2099 57),(R Z7713 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z401 1),(R Z5159 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z6809,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2318,Z3328⟩,⟨⟨Z631,(R (R Z5350 u32 32) u96 96),Z631,Z631⟩,⟨(R u62 Z1507 62),(R Z7183 u104 104),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 (R u117 Z2550 117) 121),Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5608 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z7443,Z1791,Z1791⟩,(R u62 Z2789 62),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5815 u127 127),Z1109,Z1109⟩,⟨Z2171,(R Z7787 u104 104),Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5195 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1313,Z6905,Z1313,Z1313⟩,(R u126 Z2390 126),Z3385⟩,⟨⟨Z679,(R (R Z5418 u32 32) u96 96),Z679,Z679⟩,⟨Z1569,(R Z7236 u116 116),Z1569,Z1569⟩,(R Z2610 u116 116),Z3708⟩,⟨⟨Z899,(R (R (R Z5626 u32 32) u96 96) u109 109),Z899,Z899⟩,⟨(R (R u100 Z1868 100) u116 116),Z7497,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2834,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4914 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5715,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1973 u104 104),(R Z7603 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5095 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2239,Z7837,Z2239,Z2239⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z518 u12 12),Z5266,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,Z7005,Z1387,Z1387⟩,(R Z2452 u127 127),Z3472⟩,⟨⟨(R u7 Z720 7),(R (R Z5512 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z7288 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2662 u116 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4955,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z988 28),Z5754,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2019 71),Z7669,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),(R Z6710 u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u76 Z2278 76),(R u126 Z3209 126)⟩,⟨⟨(R u76 Z585 76),Z5325,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z7119,Z1461,Z1461⟩,(R Z2504 u104 104),Z3564⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5579,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1753 100),(R (R Z7390 u104 104) u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u117 Z2758 117),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5793 u109 109),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z7718 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z421 65),(R (R Z5170 u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z6830,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 Z2351 62),Z3352⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5367,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u62 Z1519 62),(R Z7200 u116 116),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2563,Z3620⟩,⟨⟨(R u65 Z851 65),(R (R Z5612 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),(R Z7459 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u126 (R u117 Z2803 117) 126),Z3874⟩⟩,⟨⟨⟨Z269,Z5049,Z269,Z269⟩,⟨Z1119,(R Z5821 u109 109),Z1119,Z1119⟩,⟨Z2187,Z7791,Z2187,Z2187⟩,(R u121 Z3048 121)⟩,⟨⟨Z476,(R Z5227 u109 109),Z476,Z476⟩,⟨(R Z1336 u92 92),Z6920,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R Z2396 u109 109),Z3413⟩,⟨⟨Z689,(R (R (R Z5435 u32 32) u96 96) u109 109),Z689,Z689⟩,⟨(R (R Z1601 u96 96) u127 127),Z7247,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2619,Z3716⟩,⟨⟨Z910,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z910,Z910⟩,⟨(R Z1894 u53 53),(R Z7510 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2854 117),(R (R Z4319 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4451 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z5640 u32 32) u96 96),Z915,Z915⟩,⟨Z1924,(R Z7537 u116 116),Z1924,Z1924⟩,(R u117 Z2864 117)⟩,⟨⟨Z292,(R Z5066 u84 84),Z292,Z292⟩,⟨Z1127,(R (R Z5837 u109 109) u127 127),Z1127,Z1127⟩,⟨Z2198,(R Z7817 u116 116),Z2198,Z2198⟩,Z3071⟩,⟨⟨(R u76 Z481 76),(R (R Z5237 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,Z6948,Z1341,Z1341⟩,Z2405,Z3427⟩,⟨⟨Z701,(R (R Z5441 u32 32) u96 96),Z701,Z701⟩,⟨Z1659,Z7264,Z1659,Z1659⟩,Z2635,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4931,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z972 28),(R Z5730 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1984 7),Z7629,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z331 71),(R Z5113 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z6149 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z7845 u104 104),Z2245,Z2245⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z529 76),(R Z5297 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u92 92),(R Z7032 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2461,Z3501⟩,⟨⟨(R u71 Z740 71),(R (R Z5519 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1736 u36 36),Z7328,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2668,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4974,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),(R Z5761 u109 109),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2044,Z7684,Z2044,Z2044⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z365 71),(R Z5146 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6775,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u76 Z2284 76),(R Z3234 u64 64)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5342 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1487,(R (R Z7165 u104 104) u116 116),Z1487,Z1487⟩,(R u121 Z2535 121),Z3583⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1758,Z7414,Z1758,Z1758⟩,(R (R u117 Z2769 117) u125 125),Z3840⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5010,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1098,Z5799,Z1098,Z1098⟩,⟨Z2151,(R Z7728 u116 116),Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z431 65),(R Z5180 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z6854 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2362 62),Z3372⟩,⟨⟨Z657,Z5379,Z657,Z657⟩,⟨(R u126 Z1544 126),Z7216,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2582,Z3647⟩,⟨⟨Z875,(R (R Z5618 u32 32) u96 96),Z875,Z875⟩,⟨(R u100 Z1846 100),(R (R Z7481 u104 104) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z2813 126),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5645 u32 32) u96 96),Z938,Z938⟩,⟨Z1931,Z7579,Z1931,Z1931⟩,Z2881⟩,⟨⟨(R Z296 u69 69),(R (R Z5080 u84 84) u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),Z5850,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z7826 u104 104),Z2213,Z2213⟩,(R Z3118 u116 116)⟩,⟨⟨Z485,(R (R Z5241 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1350 28),(R Z6957 u116 116),(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2423,Z3446⟩,⟨⟨Z705,Z5458,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z7278 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2655,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4941,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z979 28),Z5740,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1992 7),Z7634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z6527 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2270 100),(R Z7852 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z573 76),(R Z5312 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1403 28),(R Z7051 u116 116),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2475 u64 64),Z3522⟩,⟨⟨(R u71 Z748 71),Z5540,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z7350,Z1743,Z1743⟩,Z2675,Z3800⟩⟩,⟨⟨⟨Z87,(R (R Z4982 u32 32) u96 96),Z87,Z87⟩,⟨(R u117 Z1056 117),Z5769,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2086 57),Z7701,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R Z5155 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6804 u116 116),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u100 (R u76 Z2288 76) 100),(R u126 Z3304 126)⟩,⟨⟨Z599,(R (R Z5346 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z7172 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 (R u117 Z2544 117) 121),Z3591⟩,⟨⟨(R u1 Z817 1),(R (R Z5605 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),(R Z7439 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 Z2783 62),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5809,Z1105,Z1105⟩,⟨Z2160,(R Z7777 u104 104),Z2160,Z2160⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z461 u12 12),(R Z5185 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1299 28),(R Z6879 u116 116),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u62 Z2368 62),Z3378⟩,⟨⟨Z676,Z5398,Z676,Z676⟩,⟨Z1553,Z7226,Z1553,Z1553⟩,Z2605,Z3689⟩,⟨⟨Z885,(R (R Z5623 u32 32) u96 96),Z885,Z885⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7488 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2825,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z956,(R Z5709 u109 109),Z956,Z956⟩,⟨Z1957,Z7597,Z1957,Z1957⟩,Z2890⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2236,Z7831,Z2236,Z2236⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z6983,Z1384,Z1384⟩,(R Z2449 u109 109),Z3469⟩,⟨⟨(R u7 Z714 7),Z5497,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z7284 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2659,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z984 28),Z5750,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),(R Z7641 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z6690,Z1195,Z1195⟩,(R u76 Z2275 76),(R u126 Z3206 126)⟩,⟨⟨(R u76 Z579 76),Z5321,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,Z7098,Z1447,Z1447⟩,(R Z2501 u104 104),Z3546⟩,⟨⟨Z773,(R (R Z5565 u109 109) u127 127),Z773,Z773⟩,⟨(R u100 Z1750 100),(R Z7381 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2684,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4986 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),Z5781,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2112 121),Z7714,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z402 1),(R Z5160 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),Z6814,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2319,Z3335⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5351 u32 32) u96 96) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1509 62),(R Z7186 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 (R u117 Z2551 117) 121),Z3609⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),(R Z7456 u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 Z2790 62),Z3866⟩⟩,⟨⟨⟨Z247,Z5036,Z247,Z247⟩,⟨Z1113,(R Z5816 u127 127),Z1113,Z1113⟩,⟨Z2183,(R Z7788 u104 104),Z2183,Z2183⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z470 76),Z5206,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1319,Z6906,Z1319,Z1319⟩,(R u126 Z2391 126),Z3386⟩,⟨⟨Z680,(R (R Z5432 u32 32) u96 96),Z680,Z680⟩,⟨(R Z1574 u32 32),(R Z7243 u104 104),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2611,Z3710⟩,⟨⟨Z907,(R (R (R Z5627 u32 32) u96 96) u109 109),Z907,Z907⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z7499 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R Z2848 u53 53),(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4915 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5716 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u104 104),Z7604,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z5100 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5868 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2240,(R Z7838 u116 116),Z2240,Z2240⟩,(R u62 Z3183 62)⟩,⟨⟨(R u76 Z522 76),Z5272,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1388 u92 92),(R Z7017 u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2453 u109 109) u127 127),Z3475⟩,⟨⟨(R u7 Z722 7),(R (R Z5514 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z7289,Z1706,Z1706⟩,(R Z2663 u116 116),Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4958 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z990 28),Z5755,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2021 71),(R Z7671 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z344 7),(R Z5138 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),Z6717,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u100 Z2279 100),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 Z587 76),(R Z5326 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1469,(R Z7123 u104 104),Z1469,Z1469⟩,(R Z2505 u104 104),Z3566⟩,⟨⟨(R u76 Z785 76),Z5584,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1754 100),(R Z7393 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u117 Z2761 117),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5794 u109 109),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7723 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z422 65),(R Z5173 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z6835,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2354 62),Z3353⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5370,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u62 Z1520 62),Z7202,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2570,Z3633⟩,⟨⟨(R u65 Z853 65),(R (R Z5614 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),Z7460,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 (R u117 Z2806 117) 126),Z3875⟩⟩,⟨⟨⟨Z287,Z5054,Z287,Z287⟩,⟨Z1123,(R Z5826 u109 109),Z1123,Z1123⟩,⟨Z2188,(R Z7792 u116 116),Z2188,Z2188⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z477 76),Z5229,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1337 u92 92),Z6923,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2401,Z3415⟩,⟨⟨Z692,(R (R Z5436 u32 32) u96 96),Z692,Z692⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7260 u104 104),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2620,Z3718⟩,⟨⟨(R Z911 u84 84),(R (R Z5632 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1897 u53 53),Z7513,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2855 117),(R (R Z4430 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4461 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R (R Z5641 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1926,(R Z7558 u104 104),Z1926,Z1926⟩,(R Z2876 u127 127)⟩,⟨⟨Z293,(R Z5070 u84 84),Z293,Z293⟩,⟨Z1128,Z5841,Z1128,Z1128⟩,⟨Z2207,(R Z7818 u104 104),Z2207,Z2207⟩,(R u28 Z3080 28)⟩,⟨⟨(R u76 Z482 76),(R (R Z5238 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),Z6950,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2407,Z3428⟩,⟨⟨Z702,(R (R (R Z5442 u32 32) u96 96) u127 127),Z702,Z702⟩,⟨(R u1 Z1663 1),(R Z7273 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2637,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4932,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z5733,Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z7630 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z5114 u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z6273 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R (R Z7848 u104 104) u116 116),Z2248,Z2248⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z535,Z5300,Z535,Z535⟩,⟨Z1393,Z7033,Z1393,Z1393⟩,Z2463,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1739 100),(R Z7330 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2670,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4977,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R Z5762 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2053 u36 36),(R Z7687 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z366 71),(R Z5148 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),Z6789,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u100 Z2285 100),(R Z3235 u64 64)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5343 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1495 u125 125),(R Z7166 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 (R u117 Z2538 117) 121),Z3585⟩,⟨⟨(R Z808 u96 96),(R (R Z5601 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1763,Z7419,Z1763,Z1763⟩,(R (R u117 Z2770 117) u125 125),Z3854⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5011 u127 127),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1101,Z5800,Z1101,Z1101⟩,⟨Z2154,Z7729,Z2154,Z2154⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R Z5181 u84 84),Z436,Z436⟩,⟨Z1288,(R Z6864 u104 104),Z1288,Z1288⟩,(R u62 Z2364 62),Z3373⟩,⟨⟨Z663,Z5380,Z663,Z663⟩,⟨(R u126 Z1545 126),Z7223,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2584,Z3651⟩,⟨⟨Z877,(R (R Z5619 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1848 100),(R Z7482 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2815 126),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R (R (R Z5646 u32 32) u96 96) u127 127),Z940,Z940⟩,⟨Z1948,Z7584,Z1948,Z1948⟩,Z2884⟩,⟨⟨(R Z297 u69 69),(R Z5085 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),(R Z5851 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2217,(R Z7828 u116 116),Z2217,Z2217⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z486,(R (R Z5242 u32 32) u96 96),Z486,Z486⟩,⟨Z1378,Z6967,Z1378,Z1378⟩,Z2432,Z3447⟩,⟨⟨(R u7 Z707 7),Z5479,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z7279,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2656,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4942,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z5741,Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z7638 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z6645 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2272 76),(R u126 Z3203 126)⟩,⟨⟨(R u76 Z574 76),(R (R Z5314 u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1409 28),Z7059,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2477 u64 64),Z3524⟩,⟨⟨(R u71 Z749 71),(R Z5543 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z7351 u116 116),Z1744,Z1744⟩,Z2677,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),Z5771,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2089 57),Z7702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5156 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z6806,Z1235,Z1235⟩,Z2310,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z609,(R (R Z5347 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1499 u125 125),Z7173,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2547 121),Z3593⟩,⟨⟨(R u1 Z823 1),(R (R Z5606 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),Z7440,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 Z2786 62),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5810 u127 127),Z1107,Z1107⟩,⟨Z2161,(R Z7780 u116 116),Z2161,Z2161⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z464 u12 12),(R Z5190 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1300 28),Z6892,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u126 Z2386 126),Z3382⟩,⟨⟨Z677,Z5405,Z677,Z677⟩,⟨Z1566,Z7227,Z1566,Z1566⟩,(R Z2607 u116 116),Z3696⟩,⟨⟨Z895,(R (R (R Z5624 u32 32) u96 96) u127 127),Z895,Z895⟩,⟨(R (R u100 Z1866 100) u104 104),Z7490,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2830,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4910 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5710,Z958,Z958⟩,⟨(R Z1971 u104 104),Z7601,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2897⟩,⟨⟨(R u71 Z320 71),(R Z5092 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5860,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2237,(R Z7832 u116 116),Z2237,Z2237⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z515 u12 12),Z5262,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,Z6988,Z1385,Z1385⟩,(R (R Z2450 u109 109) u127 127),Z3470⟩,⟨⟨(R u7 Z716 7),(R (R Z5510 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z7285 u104 104) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2660 u116 116),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4949,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z985 28),(R Z5752 u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2016 71),(R Z7655 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R Z6694 u116 116),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u100 Z2276 100),(R u126 Z3207 126)⟩,⟨⟨(R u76 Z581 76),Z5322,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1455,(R Z7105 u116 116),Z1455,Z1455⟩,(R Z2502 u104 104),Z3547⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5570,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1751 100),(R Z7383 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2689 u36 36),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4988 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5786,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),(R Z7716 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z415 65),(R Z5162 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z6816 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2320,Z3337⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5363,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 Z1510 62),Z7193,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2560,Z3611⟩,⟨⟨(R u65 Z847 65),(R (R Z5610 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z7457,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 Z2792 62),Z3868⟩⟩,⟨⟨⟨Z267,Z5040,Z267,Z267⟩,⟨Z1114,(R Z5818 u109 109),Z1114,Z1114⟩,⟨Z2185,(R (R Z7789 u104 104) u116 116),Z2185,Z2185⟩,(R u121 Z3046 121)⟩,⟨⟨Z472,(R (R Z5209 u32 32) u96 96),Z472,Z472⟩,⟨Z1322,(R Z6912 u104 104),Z1322,Z1322⟩,(R u126 Z2393 126),Z3388⟩,⟨⟨Z683,(R (R Z5433 u32 32) u96 96),Z683,Z683⟩,⟨Z1590,Z7244,Z1590,Z1590⟩,(R Z2612 u116 116),Z3713⟩,⟨⟨Z908,(R (R (R Z5629 u32 32) u96 96) u109 109),Z908,Z908⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7503,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R Z2849 u53 53),(R (R Z4317 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4919 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5723,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,Z7615,Z1975,Z1975⟩,Z2908⟩,⟨⟨(R u71 Z328 71),(R (R Z5101 u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z6057,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2241,Z7839,Z2241,Z2241⟩,(R u62 Z3190 62)⟩,⟨⟨(R u76 Z523 76),(R Z5276 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1389 u92 92),(R Z7020 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2454,Z3489⟩,⟨⟨(R u71 Z733 71),(R (R Z5515 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z7290 u116 116),Z1712,Z1712⟩,(R Z2664 u116 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4959,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5756,Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z7674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z361 71),(R Z5141 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z6718,Z1212,Z1212⟩,(R u76 Z2281 76),Z3231⟩,⟨⟨(R u76 Z590 76),(R (R Z5327 u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1470,(R Z7126 u116 116),Z1470,Z1470⟩,(R Z2506 u104 104),Z3568⟩,⟨⟨(R u76 Z791 76),(R Z5586 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1755,(R Z7406 u104 104),Z1755,Z1755⟩,(R u117 Z2764 117),Z3831⟩⟩,⟨⟨⟨Z141,(R Z5004 u109 109),Z141,Z141⟩,⟨Z1082,(R (R Z5795 u109 109) u127 127),Z1082,Z1082⟩,⟨(R Z2131 u109 109),(R Z7724 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z5176 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z6837 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2356 62),Z3355⟩,⟨⟨Z652,Z5373,Z652,Z652⟩,⟨(R u126 Z1533 126),Z7203,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2572,Z3635⟩,⟨⟨(R u65 Z856 65),(R (R Z5615 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1799 100),Z7470,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 (R u117 Z2807 117) 126),Z3876⟩⟩,⟨⟨⟨Z288,(R Z5056 u127 127),Z288,Z288⟩,⟨Z1124,(R Z5830 u109 109),Z1124,Z1124⟩,⟨Z2189,Z7793,Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z478 76),Z5230,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1338 u92 92),Z6937,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2402,Z3422⟩,⟨⟨Z693,(R (R Z5437 u32 32) u96 96),Z693,Z693⟩,⟨(R (R Z1603 u96 96) u127 127),Z7261,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2623,Z3719⟩,⟨⟨(R Z912 u84 84),(R (R Z5636 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u117 Z1900 117),Z7518,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2857,(R (R Z4434 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4462 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R (R (R Z5642 u32 32) u96 96) u127 127),Z917,Z917⟩,⟨Z1927,(R Z7562 u116 116),Z1927,Z1927⟩,Z2878⟩,⟨⟨(R Z294 u69 69),(R Z5071 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,Z5845,Z1129,Z1129⟩,⟨Z2210,(R Z7821 u116 116),Z2210,Z2210⟩,(R u28 Z3091 28)⟩,⟨⟨Z483,(R (R (R Z5239 u32 32) u96 96) u109 109),Z483,Z483⟩,⟨(R u28 Z1347 28),Z6955,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2409,Z3430⟩,⟨⟨Z703,(R Z5456 u109 109),Z703,Z703⟩,⟨(R u1 Z1672 1),Z7274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2651,Z3739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z975 28),Z5736,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1987 7),Z7631,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1169 71),Z6433,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z7849 u116 116),Z2254,Z2254⟩,(R u126 Z3200 126)⟩,⟨⟨Z538,Z5301,Z538,Z538⟩,⟨(R u28 Z1396 28),(R Z7036 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2465,Z3519⟩,⟨⟨(R u71 Z745 71),(R Z5534 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1740 100),(R Z7341 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2671,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4980 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R Z5766 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2055 u36 36),Z7697,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z368 71),(R Z5150 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),Z6793,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u100 (R u76 Z2286 76) 100),(R u126 Z3301 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1496 u125 125),(R Z7168 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2541 121),Z3586⟩,⟨⟨Z811,(R (R Z5602 u32 32) u96 96),Z811,Z811⟩,⟨Z1765,(R Z7421 u116 116),Z1765,Z1765⟩,(R (R u117 Z2771 117) u125 125),Z3858⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5014,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1102,Z5805,Z1102,Z1102⟩,⟨Z2157,(R Z7730 u116 116),Z2157,Z2157⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,(R (R Z5182 u84 84) u127 127),Z440,Z440⟩,⟨(R u28 Z1290 28),(R Z6874 u104 104),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u62 Z2365 62),Z3375⟩,⟨⟨Z667,Z5383,Z667,Z667⟩,⟨(R u126 Z1546 126),Z7224,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2586,Z3670⟩,⟨⟨Z879,(R (R Z5620 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1853 100),(R Z7484 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2816 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4904 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5650 u32 32) u96 96),Z941,Z941⟩,⟨Z1949,Z7585,Z1949,Z1949⟩,Z2885⟩,⟨⟨(R Z298 u69 69),(R Z5086 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5852 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,Z7829,Z2226,Z2226⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z491,(R (R Z5244 u32 32) u96 96),Z491,Z491⟩,⟨Z1379,Z6978,Z1379,Z1379⟩,Z2434,Z3456⟩,⟨⟨(R u7 Z710 7),(R Z5481 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z7281 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2657,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4944 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z981 28),(R Z5742 u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1995 7),Z7639,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z6677 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2273 100),(R u126 Z3204 126)⟩,⟨⟨(R u76 Z576 76),Z5317,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z7066 u116 116),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,(R Z2478 u64 64),Z3525⟩,⟨⟨(R u71 Z751 71),Z5549,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z7366,Z1746,Z1746⟩,Z2679,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4984 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),Z5772,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2095 57),(R Z7703 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),(R Z5158 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z6807,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2316,Z3326⟩,⟨⟨Z620,(R (R Z5349 u32 32) u96 96),Z620,Z620⟩,⟨Z1500,Z7179,Z1500,Z1500⟩,(R u121 Z2548 121),Z3595⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R Z7442 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 Z2787 62),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5814,Z1108,Z1108⟩,⟨Z2162,Z7783,Z2162,Z2162⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z467 76),(R (R Z5192 u84 84) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1302 28),Z6903,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 Z2388 126),Z3384⟩,⟨⟨Z678,Z5415,Z678,Z678⟩,⟨Z1568,(R Z7233 u104 104),Z1568,Z1568⟩,(R Z2608 u116 116),Z3707⟩,⟨⟨Z897,(R (R (R Z5625 u32 32) u96 96) u109 109),Z897,Z897⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z7492,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2833,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4911 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5712,Z961,Z961⟩,⟨(R Z1972 u104 104),Z7602,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z5093 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5862 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2238,(R (R Z7835 u104 104) u116 116),Z2238,Z2238⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z517 u12 12),Z5265,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,(R Z6990 u116 116),Z1386,Z1386⟩,(R (R Z2451 u109 109) u127 127),Z3471⟩,⟨⟨(R u7 Z719 7),(R (R Z5511 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z7286 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2661 u116 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4953 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z987 28),(R Z5753 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2018 71),Z7656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,(R Z6695 u116 116),Z1205,Z1205⟩,(R u100 (R u76 Z2277 76) 100),(R u126 Z3208 126)⟩,⟨⟨(R u76 Z583 76),Z5324,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1459,(R Z7116 u116 116),Z1459,Z1459⟩,Z2503,Z3550⟩,⟨⟨(R Z780 u12 12),Z5575,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1752 100),(R Z7389 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u117 Z2757 117),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4989 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5791 u109 109),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z7717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5164 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z6825,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2348,Z3351⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5366,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u62 Z1518 62),Z7198,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2561,Z3613⟩,⟨⟨(R u65 Z849 65),(R (R Z5611 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),Z7458,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 (R u117 Z2800 117) 126),Z3873⟩⟩,⟨⟨⟨Z268,(R Z5041 u127 127),Z268,Z268⟩,⟨Z1116,(R Z5820 u109 109),Z1116,Z1116⟩,⟨Z2186,(R Z7790 u104 104),Z2186,Z2186⟩,(R u121 Z3047 121)⟩,⟨⟨Z473,(R (R Z5222 u32 32) u96 96),Z473,Z473⟩,⟨Z1331,(R Z6915 u116 116),Z1331,Z1331⟩,(R u126 Z2394 126),Z3390⟩,⟨⟨Z685,(R (R Z5434 u32 32) u96 96),Z685,Z685⟩,⟨Z1591,(R Z7246 u116 116),Z1591,Z1591⟩,Z2613,Z3715⟩,⟨⟨Z909,(R (R (R Z5630 u32 32) u96 96) u109 109),Z909,Z909⟩,⟨Z1871,Z7508,Z1871,Z1871⟩,(R u117 Z2852 117),(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4921,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5725 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1976 u104 104),(R Z7623 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2913⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6059,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z7842 u116 116),Z2242,Z2242⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z525 76),Z5283,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1390 u92 92),(R Z7028 u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2455,Z3495⟩,⟨⟨(R u71 Z736 71),(R (R Z5516 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R Z7292 u116 116),Z1729,Z1729⟩,Z2665,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4966 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5758,Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R (R Z7680 u104 104) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z362 71),(R Z5142 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z6727,Z1224,Z1224⟩,(R u100 Z2282 100),(R Z3232 u64 64)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5332 u109 109),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1472,(R Z7143 u116 116),Z1472,Z1472⟩,Z2507,Z3570⟩,⟨⟨(R u76 Z795 76),(R (R Z5598 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1756,Z7408,Z1756,Z1756⟩,(R (R u117 Z2766 117) u125 125),Z3833⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5005,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1083,Z5796,Z1083,Z1083⟩,⟨Z2136,(R (R Z7725 u104 104) u116 116),Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5177 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z6848,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2358 62),Z3357⟩,⟨⟨Z653,Z5375,Z653,Z653⟩,⟨(R u126 Z1535 126),Z7204,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2579,Z3644⟩,⟨⟨Z859,(R (R (R Z5616 u32 32) u96 96) u127 127),Z859,Z859⟩,⟨Z1805,(R Z7472 u116 116),Z1805,Z1805⟩,(R u126 Z2809 126),Z3877⟩⟩,⟨⟨⟨Z290,(R (R (R Z5060 u32 32) u84 84) u96 96),Z290,Z290⟩,⟨Z1125,(R (R Z5831 u109 109) u127 127),Z1125,Z1125⟩,⟨Z2194,(R Z7796 u116 116),Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z479 76),Z5233,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1339,Z6942,Z1339,Z1339⟩,Z2403,Z3424⟩,⟨⟨Z699,(R (R Z5438 u32 32) u96 96),Z699,Z699⟩,⟨(R (R Z1604 u96 96) u127 127),Z7262,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2632,Z3722⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5637 u32 32) u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),(R Z7520 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2858,(R (R Z4442 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24826 ok24826)
