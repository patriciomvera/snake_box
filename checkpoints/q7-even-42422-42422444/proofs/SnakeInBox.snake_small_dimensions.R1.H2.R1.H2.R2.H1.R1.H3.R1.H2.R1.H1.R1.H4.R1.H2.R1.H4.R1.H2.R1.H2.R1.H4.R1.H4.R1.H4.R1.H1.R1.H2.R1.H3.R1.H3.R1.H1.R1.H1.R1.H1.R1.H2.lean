import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 7822257251347178405932) (lf 12819095707) (lf 12819095707)) (node (lf 105015575691422) (lf 5460866824533992112136) (lf 105015575691422) (lf 105015575691422)) (lf 7181459523)) (node (node (lf 1155085) (lf 1035927978913873974) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 125356405981236) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979623499) (lf 8191210129628363997196) (lf 58829979623499) (lf 58829979623499)) (lf 15906676941)) (node (node (lf 1220629) (lf 8486457120597125791768) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 8855355991966666555450) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 8191210140623480274976) (lf 48933972254741) (lf 48933972254741)) (lf 2097401)) (node (node (lf 119307280507029) (lf 8412724189696705167388) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499283) (lf 8412724221582542372950) (lf 1499283) (lf 1499283)) (node (lf 52232909840411) (lf 1071965570348154950) (lf 52232909840411) (lf 52232909840411)) (lf 3326247))) (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 9150593961442522431532) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 7969714090555602108424) (lf 13624729795) (lf 13624729795)) (lf 57731273482311)) (node (node (lf 918828892453732493) (lf 15435874315) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8486322024707362447494) (lf 7822338321638029361206) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 7969849205141493235732) (lf 1679437) (lf 1679437)) (lf 131407411994799)) (node (node (lf 99516071190661) (lf 9150611964845915668504) (lf 99516071190661) (lf 99516071190661)) (node (lf 1433647) (lf 9150639005135377612858) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 7969849213937586257956) (lf 48934106488855) (lf 48934106488855)) (lf 141303889133792)) (node (node (lf 85232590957989897410068490) (lf 6862963506918730334248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282290327) (lf 9150639022727563657306) (lf 12282290327) (lf 12282290327)) (lf 15101305045) (lf 3227961))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 8043600170231632674868) (lf 1351843) (lf 1351843)) (node (lf 15369543813) (lf 6493920523659648335884) (lf 15369543813) (lf 15369543813)) (lf 66528037642343)) (node (node (lf 1695879) (lf 92369177608216) (lf 1695879) (lf 1695879)) (node (lf 57727112224777) (lf 116560447045686) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097415308) (lf 7010555464011580047382) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192107185)) (node (node (lf 84023517438318590189256710) (lf 8633850931400998748188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 8634112166567665778764) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 8781505956480817807402) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 18143888187405) (lf 8633895973994342301736) (lf 18143888187405) (lf 18143888187405)) (node (lf 991257) (lf 131956428636256) (lf 991257) (lf 991257)) (lf 123710025195679) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413531813) (lf 8855392017465150701620) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 7010456379322219577356) (lf 15503909063) (lf 15503909063)) (lf 13355992209000575352874)) (node (node (lf 10805715085) (lf 8264961083723387158552) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 9150593966940080570422) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1071939182069088278) (lf 16040714439) (lf 16040714439)) (lf 13651140118578578866258)) (node (node (lf 1677910037) (lf 8855256896282189807644) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 8412724220483030745172) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930391) (lf 8781541996272953114686) (lf 136904298930391) (lf 136904298930391)) (lf 3293467)) (node (node (lf 1302559) (lf 6862999537914772619308) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 666609718516678668) (lf 499765) (lf 499765)) (lf 1585320401457315872) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 8855274919476792344620) (lf 14966841503) (lf 14966841503)) (node (lf 4228259873) (lf 5534689829625983565832) (lf 4228259873) (lf 4228259873)) (lf 57731139018789)) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120682653817520134) (lf 128654940913716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 5903633724897170210836) (lf 113813212455107) (lf 113813212455107)) (lf 62129856929895)) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068316686594672508940) (lf 9150539925943575281722) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12544308434414017740820) (lf 1071944679627030560) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1007707)) (node (node (lf 119307817394325) (lf 8855464061865049227292) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557072917) (lf 8486529212276024311894) (lf 3557072917) (lf 3557072917)) (node (lf 122610379350219) (lf 1071978764487688286) (lf 122610379350219) (lf 122610379350219)) (lf 3309867))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 725166411895472272) (lf 125355869110316) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11953940561512599404548) (lf 8191210127429340741640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273252903)) (node (node (lf 647185) (lf 6715317487938654404632) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 8412634131997808754742) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 909808493958610964) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317913600174)) (node (node (lf 117108525670533) (lf 9150620972045170425880) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449485359) (lf 9150539935839179931724) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7231979452087373643814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 120409073885339) (lf 7896017203845363302440) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421721) (lf 136354072559706) (lf 3691421721) (lf 3691421721)) (lf 14832803997) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8633895980591412068404) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7453151215494289850380) (lf 1630279) (lf 1630279)) (lf 66527500738601)) (node (node (lf 927837191354318982) (lf 8412490000317058220056) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7046766601) (lf 8634040096878999814198) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 855766397941694486) (lf 6376005711) (lf 6376005711)) (lf 132507124990128)) (node (node (lf 100615582834835) (lf 7527082315773431414812) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 9150639015030982262860) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 7969849220534656024624) (lf 53332287348761) (lf 53332287348761)) (lf 3260687)) (node (node (lf 10478020867438799912972) (lf 102265856147496) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638576050203) (lf 9150639028225121796196) (lf 34638576050203) (lf 34638576050203)) (lf 122610245099679) (lf 3293511))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229469349) (lf 8412679166894570913844) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 7010501415318493364236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857723322570)) (node (node (lf 11879587985) (lf 8855256894083166552088) (lf 11879587985) (lf 11879587985)) (node (lf 129204361732267) (lf 8855464076158700388406) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 855768598575562778) (lf 62128917192721) (lf 62128917192721)) (lf 958517)) (node (node (lf 1677910025) (lf 7822257242551085383708) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833297) (lf 8486529211176512684116) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043033) (lf 909831585313407038) (lf 136903762043033) (lf 136903762043033)) (lf 3490077)) (node (node (lf 6375612447) (lf 8855247897879028072492) (lf 6375612447) (lf 6375612447)) (node (lf 4094074909) (lf 738667312957390860) (lf 4094074909) (lf 4094074909)) (lf 123710025179297) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 2214830105) (lf 8412670155297269645356) (lf 2214830105) (lf 2214830105)) (node (lf 1441185969645944864) (lf 5903633718300100444168) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 13134604255219358924836)) (node (node (lf 112711552868493) (lf 1008923973335646294) (lf 112711552868493) (lf 112711552868493)) (node (lf 127004935774371) (lf 7527109351664846848054) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314784459) (lf 6493974571253223391252) (lf 129207314784459) (lf 129207314784459)) (lf 13503521126143398363182)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960776315076) (lf 7010510435711887654948) (lf 120960776315076) (lf 120960776315076)) (lf 208915397509180)) (node (node (lf 7969714099905612644488) (lf 126454307012636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 9150621006130030886998) (lf 1499191) (lf 1499191)) (lf 122060556427418) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821472912) (lf 9150638997438796218412) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 882780299124572168) (lf 117111747289283) (lf 117111747289283)) (lf 108203214782563847118798886)) (node (node (lf 647215) (lf 9150287705672744402968) (lf 647215) (lf 647215)) (node (lf 57727649128487) (lf 7896161326730020814902) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 720658410730946582) (lf 121509793849541) (lf 121509793849541)) (lf 62129856913489)) (node (node (lf 7822122132367603810436) (lf 9150666008041444212760) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 9150566957436944203852) (lf 4228243495) (lf 4228243495)) (node (lf 119311441649815) (lf 8781505954281794551846) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 991287) (lf 8634112177562782056544) (lf 991287) (lf 991287)) (lf 53332690034775) (lf 3309887))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 8043618184630142189620) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 666609717644263436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13282196222757368004648)) (node (node (lf 5435957261) (lf 7896017195049270280216) (lf 5435957261) (lf 5435957261)) (node (lf 97318121808009) (lf 8265123229802647207990) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731147) (lf 8781505945485701529622) (lf 7449731147) (lf 7449731147)) (lf 958563)) (node (node (lf 118209782161559) (lf 8855247889082935050268) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703017) (lf 136353133035596) (lf 3288703017) (lf 3288703017)) (node (lf 66526426865689) (lf 8191237178713918963774) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 88521223348365) (lf 8486511172588747358248) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325099) (lf 9150639029324633423974) (lf 12819325099) (lf 12819325099)) (lf 1008928926708908190) (lf 3375437))) (node (node (node (lf 10268844169) (lf 10201653272) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436549) (lf 117659824472116) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564237449) (lf 765688909446594572) (lf 14564237449) (lf 14564237449)) (lf 130857655943338)) (node (node (lf 5570207763) (lf 9150422813661565763608) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 8855473083357955145782) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396716473473078755344) (lf 7010528447911373914144) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7986798679)) (node (node (lf 2214797333) (lf 8855274910680699322396) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328720) (lf 126458065109076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564368537) (lf 1071961172301447230) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 855771897982861344) (lf 4228341807) (lf 4228341807)) (lf 1153045214564942040) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 117659287601196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570601027) (lf 675614717875765256) (lf 5570601027) (lf 5570601027)) (lf 15369535652)) (node (node (lf 112711552966797) (lf 14630838362) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875298467) (lf 8633913996089433210934) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576194228418) (lf 7231979442191768993812) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090799)) (node (node (lf 117110136283283) (lf 8855446045267516456984) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062946280693907620) (lf 9150611983537613340730) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573102740) (lf 7969786163542802956324) (lf 990910679573102740) (lf 990910679573102740)) (lf 17181802716)) (node (node (lf 972865490711117960) (lf 131951865233436) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (lf 15101305051) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 5903624713299868942348) (lf 15369609413) (lf 15369609413)) (lf 15503769766)) (node (node (lf 1433745) (lf 8264898033328603856920) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 8486457137089800208438) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 7010501420816051503126) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657386792662138960)) (node (node (lf 7822230220957885309060) (lf 8264898035527627112476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 8486529206778466173004) (lf 11879702695) (lf 11879702695)) (node (lf 118761685827734) (lf 7305766430581369323562) (lf 118761685827734) (lf 118761685827734)) (lf 3293449)) (node (node (lf 1286173) (lf 7896026211044618059816) (lf 1286173) (lf 1286173)) (node (lf 991285) (lf 8855491120846208843872) (lf 991285) (lf 991285)) (lf 12913153249393488019486) (lf 3547567))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 7896161325630509187124) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14430036163) (lf 6493929530858903093260) (lf 14430036163) (lf 14430036163)) (lf 61030076604459)) (node (node (lf 3288604689) (lf 98966247473176) (lf 3288604689) (lf 3288604689)) (node (lf 92919873962120) (lf 8412724203990356328502) (lf 92919873962120) (lf 92919873962120)) (node (lf 13893198023) (lf 999881586957221910) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 7896026202252887867526) (lf 7822239228152575868956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672337) (lf 8855401042256591503444) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384981) (lf 891817185193279550) (lf 14564384981) (lf 14564384981)) (lf 3162395)) (node (node (lf 990879889489084564) (lf 126455112319016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 499771) (lf 131957099724906) (lf 499771) (lf 499771)) (lf 53332690018385) (lf 3178833))) (node (node (node (lf 106507) (lf 1116991671687872523) (lf 106507) (lf 106507)) (node (lf 8412526037914533249156) (lf 9150593965840568942644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118760544960648) (lf 7231979437793722482700) (lf 118760544960648) (lf 118760544960648)) (lf 15906726061)) (node (node (lf 1220755) (lf 112160387203096) (lf 1220755) (lf 1220755)) (node (lf 26941055131685) (lf 128655075131446) (lf 26941055131685) (lf 26941055131685)) (node (lf 102157552558725185994768402) (lf 8781442900588476366880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147481)) (node (node (lf 48930482233353) (lf 8412670146501176623132) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482915) (lf 131955623329876) (lf 1482915) (lf 1482915)) (node (lf 136904298930329) (lf 999903577860980798) (lf 136904298930329) (lf 136904298930329)) (lf 3211559)) (node (node (lf 10805829783) (lf 8855256905078282829868) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 104461859881022) (lf 860289795624386718) (lf 860289795624386718)) (lf 1153045214430691488) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 8412553061706957799468) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 7231754255613330292744) (lf 860289795624386718) (lf 860289795624386718)) (lf 7181459491)) (node (node (lf 24740957921293) (lf 1116992772206690358) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540203047) (lf 9150620987438333214772) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 855760901994168332) (lf 58829979639883) (lf 58829979639883)) (lf 15906676909)) (node (node (lf 46731190509587) (lf 9150539907251877609496) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538393350181) (lf 9150503897146556252218) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308436063486623812) (lf 855771897110446112) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2040024)) (node (node (lf 88520954929289) (lf 8486511165991677591580) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532067) (lf 8855446079352376918102) (lf 1532067) (lf 1532067)) (node (lf 12765696389844703002698) (lf 118754235842640) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 123156845821996) (lf 123705863938201) (lf 123705863938201)) (node (lf 111063963566275) (lf 8191075019440519381000) (lf 111063963566275) (lf 111063963566275)) (lf 61029942616135)) (node (node (lf 918828892453707908) (lf 16644104312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486322024707295297670) (lf 7896125297933001785398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8191210134026410508308) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317913796814)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719403) (lf 128655343566906) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 8191210142822503530532) (lf 52232641470535) (lf 52232641470535)) (lf 3187075)) (node (node (lf 102815008792731) (lf 8412490009113151242280) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (lf 15101305037) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 8264961099116549947444) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 7010429357724455305228) (lf 125908377247941) (lf 125908377247941)) (lf 66527500754985)) (node (node (lf 1433759) (lf 6715389545532692463640) (lf 1433759) (lf 1433759)) (node (lf 3288670217) (lf 8265105215404137693238) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 7231979443291280621590) (lf 1695823) (lf 1695823)) (lf 141303419363505)) (node (node (lf 84023517546404981246148614) (lf 8855211860285916020764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452267) (lf 8855473095452583051340) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 1071950177185366058) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 10478020867438799962132) (lf 8855256902879259574312) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11511308763640348606488) (lf 136354475212896) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 123710025162959) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119098552453) (lf 9150539922645040398388) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486173379) (lf 6493974566855176880140) (lf 127007486173379) (lf 127007486173379)) (lf 13355992207350703931434)) (node (node (lf 11879456909) (lf 8412535036313332006936) (lf 11879456909) (lf 11879456909)) (node (lf 90067113590792198824411146) (lf 123157516910646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 6493974574551758274586) (lf 16040845519) (lf 16040845519)) (lf 991349)) (node (node (lf 18143619768329) (lf 9150404801462079504412) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 8486511196778003169364) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622509721) (lf 909831583702794302) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 2214846491) (lf 7527082324569524437036) (lf 2214846491) (lf 2214846491)) (node (lf 499757) (lf 666609718919331852) (lf 499757) (lf 499757)) (lf 1585320401457250336) (lf 3342675)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 102266124582956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 499761) (lf 5903624711100845686792) (lf 499761) (lf 499761)) (lf 13134604255219359170628)) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 9150666023434607001652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 7010438369321756573716) (lf 120410416455883) (lf 120410416455883)) (lf 62129856897071)) (node (node (lf 46731190509573) (lf 8486466127796380549144) (lf 46731190509573) (lf 46731190509573)) (node (lf 11068316684945203691532) (lf 116560715481146) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308436063486509076) (lf 8191327234213792120864) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1007675)) (node (node (lf 119307280490633) (lf 125354795368476) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363716799950764670996) (lf 8634103164865969160278) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 122610379350171) (lf 3326251))) (node (node (node (lf 873787397950718084) (lf 3391851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8264866511433774596240) (lf 8855473077860397006892) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758931139) (lf 855758702970912776) (lf 13758931139) (lf 13758931139)) (lf 65428391780423)) (node (node (lf 253963) (lf 6862891440528599253016) (lf 253963) (lf 253963)) (node (lf 57727112241189) (lf 8486421108292781178934) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920104516) (lf 7010483406417541988374) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1080995317645164718)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 8043744298613848326220) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 7969849215037097885734) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326211)) (node (node (lf 120407194820755) (lf 8412526037910170271784) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623157) (lf 8486529217773582450784) (lf 8120623157) (lf 8120623157)) (lf 14832738461) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404707) (lf 8855256909476329340980) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 666609716033650700) (lf 56630687883331) (lf 56630687883331)) (lf 66528037642281)) (node (node (lf 1187857) (lf 9150359763266782461976) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 8855401025763917086774) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 7969849206241004863510) (lf 7449747535) (lf 7449747535)) (lf 140753663541424)) (node (node (lf 118207768879251) (lf 7822230220953321111580) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 128656551526476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 7305793463174249873470) (lf 66526426882073) (lf 66526426882073)) (lf 3293455)) (node (node (lf 88521223397525) (lf 8412679160297501147176) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091626) (lf 128658162139236) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 10268778629) (lf 756688302966505483) (lf 10268778629) (lf 10268778629)) (node (lf 125905424130181) (lf 8486466143189543338036) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564253893) (lf 7969732107153134878732) (lf 14564253893) (lf 14564253893)) (lf 130857723322538)) (node (node (lf 792721505079361672) (lf 9150404799263056248856) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 129205167038635) (lf 9150611981338590085174) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396644407632502292496) (lf 7010501426313609642016) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 48929945346057) (lf 8043618171436002656284) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030800529) (lf 8634103163766457532500) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272277) (lf 972881979022901310) (lf 15101272277) (lf 15101272277)) (lf 3522845)) (node (node (lf 2080595991) (lf 9150395803058917769260) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 855760903269236748) (lf 4094009373) (lf 4094009373)) (lf 141302345490593) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 9150539918246993887276) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 7010438362724686807048) (lf 1597507) (lf 1597507)) (lf 130307497435301)) (node (node (lf 95118293049477) (lf 1035945571099918422) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617059377319) (lf 7822257256844736544822) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439491) (lf 7010483405318030360596) (lf 120410416439491) (lf 120410416439491)) (lf 13503516619794991923246)) (node (node (lf 117108257235091) (lf 119856968712216) (lf 117108257235091) (lf 117108257235091)) (node (lf 95119232770189) (lf 119859250413626) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776315028) (lf 7969759141945038684196) (lf 120960776315028) (lf 120960776315028)) (lf 2105581)) (node (node (lf 972865490711134356) (lf 9150638988642703196188) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309031) (lf 126458199326806) (lf 4228309031) (lf 4228309031)) (lf 999920078253801626) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837687255184) (lf 128654404042796) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840311491) (lf 909801896888844296) (lf 125907840311491) (lf 125907840311491)) (lf 131407143297191)) (node (node (lf 81605370723245044590002182) (lf 85772107743256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751782921) (lf 8043735279319965663286) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 6125057705276382412822) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 7822230220957885309074) (lf 131951596797976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449468967) (lf 119860458373196) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 7969786166841337839658) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 981886983952629915) (lf 6863008542915004121128) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120623129) (lf 8855473106447699329120) (lf 8120623129) (lf 8120623129)) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504854511622) (lf 8781316788803793485836) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 13282196226605860044840)) (node (node (lf 2214731785) (lf 8486313005409049673752) (lf 2214731785) (lf 2214731785)) (node (lf 792726454291169416) (lf 8412697182392592056374) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 7453367393773962166294) (lf 6375989319) (lf 6375989319)) (lf 958547)) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 26941055115281) (lf 8265105231896812109908) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769369) (lf 882809987549134910) (lf 66526963769369) (lf 66526963769369)) (lf 3277079)) (node (node (lf 121506840682645) (lf 9150611973642008690728) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911211163) (lf 128658296356966) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926440472734) (lf 3457357))) (node (node (node (lf 11342585993) (lf 819754097288069172) (lf 11342585993) (lf 11342585993)) (node (lf 6641602578041397330052) (lf 8486484157588052852788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14497136836) (lf 7010555458514021908492) (lf 14497136836) (lf 14497136836)) (lf 16175177963)) (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 126456051843126) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839167571) (lf 7010555469509138186272) (lf 5839167571) (lf 5839167571)) (lf 7986798647)) (node (node (lf 1677893641) (lf 9150422815860589019164) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026295952) (lf 9150639019429028773972) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762026649) (lf 8191327250706466537534) (lf 136903762026649) (lf 136903762026649)) (lf 3195173)) (node (node (lf 6375596055) (lf 7896026213243641315372) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 855771898385514528) (lf 4228341791) (lf 4228341791)) (lf 1013431976714764448) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 9150566939844758159404) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 6125039683181291503624) (lf 5033746499) (lf 5033746499)) (lf 129757741613220)) (node (node (lf 774704907479523460) (lf 15033491552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6715398561535624495238) (lf 8855274924974350483510) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398221003) (lf 7305766418486741418004) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192058063)) (node (node (lf 86321931657349) (lf 9150593950447406153752) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062946280693907596) (lf 125356808634426) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 792723701350400036) (lf 1761367) (lf 1761367)) (lf 17249018097)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (lf 14832853205) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 7527091336166825705524) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 6051198665889813790732) (lf 13758931077) (lf 13758931077)) (lf 130857387475110)) (node (node (lf 1695889) (lf 8412471985918548705304) (lf 1695889) (lf 1695889)) (node (lf 57727649128485) (lf 8634031089679745056822) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062962225558880396) (lf 7969741119849947774998) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1657386792662138928)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 8855464088253328293964) (lf 12819243183) (lf 12819243183)) (node (lf 999917878962077846) (lf 7969849217236121141290) (lf 999917878962077846) (lf 999917878962077846)) (lf 3326217)) (node (node (lf 18143888236565) (lf 8264961092519480180776) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606745) (lf 9150639026026098540640) (lf 8120606745) (lf 8120606745)) (lf 12913148743045081579550) (lf 3178821))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 8265096207105371308084) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503777987) (lf 7231799293808627335180) (lf 15503777987) (lf 15503777987)) (lf 58830516477995)) (node (node (lf 5436088337) (lf 6863008534118911098904) (lf 5436088337) (lf 5436088337)) (node (lf 96768366002312) (lf 8486511180285328752694) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972619) (lf 8191327228716233981974) (lf 14966972619) (lf 14966972619)) (lf 1007715)) (node (node (lf 7896026205551489900678) (lf 8264961085922410414108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695639569) (lf 9150548947436481200212) (lf 62125695639569) (lf 62125695639569)) (node (lf 136903762043093) (lf 7969885257028256448574) (lf 136903762043093) (lf 136903762043093)) (lf 3195163)) (node (node (lf 990879889489084556) (lf 9150666016837537234984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124085) (lf 136355146301546) (lf 4094124085) (lf 4094124085)) (lf 53332689952801) (lf 3211601))) (node (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14497136776) (lf 7305766414088694906892) (lf 14497136776) (lf 14497136776)) (lf 16175177957)) (node (node (lf 10403111059) (lf 7896161310237346398232) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350187) (lf 9150666024534118629430) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 7305766425083811184672) (lf 1744981) (lf 1744981)) (lf 8121032793)) (node (node (lf 5972959257) (lf 116558702215196) (lf 5972959257) (lf 5972959257)) (node (lf 1482899) (lf 136353669906516) (lf 1482899) (lf 1482899)) (node (lf 16711884953) (lf 8781650082664010203198) (lf 16711884953) (lf 16711884953)) (lf 3227943)) (node (node (lf 12819112095) (lf 9150404810258172526636) (lf 12819112095) (lf 12819112095)) (node (lf 105015844192430) (lf 107760394567748) (lf 105015844192430) (lf 105015844192430)) (lf 6913040483) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 8486340038001930223660) (lf 12819095703) (lf 12819095703)) (node (lf 516145) (lf 7453115184498247565320) (lf 516145) (lf 516145)) (lf 1876069)) (node (node (lf 42334217805837) (lf 12214255623) (lf 42334217805837) (lf 42334217805837)) (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 8781505939988143390732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 112162668904506) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 8781505950983259668512) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17181909208)) (node (node (lf 119307817394327) (lf 123155772080156) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532051) (lf 9150593984532266614870) (lf 1532051) (lf 1532051)) (node (lf 12765696389844703002650) (lf 999917871512141912) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 8634103141776224976940) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 720650714149552136) (lf 1613893) (lf 1613893)) (lf 61029942616103)) (node (node (lf 253969) (lf 6198808653873847435288) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 8043699250522946633782) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 855765300040679444) (lf 44535388921869) (lf 44535388921869)) (lf 1080995317913796782)) (node (node (lf 117110136316053) (lf 8634112137980363456536) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 131953878499386) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 855774096133701668) (lf 65427317907527) (lf 65427317907527)) (lf 3252619)) (node (node (lf 120407194837147) (lf 6715425583125804515368) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 9150666044325327929434) (lf 104465886920854) (lf 104465886920854)) (lf 15101304989) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 8412535051706494795828) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 7231790286609372577804) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642341)) (node (node (lf 1695903) (lf 6862963498122637312024) (lf 1695903) (lf 1695903)) (node (lf 7046832169) (lf 8412679167994082541622) (lf 7046832169) (lf 7046832169)) (node (lf 5436465227) (lf 7305766419586253045782) (lf 5436465227) (lf 5436465227)) (lf 140753663541484)) (node (node (lf 84023517546408279848181766) (lf 6715425576528734748700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226791) (lf 9150621000632472748108) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 7231979457584931782704) (lf 48934106603545) (lf 48934106603545)) (lf 3211535)) (node (node (lf 10478020867438799962124) (lf 9150404808059149271080) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 9740061028098481635332) (lf 3506557) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125905692598437) (lf 116560312827956) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 7010483400919983849484) (lf 127008023044291) (lf 127008023044291)) (lf 131407546245323)) (node (node (lf 10805715081) (lf 8486322012608304431128) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 8486529194683838267446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 7010483408616565243930) (lf 62128917192783) (lf 62128917192783)) (lf 958565)) (node (node (lf 2214797335) (lf 100066027552796) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 8855446078252865290324) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711885015) (lf 7969903271426765963326) (lf 16711885015) (lf 16711885015)) (lf 3391773)) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 499741) (lf 720652914045222924) (lf 499741) (lf 499741)) (lf 1585320401054597152) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 7010429355525432049672) (lf 499745) (lf 499745)) (lf 13134604255219359170596)) (node (node (lf 112709673787525) (lf 1035944471588290644) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 7969669061156398088212) (lf 120410282221763) (lf 120410282221763)) (lf 13503521126143666995278)) (node (node (lf 46732801187861) (lf 8855401009271242670104) (lf 46732801187861) (lf 46732801187861)) (node (lf 11068316686594672459788) (lf 9150548933142830039098) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121510599237781) (lf 972865487422292000) (lf 121510599237781) (lf 121510599237781)) (lf 1007677)) (node (node (lf 119307817394313) (lf 8855473069064303984668) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148056213) (lf 125358687682646) (lf 12148056213) (lf 12148056213)) (lf 122610245001371) (lf 3457325))) (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505688) (lf 9150620983040286703660) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14295802051) (lf 8781505937789120135176) (lf 14295802051) (lf 14295802051)) (lf 61029808136231)) (node (node (lf 385055) (lf 8412417942723020161048) (lf 385055) (lf 385055)) (node (lf 3288670247) (lf 9150503894947532996662) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 7969714098252183502870) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1076488969238724782)) (node (node (lf 117110136283269) (lf 9150638986443679940632) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243499) (lf 9150548943038434689100) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 8191210143922015158310) (lf 122610110881991) (lf 122610110881991)) (lf 3482023)) (node (node (lf 120409073901723) (lf 8855247895680004816936) (lf 120409073901723) (lf 120409073901723)) (node (lf 450601) (lf 8855464099248444571744) (lf 450601) (lf 450601)) (lf 8265136760400524181660) (lf 3244351))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 9150404814656219037748) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 7969660049559096819724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13282196226605860044900)) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 92919941079177) (lf 9150548930943806783542) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 8191210135125922136086) (lf 5302214727) (lf 5302214727)) (lf 140753663525040)) (node (node (lf 100615985504407) (lf 8486313007608072929308) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 9150666036628746534988) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 882809985938522174) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 86322065875085) (lf 9150548923247225389096) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751533025091610) (lf 131956697071716) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8265145767599913156766) (lf 3162443))) (node (node (node (lf 11342520453) (lf 954846692946640920) (lf 11342520453) (lf 11342520453)) (node (lf 99517413499013) (lf 8855401024664405458996) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 738667311682322444) (lf 13356277897) (lf 13356277897)) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716465226540220432) (lf 7010510433512864399392) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147479)) (node (node (lf 5972893719) (lf 8264979100320919928860) (lf 5972893719) (lf 5972893719)) (node (lf 797232803100295312) (lf 9150611997831264501844) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622493337) (lf 999903577189777470) (lf 123709622493337) (lf 123709622493337)) (lf 3211553)) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 76974068989964) (lf 1564735) (lf 1564735)) (lf 123709890961569) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 116559775957036) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 7969669054559328321544) (lf 4765294659) (lf 4765294659)) (lf 15839568068)) (node (node (lf 112710479093893) (lf 1117010364392734806) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 8264979114614571089974) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314768067) (lf 7010510426915794632724) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090855)) (node (node (lf 99516339626131) (lf 8412724187497681911832) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390243469) (lf 9150593969139103825978) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551593620) (lf 765702103586127908) (lf 118761551593620) (lf 118761551593620)) (lf 2105565)) (node (node (lf 972861642219094152) (lf 128653330300956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309015) (lf 9150639020528540401750) (lf 4228309015) (lf 4228309015)) (lf 120960977551514) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 9150666019036560490540) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 5534689831825006821388) (lf 125908377182403) (lf 125908377182403)) (lf 15973802182)) (node (node (lf 1187975) (lf 6641584554839210524696) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 8265096208204882935862) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 6272631657866327261206) (lf 121509793849485) (lf 121509793849485)) (lf 62129856716849)) (node (node (lf 7822230218758660702340) (lf 136349643374616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 8486511192379956658252) (lf 7449600047) (lf 7449600047)) (node (lf 122060287959238) (lf 792726999885283370) (lf 122060287959238) (lf 122060287959238)) (lf 3227913)) (node (node (lf 981886983818403986) (lf 7527091329569755938856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 434217) (lf 9150621011627589025888) (lf 434217) (lf 434217)) (lf 52232909938767) (lf 3408193))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 88255274414894044227608610) (lf 9150503893848021368884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768159698950) (lf 6051207673089068548108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13282196226605860028456)) (node (node (lf 3288473609) (lf 8855247886883911794712) (lf 3288473609) (lf 3288473609)) (node (lf 96768366002340) (lf 8855419040162426601526) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449731143) (lf 882787995705966614) (lf 7449731143) (lf 7449731143)) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 98966515908636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 8412679184486756958292) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900407449987498008) (lf 8781532989073698357310) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293463)) (node (node (lf 121506572181645) (lf 125355600674856) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550758555) (lf 131956831289446) (lf 12550758555) (lf 12550758555)) (lf 1004422578034032798) (lf 3490125))) (node (node (node (lf 11342651529) (lf 1116991671687872519) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855906) (lf 8634058110177997701172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 7969786150348663422988) (lf 118760544960648) (lf 118760544960648)) (lf 15906726117)) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 8855491097756464660534) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107603027) (lf 792721500716531744) (lf 6107603027) (lf 6107603027)) (lf 7986667575)) (node (node (lf 5972893717) (lf 102265050841116) (lf 5972893717) (lf 5972893717)) (node (lf 1499317) (lf 128657088397396) (lf 1499317) (lf 1499317)) (node (lf 16711950553) (lf 972881980096708670) (lf 16711950553) (lf 16711950553)) (lf 3326245)) (node (node (lf 6375858207) (lf 8264961094718503436332) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 87969185464352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1153045214564941984) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 119858310889516) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 7010483398720960593928) (lf 13356277955) (lf 13356277955)) (lf 129757741613220)) (node (node (lf 918820095555379332) (lf 1080989262411497479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486285992611741450374) (lf 9150422830154240180278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263995074) (lf 7453340371076686266388) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062944631225090188) (lf 126456320278586) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 7231979450987862016036) (lf 52232775721031) (lf 52232775721031)) (lf 17249018081)) (node (node (lf 50031738724379) (lf 6641602578033813061672) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292327) (lf 125358956118106) (lf 12819292327) (lf 12819292327)) (lf 14832853197) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 7822239241346715402292) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 6124985642184786214924) (lf 15369674949) (lf 15369674949)) (lf 62129454243941)) (node (node (lf 1302663) (lf 8855193843688383250456) (lf 1302663) (lf 1302663)) (node (lf 2751766537) (lf 8855392018564662329398) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464460) (lf 8191102048734865047574) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1657386792661942320)) (node (node (lf 47832447000599) (lf 6715389547731715719196) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 9150611993433217990732) (lf 16040468655) (lf 16040468655)) (node (lf 122060220711062) (lf 8191210146121038413866) (lf 122060220711062) (lf 122060220711062)) (lf 3178765)) (node (node (lf 18143888236557) (lf 8412535045109425029160) (lf 18143888236557) (lf 18143888236557)) (node (lf 335897) (lf 128657893703776) (lf 335897) (lf 335897)) (lf 123710025195735) (lf 3195205))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 8412670159695316156468) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430101703) (lf 7453160222693544607756) (lf 14430101703) (lf 14430101703)) (lf 13355992209000575549514)) (node (node (lf 5436219409) (lf 7822239225953552613400) (lf 5436219409) (lf 5436219409)) (node (lf 96768365985928) (lf 8634085132875273601078) (lf 96768365985928) (lf 96768365985928)) (node (lf 16040714443) (lf 972859989864153110) (lf 16040714443) (lf 16040714443)) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 8412535038512355262492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494582086001678942224) (lf 117661971955796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441764505) (lf 8191246185913173721150) (lf 119311441764505) (lf 119311441764505)) (lf 3244315)) (node (node (lf 990878240020267148) (lf 136350717116456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124077) (lf 136355548954736) (lf 4094124077) (lf 4094124077)) (lf 53332287299617) (lf 3244369))) (node (node (node (lf 352267) (lf 954863182198259719) (lf 352267) (lf 352267)) (node (lf 8412526040113757855876) (lf 8855464075059188760628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14497120392) (lf 855760900383555596) (lf 14497120392) (lf 14497120392)) (lf 16175177933)) (node (node (lf 1237139) (lf 8265096191712208519192) (lf 1237139) (lf 1237139)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369477) (lf 855771895499833376) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466164312)) (node (node (lf 5972893705) (lf 8412679153700431380508) (lf 5972893705) (lf 5972893705)) (node (lf 1532087) (lf 9150566962934502342742) (lf 1532087) (lf 1532087)) (node (lf 9150593986187843240088) (lf 1071961172301643838) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260711)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192414) (lf 118755511042136) (lf 105015844192414) (lf 105015844192414)) (lf 7181475939) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 8633913990591875072044) (lf 14966579351) (lf 14966579351)) (node (lf 516129) (lf 630578719991365640) (lf 516129) (lf 516129)) (lf 57731139264581)) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 9150639001836842729524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1071933684510949388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999)) (node (node (lf 46731190542357) (lf 8265105198911463276568) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068316686594672508964) (lf 8412670162993851039802) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 102762974708232082422267924) (lf 891800694129475616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007723)) (node (node (lf 119307280507017) (lf 8486529180390187106332) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 1071975465952804952) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 9150611975841031946284) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042086981) (lf 7969849198544423469064) (lf 55531042086981) (lf 55531042086981)) (lf 65427989127239)) (node (node (lf 385041) (lf 6346382606463792283672) (lf 385041) (lf 385041)) (node (lf 2751782949) (lf 8265060179407863906358) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 8781505944386189901844) (lf 42336231399437) (lf 42336231399437)) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 8855473066865280729112) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 8781505953182282924068) (lf 52232641372183) (lf 52232641372183)) (lf 3293443)) (node (node (lf 120407060603027) (lf 7822230227550390878248) (lf 120407060603027) (lf 120407060603027)) (node (lf 450613) (lf 131956025983066) (lf 450613) (lf 450613)) (lf 14832804045) (lf 3473723))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 8486322028001467220020) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 7305577262904345001996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129454227497)) (node (node (lf 1695919) (lf 7527046284777389129752) (lf 1695919) (lf 1695919)) (node (lf 57727649128457) (lf 8486466144289054965814) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 7453340372176197894166) (lf 5436465223) (lf 5436465223)) (lf 1153054011731837104)) (node (node (lf 84023517546408279781031942) (lf 6862999529118679597084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 126457528238156) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 7305766433879904206896) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 10478020865789331144716) (lf 100066832859176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638710399003) (lf 126459138850916) (lf 34638710399003) (lf 34638710399003)) (lf 122610245099727) (lf 3260743))) (node (node (node (lf 9740061028098951421958) (lf 3539325) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 99517145063557) (lf 8265105214304626065460) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 8191075021639542636556) (lf 127008023109831) (lf 127008023109831)) (lf 131407411765419)) (node (node (lf 11879456905) (lf 8633895965198249279512) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 8634103147273783115830) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8191210137324945391642) (lf 62128917192781) (lf 62128917192781)) (lf 958549)) (node (node (lf 48930482233367) (lf 7527109337371195686940) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 9150593983432754987092) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384921) (lf 8191264200311683235902) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 4228128799) (lf 8412526040109193527340) (lf 4228128799) (lf 4228128799)) (node (lf 4094074925) (lf 720652914447876108) (lf 4094074925) (lf 4094074925)) (lf 141302345490649) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 6509830175) (lf 112161729380396) (lf 6509830175) (lf 6509830175)) (node (lf 401441) (lf 7969660047360073564168) (lf 401441) (lf 401441)) (lf 13134604253569890156580)) (node (node (lf 95118293082253) (lf 14228185172) (lf 95118293082253) (lf 95118293082253)) (node (lf 100616656707747) (lf 136351522422836) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206375243971) (lf 7010456383720266088468) (lf 129206375243971) (lf 129206375243971)) (lf 110620845065368920025317422)) (node (node (lf 86321931657363) (lf 9150548914451132366872) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292645) (lf 117660227125306) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1071944679627227168) (lf 119311307415701) (lf 119311307415701)) (lf 958525)) (node (node (lf 720660063086346376) (lf 9150620974244193681436) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148048020) (lf 8634112172065223917654) (lf 12148048020) (lf 12148048020)) (lf 122060556427466) (lf 3522861))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505680) (lf 126455380754476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 7453367386077380771848) (lf 15369543875) (lf 15369543875)) (lf 108203214782563847118798918)) (node (node (lf 647199) (lf 8855139800492854706200) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 112162400469046) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 8191075027137100775446) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 128653061865496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 117661435084876) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 855775195645329446) (lf 122610110881943) (lf 122610110881943)) (lf 3514795)) (node (node (lf 837756402579759250) (lf 9150395800859894513704) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450585) (lf 125359358771296) (lf 450585) (lf 450585)) (lf 1826911) (lf 3277119))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 8191020978444014092300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282160193960349040680)) (node (node (lf 3288473613) (lf 7822230218754297856024) (lf 3288473613) (lf 3288473613)) (node (lf 97318121824393) (lf 117659958689846) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989323) (lf 855766399552307222) (lf 6375989323) (lf 6375989323)) (lf 974965)) (node (node (lf 118208171548823) (lf 8633886960198017777692) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703087) (lf 131955086458956) (lf 7583703087) (lf 7583703087)) (node (lf 53332287332377) (lf 7969876249829001691198) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 121506572230805) (lf 117659019165736) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104750433446215706) (lf 136354743648356) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1008928926708973726) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 963853892201398296) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229502117) (lf 9150548929844295155764) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253833) (lf 7969759128750899150860) (lf 14564253833) (lf 14564253833)) (lf 129758144315562)) (node (node (lf 1543675923) (lf 8633913979596758794264) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 8634112154473037873206) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396716473473078771728) (lf 747685506053357600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121147447)) (node (node (lf 18143619751945) (lf 8412553052910864777244) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 9150621005030519259220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711885013) (lf 104460584615998) (lf 16711885013) (lf 16711885013)) (lf 3244321)) (node (node (lf 6375596059) (lf 6863008545114027376684) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 720658412006014998) (lf 4228341815) (lf 4228341815)) (lf 141302345441441) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 9150548925446248644652) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 8191029983444245594120) (lf 5033730115) (lf 5033730115)) (lf 15839568036)) (node (node (lf 112711552835717) (lf 14362402902) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875314855) (lf 8412553067204515938358) (lf 127005875314855) (lf 127005875314855)) (node (lf 981897982156300482) (lf 7010555462912068419604) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192090831)) (node (node (lf 117108525670547) (lf 8486511163792654336024) (lf 117108525670547) (lf 117108525670547)) (node (lf 792728653582860428) (lf 123157785346106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960574849172) (lf 7010555471708161441828) (lf 120960574849172) (lf 120960574849172)) (lf 1941725)) (node (node (lf 972865490711134344) (lf 9150666010240467468316) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691307031) (lf 128657222615126) (lf 3691307031) (lf 3691307031)) (lf 122060489179290) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 131952938975276) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 5682263784414951669772) (lf 14295867589) (lf 14295867589)) (lf 15973802150)) (node (node (lf 1302673) (lf 6715371531134182948888) (lf 1302673) (lf 1302673)) (node (lf 57727112241161) (lf 8412670160794827784246) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 6493992586751244533782) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 6715371533333206204444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 9150593979034708475980) (lf 11879702699) (lf 11879702699)) (node (lf 122060287959190) (lf 7231979454286396899370) (lf 122060287959190) (lf 122060287959190)) (lf 3260681)) (node (node (lf 981886983952621714) (lf 7822239234749645635624) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 434201) (lf 126458870415456) (lf 434201) (lf 434201)) (lf 105784551419033653416149022) (lf 3522881))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 112162266251316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165251) (lf 6272568601973985820684) (lf 13893165251) (lf 13893165251)) (lf 1925227)) (node (node (lf 5435957257) (lf 9150395792063801491480) (lf 5435957257) (lf 5435957257)) (node (lf 792726454291169416) (lf 119858981978166) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 909809593470238742) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 6863008536317934354460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703085) (lf 8486466160781729382484) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509781) (lf 7453376422963449479230) (lf 123709622509781) (lf 123709622509781)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 8855473075661373751336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155389082) (lf 136354877866086) (lf 104466155389082) (lf 104466155389082)) (lf 1843297) (lf 3539277))) (node (node (node (lf 6198790635083801870468) (lf 1116991672695062580) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 119858847760436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13289160840) (lf 792710507210866700) (lf 13289160840) (lf 13289160840)) (lf 15906726093)) (node (node (lf 10403094675) (lf 9150503878454858579992) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 7969786161343779700768) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 2214797321) (lf 9150503880653881835548) (lf 2214797321) (lf 2214797321)) (node (lf 1532085) (lf 9150666041026793046100) (lf 1532085) (lf 1532085)) (node (lf 15101272217) (lf 8781623061066245931070) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 10805829787) (lf 8412535047308448284716) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 855777395541000234) (lf 105015911309471) (lf 105015911309471)) (lf 1153045214564909216) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 8486511174787770613804) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 7305631303900850290696) (lf 13624713411) (lf 13624713411)) (lf 1892455)) (node (node (lf 918828891648401540) (lf 1080989262411497483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322021408760414342) (lf 102266795671606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 855765298430066708) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411994831)) (node (node (lf 117108525703317) (lf 8855464059666025971736) (lf 117108525703317) (lf 117108525703317)) (node (lf 1062946280693858444) (lf 8855491099955487916090) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 7305766427282834440228) (lf 52232775720983) (lf 52232775720983)) (lf 17248952545)) (node (node (lf 85231410240267290920763402) (lf 6715389554328785485864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292311) (lf 126458467762266) (lf 12819292311) (lf 12819292311)) (lf 14832853149) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 7896026217641687826484) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 6272559594774731063308) (lf 14295801989) (lf 14295801989)) (lf 66527500755045)) (node (node (lf 1433735) (lf 9150341748868272947224) (lf 1433735) (lf 1433735)) (node (lf 7046766629) (lf 9150539923744552026166) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 6494019608349008805910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657386792259289136)) (node (node (lf 84022336846697872777953286) (lf 6862963500321660567580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 855777394668585002) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 15944730714125) (lf 8486322021404397453352) (lf 15944730714125) (lf 15944730714125)) (node (lf 991273) (lf 9150666047623862812768) (lf 991273) (lf 991273)) (lf 123710025195727) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 8486457135990288580660) (lf 125905424130211) (lf 125905424130211)) (node (lf 15503843527) (lf 675616915288408076) (lf 15503843527) (lf 15503843527)) (lf 13355992209000575549482)) (node (node (lf 9731940489) (lf 7896026202248525037592) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 8855446061760190873654) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8781650060673777647638) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 1253401) (lf 8633895967397272535068) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 9150566961834990714964) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101272279) (lf 891817186803892286) (lf 15101272279) (lf 15101272279)) (lf 3277083)) (node (node (lf 990879889489035404) (lf 6715425585324827770924) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124061) (lf 74775045931016) (lf 4094124061) (lf 4094124061)) (lf 1585320401457315920) (lf 3293521))) (node (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 9150611980239078457396) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7969849200743446724620) (lf 1663051) (lf 1663051)) (lf 16175177901)) (node (node (lf 1269907) (lf 8412670144302153367576) (lf 1269907) (lf 1269907)) (node (lf 33538124898341) (lf 136351656640566) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 7969849211738563002400) (lf 46734814781461) (lf 46734814781461)) (lf 17181909208)) (node (node (lf 84122774184073) (lf 117658213859356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499299) (lf 119861129461846) (lf 1499299) (lf 1499299)) (node (lf 1794139) (lf 972886378143219782) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 10671579287) (lf 7527109346167288709164) (lf 10671579287) (lf 10671579287)) (node (lf 105015844126878) (lf 122054045925470) (lf 105015844126878) (lf 105015844126878)) (lf 7181492323) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p28145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc3f04807900e20da412c8071049201641a88048fef20d43fb47bd90b21ef23b9c8590ee51c46433871090bb2194388485b90ba1c42424c85b0e21211e43187109083218438846e190921b823f1c8470dc11cae42086e089f31f8c27c40158e560052393c72700293a260288e889c1703cc0278e0a9c8701647214e4b8e12392a03bc05500ed2d9602c8b648537016414d42a380b20a8a14fc059053d0a7602c829c85430164150415580ae05520adc05702b5057602b815c82b3015c0ac415780ae055a6c8c0591b213a9e39087188f1b20fc3c64ea580ae07e40c181549ca3159437f47b18d0a12da2dac5b5028e1d543d883f48b6b16d472883f49d4717a4116446980b611a2750c1fd0ba91ec640387b09bef0e5c3bf477b866207b41e48df707ea1dec42587ac9b4f00f46d3475990ae1d6274fc027088d3a760fc80c89d3700a42234e9982fe14e213bc23d04ed3a5e23085389d2b0ce41b94ba595aa0ec45d2474986861ab2059c74901653a4e2528b389d1f15dc2fc475189c203223a3c0e701911d0e02680b3009a1d0c3a3885710961cc43a8805f1d1e04fa748c6b509d93a3e152839105353a363e087309d1710ac23b4e199c3202ca744c32b1bed3a1e3e187cf90b21f3a742c33701913a0e02680b30e86215c3988063000a09f2740c3690191386e0598e1b028139fe1d184029cfb016419c80c89ceb07b403d8e749cf7010c0514e798bae13ba73bc3990efd39d607983990f4539ce1c884029cbf03542668e5e9c5713140268e2a9ce301342274e6f81661d0c42b87d909d939b61a182f480c3013400380608e9b1d340594e6b808a026a734c04d02c60502733c659090d399620f84769cc7176c6d54e618e6a1f7272fc2c70e4b01343924e5d8e8602ca033c04d00cd396e059874310ae1cc4031427d84fa0a1a728ce510165210e42f88430dc137c66f880669cb3058c06982af064a1dfa72bc61f0d59395602680609ca7013401980609c47176c2774e01816e030c34886af06e51dfe0268e23100e1dfc142800f000a3802711c04d0e721d547114e199c320a2a728c7490f5f20d43d74789900e1e22727c057040e14bc0ab47bf90961efa3e5c7b30f951d163a280b29b5702cc2778dab0e85393602680cd010e01843a0c7350e810b8e1e482e29c9713dc2d885849c9316c45d74ded80b237b2723c07d05c53916121833f05e9390e19c829a9c831c44426885f10b938fe230853c8e5f1cbc3f64ded867237b23fec85f0ff938f670e8786909f2144427474b8e9602ca3f3c85f0fcd38ee100840280ef03940c180769c73138c2e8472981be1ca23c1c8570f0538de425877a8e6b212c39a47a3809e02cc70d81468f2721a43d147858f0a1e4c1ae473f90b21cfa6f9cdf306b9368637087111b42210271ac60d1bf71b846fd88109c5b01f4028823b1c5a0b943bc8e3390b21e1270cce190ef538560288e2c8eef011404f47298072026a391c7770efe1c8c39487310f9238523e2c74701651c9605987430e8e1c8c39287310f8a385670a80629c63212c3e24e2f8efe201c3e44e2d84760a1a715c41b089d38a620d852708a9389e0b48e109c4b013c06a82c302d202cc3a187470e461c9439887511c47017c001813e8f2721643c94e2183f60ffa70fce1b0165385e70b80b29c3b212c3a84e1b8ea2386642587469c2f1d246df813e8f2f1ca43cb4e15800e113a3a7c8570e9d384e027803101a6058c708c05f1be302cc6f887308ebf20d43af4e0f84020ffa706c34107fd37f66fe87769c1707ac09f4e0990ae1dda703c05500ed1d6e42c875a9bd702dc6f547c190ae1f02702c5e908e5380e19d83fe8ea71d4c41a877c9c0304fc02f8dff8e9e37f642b87309bf721a44204df98e521dfa415c85f105509f63bf80b30e521d2a13ac275003609f26fbc23b050937d607d81b69be702cc3c88df190ae1d0a6f7c059068a37b611e829a907b1aec396c72d107937ae05c83fe87fb0074014827287f70ff406183fa9bd310dc6f3c5a70a2121562b786fe8e5f1cbc42a4de5833a070a6f1c5650e05377638885e31bba21726f0c71b0dfd377e120802a9bbb217c4054ddb8aba16a408f8512908b21143704dd98ece1fa642887e88ff721a43fd4dd781d20db26eac7e50fe321a43f84dd387ae0e0c177479b90a21e6a6e8c34105d9373e19f82ee9b9b169c3408443096d372e33b859d092212da6e4c6150e2e14426d3c05501ce0b4403b4b4d8842369a59dc4d90842127a59ccb39167618f43228b4496772d3431f8b4296732cf459d86411671371e38e87049b8b0d743bb88570f21370e05b80bb0ba137063e38dbf906a1d4a6dec0c1005536ee37286111b731c4440a885110c136de27180c89b6b168c25e4db383fa1732119c5a3098108b611980b7045915d62ba87049b63030c1174daf81d20dc26d6c7c11b57215c3ec4da9867a1aaa6d3c4d9092d173e134861c8b97173c06285ca9b4b16ac38c4da38e1212042c187110ff63686434885a9b3f090c1764d9d909a204e42f88129b371c443c6883f10c536662d1871896cb18cc6c84b5996b22d942a18b8296b3151c2a68b589b2f0f641f289709b2b1c2c1f783d90795364e6bd8d5d0c5a34b26c8c243067e0a8a6c7c7090b6213dc2c14d8d87620efc4e14d8b86ae0c1a37ec6e30df9) (q (ReplayFast.packedGroup 6 0xf3e17083cf0cbe1e9e41487a6907b20f44234f83908e205c3054f159052197a783c4cd1e0d339678a865e83831c2c1ee8f82837707040dd8c93037e31920e0c1c119c91cbe39785049e373c6c4204c8f9e72140a630c6e30dfa2134409882f0db618320e0cc8f038231820ddc1bb037a310a7c4c33f04860a727c3cdff027d3e1619c823d05960a727c1c2e110921e4c1e54f818ffa202c2f04f7f80fa0c8c3a54e87899a106c22a8e87090d3df62f485d29ef718b42294f7981e6386a7bbc499093e16742c844cf80fe133c4074f75866207d43e24f73855208dc1294f7182420e3a2dcc5d90b713dbe10083d3035d3db607481fb01913dae0748f6983fa03227b3c337061e08fc1764f6581ca00f47034f6388b200aa7b0c5fd0c1d3d7e25284a318893bf677e844c82d731340b58c349ebb03846254e8d898e3a3422947858cb21e127adc04702693d6631982a28e83196424240878e82021a7abc80d10b93d561a080c89ea72cec5a686770cd503be07780f3186d386e0278e1a9ea302ec05c86a89e9f0c8c11c82f905c93d3626a8623089d3d2e0ff80fb02b9387e0f28e1f02893d261e98dd094ff0ce4167836e94fb038c04f49ad8b5602640ef4647935a29f44d7864714fd29f63258645135526b654589ad0c9229f27a3c4e31b51294e1f08a528af315e46e34f4589ce2cca4b4c3e512d132ee1ca8cba9c6b17ec306481189e6150428247b38f662042387c5fb0e551c36387870d0bf638d27a1c5a10a2104e638d8700826704e400c81329e8319cc38c4f3f902a20b279ec71b0e313cee423872d0d7d3ce63f6885c9e6f166c2894f358fce204c30586df0a053cce21e85149e6310f428c4f2f84d20e3a796c71f0e313cae38f85f89e5301d40cc4f27908e20a43314f258b3e3c72791c07508f93c8640585de9e3f05442ae85369e3b06a42c84dc9887a37223ffc7ff1e371fa42824f198ed61c4278bc7bd0fb53c5640e88488cc301fc03e86609d030d847404f13844a087406447638f261d8a720ce410df93c4603f807d1e193c3e095838e838b08540e24f0d8bfa198a71dc34107a638ea785c0510f9238c46fc87c500160a1a784c59d0b291f8e318881f0fc51cfe39f87c29e0f106c782c44f1d1b3a340314857809e149c42b8dc1028d3c0e01980d5058e018a780c5a503bd3bfe019844f1dfb3a3472a4efb8072027277cc0fb1d493bde2e3858e9deb07fc07d81ae897f1a1425f4ef38d62188c3474ef1872a04fa2fbc5770be717dc38a85f29ddf03fc1bb81ae9ddb371c1174eeb83e20e6409f4ee98b3216f42c74ee782aa057429781989dcb03dc0fb81cb035d022e06880350952022a771c6fb0ca506ce2c781b28f0b0be411c87848f0f0cac11d83c907321e1a770c51f028d3b7e3e5844c9dbb37f41434edb9b160a1a76cc2b31d113b5e018806485cf38f417347878f0e0b9a717ce2f05113b5626f84689da7015c10280c89da31cec3f084ee9d9f081c0aa4ecd8cee19ba74ec0571d393b2e1e481ed033d3b261ff837d080136de1048db69d8f03e40984ec58cde1aa2761c5591bd13b0620a844c9d7f1a5c0644ebd81ea057275dc2871d73004c2274ead89c63ab275bc3250c4a1acc3474db7869236da717ce2f08a53ad6339866e9d670e5c705408989520222758c5dd0431371619286250d6637141434eaf8a4e051a756c3490d553aae20e84689c47146c30f84688483090413d47879c461e1a754c6291ceb10542274e7181ea0552734c7b70e21399e1a487508f0b0c8c3c282e49cbf1d3c7054e5d878a0fe272cc05f1bfe382a726c349080138b642e880d0bbd38a63ea885c9c4738dc7444e1982c6382a709c15f00cd38061458d8b9c5e113a434c73500c51d0e02c87428b6b07d42da486789ae380213ec05104f921960288e1890c701fc72f472380a61c8a430c1e51c251dee028877a85c701f4171485f8992388a42dc07f1ccd16ee26b85ba90b30cc473a4857899e38a2428c0791c99212e0f28e68908b079472c483f898e39c241cc32b1c59018e026806280bf013402f4065809a0192330c7070cc1198e38386628cbf1c1c32f465d8e0e19722c1c7090b05183e372860e833f01ec0cf428580a20a12045c07901150b9603e82e4834301ec0d0445180a61142227c053089d021e03c8086890b01fc242444d80a6113222ac05308a9114e029845285130144144428d80a20a32143c051050d0a2e028828a828f013c0a34141809e05020a1c04f028505160278144827f013c09f408980f20222255c4e709550e2e374838a8a0f1b9c283450b8dce142a284c6e70a111416373850485cf01f4173448780fe121a1e5c70b0795161e38485868b0b1c242c243cf8e160f3a1e6c70b0799140e3738502906f0f8c6c546118dca1842305c6e50c151836372860c9063214442247f590a21fd240ac851102920be42f885a8ecb217c3b248239096208a3d0c84b0f41203e42b8e5c8f9b215c41847b990ae1f323dbc7b90f6d1eae3dc87aa8f3f1ee43cf478f8f721e3a3b5c7b90ed52036407880c9007203c40147ed901e1fb23eac80f0fa91da64078768905320fc417481f907e207a3e9c83f0fa5205e41f88168e5721a4395481d90d220a23d9c869103913e63d984f8906b1ecc41c48278f66209a404c7b310111fe63d987f88fc3) (ReplayFast.packedGroup 6 0x41760fb80c89c3f013c70f4f278e0e3c9a82dc53f0e05416610a8f56a0af3c640e150559e7e1832829c84d0df941460c98471031d252e1f083e51295253e1f2894e992332442028c9294930ec4524504f94960ec454548fb8a8e23ea0e1c2150385413621d84c0a0971c1c2fe8f26a0930d0c35450478a9a1504537487390ee0ec4439494787ca0f644a350458762293a821c70715113b9e1038ee69f27035c80b4f7789ba3dda030c0d700c137de1598df698d33e4c63440cf80f2033a1e7c3dd079d3dd60288f748b7313242dc4e8d81ae3a3242bc1f310ad3bce26a8ef29b8b0ac46e2452b8dda14aa6f2c3df1bc93f8619c8fe08f1707bc3c54fd187823f42770c1f31dc13dce0188f729ef713547bd408981a202227b6c33b1ed93df60fe8f7c9de307c477850418e3e1b3281fc67d0d990b8e19682e290bf036c42f45bb83ea16ea428c02f10a13c762cd8f1ca01b080c8064ff984063fe2646c0e3191921b62d5886c9cff081473f4a7f81ce29fa7acc63d1c6939361a38f588e3b082472645758e3a15d281ec6750cd1158638e85609b3f0cfc6cf503b8932107c28b50398c5a1c8a81bc6df0b0d40d62108476a0670d0c0644d9b86ae366c18450318ab21442817c56b1e8540b62b78510a0570ce4150429f847a0a7a60dcc1b051140a633a861691030e5c440502782c6307a812cdff1ca937b61658deca047056c75e81988e47306c39142a7846e0a9c1425021841217421acc23b06b1407e023813692d30f644b4497f92fe0f7c587501d884e3d82295c54309e614aa80dc5a10a252d0671a860d0bfa2d0280cc0e3062a0dc25a2cb6f084e2d12043c02f010d405e2ee84eea02b08dc19882849df7037c77d5013807603d40bf8130a02323b446c83ab12693dde3338f769b9f090c6e74087819a021c02f500f806e1824214500d89b616342e8500b8cee123c334500986da19fc1b9500781d208a4118836d06e630ce2d2871f1865401610284008d4b08f415146a38d46031c3524dab864e037435b8daa991b0c447354c0f981e05a464650038a8a15242a58b66a0030f846d04fd58c5a3f527ffc5ab03bd3ff62d385169ff713d42814f579eae17927fcc58d03613fde1c88e3a9fe707cc7f7c52702813fb62d48512908b0e644224d9585c236527f4c23b04f938561958e14986719fc38c4c079866129c6034f798f8e38c46df87c500120502782c5fb0c15307e1988e76911b079461a488b8e9e04fa43fc4910cd121b6342809909811fc60f58f78873702f405a815f0462224a0b7cff30aca3fa41cd8169073602f405a8fe902be08c47f9853f00b6015443f888d02de15bc23b886d084a222c37a84f30fe2141a446c0c1017a015c4464c1b80260014782487f817a02d47f4815f04623fcc060805710fe22362e98cae90ff02f405a815f046221fa1cdc0bd0182015c02a839b0ba6305a1cdc0bd016a3fa40af82311fe614fc02d805900aa3fb41c8813d111615bc23b8c251836307c212862907320e6c4468fef18393fb605e80b51fd2057c11880c100aa3fb42e98c229fdb02f405a8fe902be08c47f9887f803e005c43f856f06ea04d44494fe99fd23fca6eac67b0c29224e02b80551fd92236440888d112613cc09e8dd49feb13cc2814ff380b6015423d4eff882a3bfa7f8c0c1017a016c02b85390ba53fbe726863a982305b46084fed99123fb40b88c0982ca30227f6c05719120154605cc1102c2302a644c17702e605a46444feb851a1d4c0a34fe98af621c2448c0bf017a016402b83a506fa0ffa43fc21710fd222e10b889090db21b410b888a9bab14a46ea85029fcf1a0c137861a9fcb016c02c86389fc704244084257846e1f0c3e487731bf2209412b8289075619427f0c2cf1c0e006c14d40618e6e1f1c030844c9fbf199c31a4fdd864a09f26fbc1691bed1c8e39182869fb70df417a4fd98b3e077a7ebc2371fab0ccc143412f826a04bc2d4851090d321a43ee4fd38d3e18d273fc3451cfd3e5e05d80b90d5938ce20f8496819f0ca406787c49073091414d478b8b020682365c1f5066a0fd2364c1eb01e6051a1adc58d16990d66195828c86ab1b2438986ca86a707c40a342e580fe196411d82e504fa0a1c41c878106b220d434742e586a60b943c58e33106a1d141ad868e86a70d541a98f970d1d3f461de83b7135d23a61e088e89f9f211c414865c8f531ea44018584900320a44004fcd88fe19727e5c05701912396472863f11c5376604283eb1bb13f2637586fc9f8f15bc6f44fc58bfa182a7e1c1fb1ea93f0636f84ff0c1d3efe38b81db03b2010404f4e298faa2062255ce2909553ef634485ff0cb93eee342809906353ee62178441005537660e48dd90a113a7e00c8e9e9f6f01140514edd9dba018a7dac07505b93ece1ca8d108fe31f943f8852899ab1bcc2ff8da098bf17ec3728da098b7335462f84a318b5335625284a719a93ec666683971a5938b62738e2c9f5f3d5c2f045618ac21bfa7d6c6e11f571fb42814fa98fda1b827d3c67b0e313e962408d8e9f4716ac25e4fa18ae2144a7cfc0750ace118423c4f9d80ea065a7cdc10103b93e6626886911f2f201c3a54f9599060c046924f9386020be46394c6998d20bf468b4f918bfa18327c7c4f50a093e3627985450a093e2e2fe82e10902198a3f7c79f0fdd))) (q (q (ReplayFast.packedGroup 6 0x3d5c10b89349f6f2d442ad8b2e96971c2442487fb0b5216c46c78e4b1f5e12040cd820d03b2085c08f88f88bbf2f6c5ec8b4b0ab6139c5cb85b10bbd373638486e90b5233641f08b5117b6212424087fb1b1e40c45cd402380463732790c5b11e42363a75ec7130dfd3a9e2d4811f0ae21462714c43d07722f0c87d861499b319ec79e4b758ade1c0a2adc55b0a2126561dc8ae08047008c26d900d0ba21f4e06182091ba5008e1c380228f3b1a0484b43ab8d0236920e1c6810b563a9a011d1030b523c7459d80230f3a070c1d591310fa6126c24e80c50052007420f90b30a2e0df42b98ebd146e287450c9109141e16c42738cd88757070c1dc8a3883871e7478e8b3b03861c1c374910308fe0f9c1d591310fa6126c26e89948757070c3ce837d07ce3c7438386e908fe21243fd8b751b1e0eaa5bacf1d167616a43e9849b093a0314013841f0a2e047c0aa8b75075240425bac53d159d0eae5d483ab15ad2bde16f9124932b18d4423884910521fec4af8fbd173e363c5c9495f974e363c5cc47d38d0244a23cec1c32206288c23f870707ce1ba442388291e3a2f047de8b3b176e18d431c84dd068e1aa2256c5730e05071e2b98e28838728cc0e384ad1f6e2dd45de87d31796094484081c30dba265408683b907162f6c3ce87ed20b614120e1c7d307720e9c0e190e506fa1c0457b41c38dd20e9c42e87690336070c1be895e838704340e150818fa61ba44ca810d1f36419689788409f371c245d1430b8dd22104423879b0f1a0e2c18580811f353ede1f08f2508fe2ef43748ba3226a378c8324bed8af61c0a3b5d05b0fad12b63b587d3095a1094374910308fe42047db8bbd132a2f645198b4b09ce2fb2840c43909591dae256841f08721daa3ebc70922251dae792849c895b42043e981c7220611fc5de908916ea2f6451989951696021408684ad0fae1dac84744ad89ce021425650898d021852840cf2522062ef41dc9089093612740628b3b0dd211fc1f08ba317b6420489a5089977a1a042d5871916761ba423f83e10e422e8c844913497d302145f44fc784a236ea0e3d13b226e3c743e9859b0b22066c23f8fc7038d44ee21e91370b360ee4288856f17b5071e5a581c713292fb6255808517d944de23f8b3b077244dc5de4fc787723f1a89cc2131f5d3f1e7e38bdaa26f2e8c37483e10e1221243fd8d8f17b644c45cb51358e1221744018d8f172d44ce0aa853c9c53047c28c49418a7e3cda3e9c3e907ce25020e3c6e914662f2c0428251038e040428b8425095e38a43e986db108d071e0e38767a25e1d9a42ac71b10a944c62ad8534a25f1e6c1c5512d8802374a895c2511471234e1e088d2a253110c30a49a9877e26a2893c07508ed39063718e40a24b0fb41eb41c5810a0712891c25f0c2d44863758b46a23f166c02580470a2d44761b3831ea2373f147d5cfab1031446627a84f316f924ee1f283e31275420684085690a69181e3038da0a22f109c64751038272440a88ac3c111b1444e27a8c8ea223109c79a5103a2220ee48815111a1a62a3a887c3e310b944367648dd2a21701d423d510993fa286409e88cca20f02140e451058a9a2b62881c3a706fa2bfa880c10711b143fe2d185f0a1fb149c62750fb8e261c027f0c0e71fc143e638387d4a1ef20943e450d5a1aa206287ac3b912c543ce1db8904a1e3085c7ab50ef818608a2647c6e7191d43b61b58354a1d7054429b50e986d60d8c06450e788c214d2046c08d209938a62578e290c1d412e1dc8a648fab109c373885d1082412c3ea8815095e0c0480e50e58e2a1642871c5430a9a2e02870c81520393cfe79f901ca1bf137406450dd844604d286dc043013942f651e90bd14c528f61dc8a3c95c30e9c57050d98c7e3f2286bc3b9151143563f6850aa1a70df48224a4987722922868c3b11475433e1b390cd85ba432e77d831ea193166438c50c79f721852862c6870c693ce679c850aa187109c7fa50c18842136424c50bf877e26c285ec3a7157d26be4d783ad149942ee38385fd217336e430650b7812e0c6a7e7c7070bfa3f3a590cb21132606745d050b5842a084448a50b38a22144c20f8117005542c63778acea15f20547b050ad89ba0d524a7c3e1129d42ae1d88ad8a15303140aa4f218ffa3c82853c027003a04d24d3c3bf134d42961da89dca1470edc49a50a1887221b284fc3b115cd40de1d88af48047008c81b509d884a21b251ec3b1147929061d88a40a137086c06450378182127a4a3c3e1128d200628486d38fda2062368c36705a9161e81b86d10da6198c4008586a06f212479387fb206d41861f09060929b0f944a6509387c2424a84cc5630a69425e21c861494870ec45214a4b8762292a84ac6450d75424e1f28952a0cb4194544509189ba1aa2847c21503913c6678c81c8a11b1fb4284508b8bf618f47c150898aca14d2843c2db061e0b62842c3311bed420e086810911654206013853d06fa055283fc385005541f638f86c4a0f70ee45e15079842a3eba737c0dd1cdd41de1df89aa8beb1c7c2fa5075848e0bd2811d023032d21ce43983b920e70e9c441507187c239a67348410a0df20c44168662a0db1bf43768a70a0d73b4c0c95069874e2be2833c3b112b941961dc8bda92a30f944a8506387722f3a830c3e512a9417e37186e714c5) (ReplayFast.packedGroup 6 0x1b947cd811710921fec42a8a331f4a286242ac6e51f3621243fd885502722f6242ac48121f2363c4af885516b9045e1f081168fab12043ea45c78a923e046c744ab89ee3732185c1c7025e04e45d341c7812a04bc7cd83770b8e378c37281c7141e28cc50c892313d9071e50e81c720d22a220e3c6e507c621243fd84811b1e12ac87c8a71084a2d740e3830a943b295c1d3837d155d171e0978bed0b8d248e27b85b107c2368a181c923076e2a0217dc5fd0d760bec181905502fd200e8798a64812b378c04a45c792260ddc1db8a76812b02540cd812f1f36008c2e38a29171a2e741f18e4b100621743748377150127a61f089e88b8f2fb40978f9b06ee3cf4185c3a7076e0df44764095812a008c1bb8a81074e0df457640958dca02541bb85ab091604bc7cd85c707c22bdc1f6837d07ae0b7c50e8251061528763728f9b13fa286450e84f70dea40042fe8a3295ef16ac245837d07c23e6c1d386e515fa27f41ab8251108e41c43c6820d061a02040ed45c79f36045c5448a8d13da29c41ab83ab105e1fb43da85c703ba0764040820d1b362bdc20845c78202047c4088a64812b04bc1bb83850b56171c6e985ab1bd204d404a843b1d7a130279ec8d914e2152479e45c783b2171c7904f3d8dca04a408b89eb11b1374e2d5856f221a33542e3c0c303f6374a245c67d1e7905fe2fe865e825f167c0d4848b1fe23c942b285c70b2a430424c8539004e007420f90b306ee04bc0bf84749fe3167c0d48f250b2a1f4c6c1448b8b3e06a4245857b1e3a3c947f88f09091a41fa6dcc7071b723f12826c78f10353c7608d809503b9366e1f18d9a8917167c0d4910f0e263c24792848b091a1f4c2b28f211e3a0104826510f9ca2122e0d48f091e4a122c3e985d29e2b211c2fe8f14a21b16ac66a8f21046204d40e880bb003a10ec24f84b88ea3016c3a850e1a1c22102512c357144929d62138a74a1f71b346d38476a1e31b9485d50d38a6e14e426f85d099ab07642b4c1db008204d2084c3471071008e1bb81090f3a008a1c1c0bb0ba5008e1c181a90b3e008c79287d3070a165426d84990ba6007485981350ad21c0a1d5c707221d0426084837707562a22084c10907560ddc53b410982120eac1bb8a7a82131e7466a8377021133561d5802319aa0ddc5324cd587561b9c27a8377022e21ec52b8da3025239443898cd4a18b136c24d4e2984d218626eec35710792b5e3fd858493d7085c7d743ab870e0eaa022d0b3008a07721d5c38307563c942d7816f13d50eae1f08e290706008c83490c506fa1e7456b86e91f36217440183ab1bba12042558d8f084a18543898e51074e2b3a6eec3a7155d0eae3748f9b10ba200c5bc8b4f09020eac6ee895e8ca3209432850c582720e0a56bc3a715ad41a61be906887570eac30a507b86ae1aea82fc4410c3138a61d3837d15c537763898e5093d743ec66a476b8d122eda1d5c4250ed50e0e0118e29070627ac53c905f07c637721c1d07b004604240d483ab070638a42cf8f250b5e417c3908719218a083408b904314ca15347d750c58fa63efc05c910ca0f729ec714c3b907c241ec3748ddd875604241c18f25150e167c390871903521f4c2d7837d17ba2d442738ddd041a3efc05c912c950f1c1c5ed43838352167c1c148d189b612621c1cdd5088210bc1c183851b7a12642ca4109821229dc011810921a6298c1d58a5514f2234482f84f5150e12044f5887707c621244238da3103a1cb42d88a6f1c522a2c2738fbd06ae2a0c35e84612189434e08490d29c5319ec66ac61507060e147dc410987560ee45d483e11c5243c40848bdb0a7e13d43748bc30a820df45a88da30b5e2e6c66a8afe821343c43748e2910ba1fb427a85050212200c5ed8bc306fa2d442408da31b1e16bc5cd8aff126a159c66accd521ce2f5a878c02316f5439633d8616a16707640ee80e1013d425e36c8c8e9f371c1c7cd503187c20f8c4f549a587620efc4d2502d8dde1bac55c4f1d9fe241fa45fc3b5117d360e26d85d294eb13cc6474a4d9b0634342ed8d8487570eac881872093c71bbc3758af2804710f401148d387c6278a468c7090e0e29d23fec8d7075e2932011c5a900463c740d485110b2a1f4c26d85590ba5070e31c8635052a1aa2011c0230b5240b2094ca770b6229c2011c5a92062008a08bc3e313d9008e01190a9023e04ac6ea81c3151e04a408b83830c3209cc84b802b0ffa2a3432088d28ffb2a3c46887fc91a7234c22d86390c6a108c14a9090933b0f8c4ce47fd951e29ec836884d0ffa2a2453b8a571f4a29c2468c8d114f527a61f189e891a3154c2a388d0a15316a428b509780aa016c23b41c39baa070a847cf4b031d41fe1c1907ea10308c40ed4fb79676126c854853c9eaf0ee41d383b711d53c860ec81dd01c208c2714c7090e0e2e826e6c5b11b4533661d383b513892d2e19b82ee8bbf09ac30c455b8dda1bbc56140238b52008c78e81a90b2a136c3e985d32062110c20f8498804738a421e83b90b52008c2ef8b331752156c66c8b7f174e139c0e389130a922e8c38386e9143a0f9c87841c78b52071a2efc5a90bbe14fc28845df8b5237342ef83e7146628e451b8a0f0ab6139c2408f211431177e6e687090dd216a442e880d0bbe1c2437485a916963edc30a87130e022f745cd84e71bb6)) (q (ReplayFast.packedGroup 6 0x40526c5c62d1b163f52030c16300c236fc425801100063bf23f8c07b0fe14626372882ea30f1b9c1ec8f38a30b11842b3847aa3070d9c13082dca30318548918fb8a2ff0f04473517d87c60d5c208517b867a3daa564c2150bc12aee55d854315912ef603a81510ace06522efc38106fe3f948008fb90bbe233a5d1c0c3018a1aa25cbcb97177a16c45d1517986c633de34e835490e70d8c34c835481bf037c04f40bf817e21ca521ccf71a92103c67f4995932a290a77bc59f1ded45de3da8410a11f423c0eb517584120ffa77bc9a50b2a3bdc10180c8a25f111489751738d2a1a7417a48bf83ee06da1b0c31d063e0d8417a48b5917e0ee445a517183822e528b7c27121a134ce170830693c30f644f04d198b7a1642591c70b0e0e2c8a589c7090e162c4a689c4350a2d31d634a866a98df06dc0ed4c6b98d634cc63a83011a3131ae63582f9060a31ba635cc6b05fa344a8b6c11d046145ae0d3859086db031c1b65169866e0cf43355167866e0bb28b2c1ff02ad0db605d836c811300d40445163847e0bca607cc0f02e6058460a4b7d83fe03ec0aa43ab96fa0eac5ca5161883e00aa8afc1410012203a886c0b72219457608e81949b07360c2ca515b86921ab28a3d1471471456629387f0a2af2c9c1f78afea2ab123425b5153877e0f044605151877e0ec44e3514f8b3e069c8a788d10b29453e2cf89a50b2212640d38dbca29b06942c8514b883a43428a4cee7031d269e1dc89a6a28f2f6c1708b26a28319bc34c82eca25f10d486848cf86fe44ba05fc059017e233a89ac149032144be1c0802aa25b0d1c14e42e586660b92895c0c30d5944561a382a293530ee44d450d186f60de40154899913622642d88896a14b223c2a08896935f26bc1dc90a49e5b16947964fa381323e8a85fc1510749426e08e838e9eaf3d5c808c3b922293f4611185f29f8f278c37e4cf7880a101c67b4f5b87de23ca78ec3b71361235e48985b1122122fe46b8fd1117d22d67e883bf116922de1e083b1077e22da74cc3c111d9336605d80c504610886110909a947b07747ad81db031207724d7d0bf151d12fe2d584be934b167c2c748cf80ae02f41ff83a48bd70f9c66c89ae87cf0ee44d2438587ce3f1a0d4c37d03510c2e26f847a83530e1418581a906ee008c29f85a5228243720d4c37706160e1452480230bd6088c29f85a50bee3a3c2d7912f0352233c51e9011033644b40ec8f1d017e41fc21584591d3211d2808c7070dca045c8688ff0919f008c2d282231d1e1c4c2fb912f0baa031c26d912d1b6a12dc7a581cd20a117ae2f5901111ba0e9c467501187662b023e9c3b111d917ae37b855120210c2e1bb91351ba506a601185a503521f4c79285eb225a02fc18547d380461f4c10e85f2a1a313d456b47fd88b211ea1c2c385004616943fe837d21a2144c08f912aa28b14e4767853495fb1bbc57e51419bb6047c11191411e9607628a1c117105d44ae1bb90dd8dee0f04808466385be198a6e3c1a90b291ff61be87fc93cb44ac54747fd870a0ddc8688dc713ca376c3fe49e58046169486e89e51e961ff48a0c11f032527964f281d8a1bb008c11187fc9b8f43446e3802291af3f4446b50d1870a15ac011466388fe198a525c0b9016e10024f2c11f0ff9248e11185f8891717f432e43ab89022cb21c2c38506ee0df4524914106fa0ddc1c2802307561c7c4918a4b07721c1c2fe86e521a2109c24589e513be13d43778fac89170f8c2458a409497008c2d2871f0e32248c86e43aba2820df41bb838500460ee44f683b90e0e0eac5255141870a0ddc1be8a3ca27f157c6e6513d877227b21d5c3e30c8a1b941d58e410fda0f041df86d90dda141446c89b114e204042b182231e5144ee1dc8a8ca26f0ec45604ebd8aee3caa1c2d1351d790c2e1bb8385035216541858cd4a1bb0df41bb8385004616940d48f250b2a17042df912d093202e400e8fbf21ba42ca89ac575004544c62af8f2a8ed71dac7fd5073a0e621da897c1a30fa52b5e56b8848a25301d4892c57708f9444e1d78904a21f0ebc560510d817617526fdcdfb1eb10bee31e868905f52e0648a854b170124262a38553121143e61ba90f387722a02870c3b115d92d562a38b549f43047c7d04fb7a18a3eda011c02306fa0ddc7d250bb8d6e37ca851c67d086e12da838c2910c7141a61479044a0ab152c48e44318862145a822c07505b13d5e8518a8e8ffb3d5c3fe4a1b87c6286a80ec25d04ce00aa800c29708b618e27f8c3b914ed3e961dc90449f030ec457c4f3d8cfa1b12011c0231d7b0ddc1be8dd3951e0e9c57f4dcd88c211ca6d2c67d096d368e33e84c09b370ec457bc3b9148929761dc8a5c95c32b8453c4a4187722902519c07508f10bfe213901d0da63fea17dc6e505f620bc42490bb1076207435d82f902fd0bee17d883b102620ac7c882ff02fd287606e86b5065237ca50cc6e50e0e43824f3c6fd1b3a3e424afc5510a86241a491c67d1b491f561e088dc8ed71b4c7b0448b8e0e1f52011c37d00460ddc57183a714f50c2e2cf81a9091a3c7483f41c78ed62f02097c19b03b102562d5848a8047378c0978023012a071c1858b9d06ee2cfc5e58b8d150213dc2d886e91b45171e2d882170b8d21561f189e68617008c0e383e31451071e1858095038e0ddc0978de3143a) (ReplayFast.packedGroup 6 0x1a42107c415188a004c003800d0d6a0ca406e879106ba0f8c17b8623098e014c5f08be30e6a38dc4118063050e193c3298c01187a181401f827718760be461f8dcf0cae3bcc41a87cd0e9a1f64277820f0b66151c7d74277859a09da3c8c62306521ad426387910f9a1a4277fcc4106521ad426382a501ba314490a92170f2e0d7417b8405081e310c61c81fb1dfd485e3e487391e9a001c0314effa07230f41a2823d0c46209432786530c0a0f0477f83ff188a0ddc78a521580ba0b72909c40f1871484615a8c50a41f1ac4625520d8996035c16186b51da2019a905c08f03bd418e1f08a5494a70f645294a81a0c62a027cec5510aa62d827adc67f06ce476271ec5671f392c7658e83ef15e532de57683ef163527f64fe83ef141532b65858c210a9e15445e14c219eb623b2608d20b0541288e5118c2102d232b2511c17d1821285651c8a230a9a285262cc2e31c7a1b2262acc5506020be462c4c5598aa0bf465b520b8d4a0b72904c8e511d5481e4528904a29b167c8a652058b5612da654d2051952129c62552058952128c6245203864e21ea434c0d710d23f8a900c163028947fe20a8f4ca3fb13848c78633005211a25e2cb45178947ee0f285210289405e2639016a3f30f4c1ff51f78096111a8fac4a31fc619648f9c7db0f9e12128f8c7c9100e1a428f7c049026d3f8e2518fe2a2030ccc15b8e82a10736fc39b80649cc3035c2778e611ca941667c48f8506393ec626b88609c670f9482c4cbd8d2a18da49cccbd1f612296841910112a91ffe49c88a48b0713d43ff85829273085c1088938914b22e410a88a4991312443364c0b83fa08c2585cac107de2c2a604cb0f07de2b3a2c4cc891812302a258c4b10b1238ca8f6c2151bc93af62d282231d79187621c861ca3d713cc2a18504a3ab10f48174e6987b239a27e7c6e51f9d45de10a91d522ed338e14b82da98c7318c0df8ce2a3d3194c4138780a3cf30ec3048c44a3cb16642ca48898d0e22228f1ce31089d478614b8638a3bf098484d414b8226052c2ae8194a3bb009c78491a70b1d476e071809ca3b3098418c51d78dc6190441e51d587d620ba8e9c5f123a31c5c3624f298ace3ca2826c4271f890c36186904d0c1d473e12482dc924f18fc4934db38b1a36ca27cc367207d005627c80148f771f043dd51cd85460b4a7c1c5fb1f05472e1d88960a393138c31a4b6396c6154c48049178a9a154448b51c782aa009415151c586c60a4c16d51c3a2f61b1246bc8d71239119e233853a91270d344494d3387ba34ca8e0cf3520a546fe02080a28d071a0c1378616a37b09943418616a377169c2218510a2f7138c8bd51b98ad6111a4c3c645130d037e0a88538807300e406f461d8d0218728dbc6950cd122c61c991b4915322c41d888a897232e44494854516dd46d6198828aa073135481c40cd819a018a8d9c5a70a3146c63228db8a35300c48d451af858e019a8d6c0311ca930560b2817702f630528d5c24705d938ce26d8e32a3530ae402f501b8ad6406a8d3c203035d30260b8820d191230223c3cc43186a30dc61e8787187d32ce1c98cb284f311c42fc4273807a09e413986830c2946968d286291a3e18246a551a59a2218246944eb181b63ac2752cea5003201da8d1c243067e0a6a74ac0e71d293c8679081f903b1459607d9164a3430394118519f89b21084234519d8c4a3f5c3c088270c9d095e3148257089d466e785844f23330034009827c930b46644c282111239466610b82151165464e2488f08a14b03d40ac5073868e0a8251dc3b1077228ea824c151032d403e092838e9d37012c74d827a9fc713142764f15809609ea76cc2690e021c4c30b4eaf80ea4612748c4650c71396e3228c0f8dca318436b86d52171226e09285710a29226624a858e912f364416a48958aee3f42449c5fd102e20a48c9860c911f012c8b048898dca3c52441c0dd1d2121ee0268e5a90ef09cc1bb8dd090df0b3411e829a8f4b128c80744cd872e3b621edc4c70a423b021d4c4cd083611321cdc0fb1ff108ae0f5814082df07cc75741358cce4122060c0d500c502fe39b8e54802f466444b80bf112a030400f80170ade15ec09a40c1817e225444b839b0af621ba05fc87b017e0ea444180bf112e21dc06080bd0ba605bc44c88871136057c05e80b5112608ac2cf83db0f4a1fa47f1856f111d220e05f815f112e007c00b81350ade228a43bc87711220ea444143db80b2015c1d283ed06fa1644444819b07b502fe4388c0f20e60df405f4c0f8af6225e44d805700aa225c0ca90a510e2152460750a580ae01540ca839b10dd225e44b887b233602f405a805700aa467244bc8970202030405e85d31136015c02a801f002e42944478137026a20443f3880b032e08340e581d30bc2164444c519d823e08bc0cb519b876e21c28ccc3b910f5362e26a82371b15465e0ce8e4a9f4316a47d043db87b60f328cac5711e6d32f61ca839319791cbe39786fca32705fc12482df0631464621284769fb70d0c1238fdaa31f18cc896518d86ea09e263ac67318e912fe04c84be9b8f167c6e350a38b4e428a49dc3e1127534662cc8d18a2d7167c8b5518b8b3614422dac04f0b69219e19a88669f331b947d74257857e095a7bcc07f1f31385e0278e168977013c7bc44b989761c5c25c4efd8726)))) (q (q (q (ReplayFast.packedGroup 6 0xc403187390f2e1cc43e084c3200a187c77f8c5309c613746278c4900fe0ea428d85270a3a30d46268185238e45941d18c37188607b49014eff98820ae406e83291dfe1ad47c4835d05f230fa802ce2b189213744198c529f97057461a4f17848608f418b80e70672402418e4efd8996314a764c23d18a211b430c91e713a9268e1218c3f0492039c620831705f211b4628861923ce0aec4d14e2f81ca039c6d5cc391357103c62047bd9b6e43f2328c23d059a0a72258c4051885112e20a84c702860eec3048c4101ba1adc2258629187a0d1c258844d0ca213746248fe31e2e1e92328c0e500aa3a740648c3503fa43f2258c609006e10543e187bd0f4a31243e5873b0f9220943268c0102860eec26e8c410d6e12c4327464d81ae018a258c62318a618a461e834700b21f2c39d8e31098e014c06e8f032072300407280c903c207ec3e283271885112e764844e8777050c03b8c4d08e2311420a818d01ca131c6d38c3b23ce00dc15f8257187a0b3c7f08e0706ea006c896861f0c32113c4d588bb0f920eec328414380ee31342388c45082a0634629820f0d6231046d3844b187501de03b814288970afc76e4143889214fc239407781ca01542638053007e19340068013083631240a18e2f09ba01dc314844b187a0d1c74e80c9186a07840fe81fb189e310c2ec8dab18823bf43ab86fb02da1fe42aa407781ca015426384530a36148428e8c35189e07e40c1807722ca3f2c8bd8db7054a30dc1a38c41188607b461e80dd1fb9050e01f864d0836312429f84c70892314c107862318821bec0a184530a36148428e8c35189e060c03b84b10e060b3c289863b1721050e1078c410d62188c326801101ca1f1c3e48dbf104a3b8c15282b5057e381c03b8c3d1876057c61a8ded0a420e440a1464da00a314c10786231e9a1ac462087c9104a3b8c37d82a5056a0afc3268c3d187618146f6823d2319401607284c71c5e113c22686290a42147461e8c35189e0d1c0fc84e31f9538be0728055098e1f1c3e48e311b7e37e43ee8e2f1dfa310488091f09dfb039402a833d22f63db40648e9d189e310c0fb8c3501de0e540b74e2f9c621f743e48df90f8e1fdc07284c7018e138c627851d0bb247c462086fb0aaa057c0b68da71c0e30d461d82a5059e30f43148efd046e38bc6218391200947c606e86b709dd44062ec8c4f03fa03241908343068e30fc61e823b0c520ac414350f7989a11c462250398c3e01fc624807d187e083c629834309ba3fa633386ac9dbb188c8f38f4d1d9343dc3274eb78836105c623846d188937f626c863a943b01f47f448839c7630da156c2b118a109de15686b5066618b426a82770f2b18b426a8e311c6e113c0098fd48b17037419982af20710bc606c81e905e10d062638c4a84fb09f461f8e150f0220d434786570cb231242c68b3a84fb137c104805506823d541e980e51872079461a8df51dea162c90591aa814b029431282b11c2a1e0441a8dd10cb2220c62442358d661894158832500a208d40058013000a08ec61f834105de0bd417b83d306ba30dc3ca8e310e6a3d340318c471802287462784d703de09f250ec05b09be08247aa8c4b01ca132c50e81e31871374675b8dc58996312a1e8c39108010bc6359862505620c9413e807d00f6002c61f8c371b8a0a1c1e9834105ee1e0417888350cae1a3a13ec32500a209f46f9823504760bdc61f83d11ba1276e31284f12201220e15886b30c4a02bc0f083251896083c623805b09b210846fe8ec91886276c7aa8c3f1c2a1e043f0883511061a3c250865709313b260fa81ed189e163461b4dfd884213643598b4d093e128432b84ed1d6e201c3ef49db9896083c623842100b61a1c1a683550d660784192827f1bfa30dc0f181eb03de30e461a8c4f0a66276c0ab815b0032233a4edc0e5030a089c16d8703189a3cdc5ac89da9bfb1894057858d189e07cc61a80fb1bfa3dbc61f8e150f0220d43484dfd9e4a37aa422cc4b0c3e0c94278805d069a3a0c26384cb0992311c6298c4f00b60f2461c80eb1b6e310c4228c35040e3b22278c00100163b721e4c61f03fa137c02d8633187a314419282b109e2032462580e518022c041e48c48960301fc2628e82879331440728c010c6630f4158861f03fa2c046218ec9186a0f241cc8c45236a37f47814ec988b61184158861f00b63bcc1c891b51c121cc4031802d119d2c0623080e503fa137c7be85d308fa089c1e4839f02b513c66288633187a0ac4192861f06861a8461f807d0476385413e87810fc207f426f84610ba6175c62586b7098a13c462484a1218123460338c00879310743198c3d18a2016c8bd8c41056230d41e488d106b6195c3338b010f0d0f263198c3d00b631448bd8c41064a128462580dd0d6e2c0462181f107912c060fe83491d910f2602d917b188231443198c3d056211ac20f81fd09b6310c1e48c370b1a0d6c24f91f10d4239dc06480e518010f26621805b22f631046288633187a0ac4235841f03fa485429991f11de6234434a8667187e0df41e48b00a42b39dc2368c00a3e3016c20f843b08c2233c779c0fd02b939de61a816b1ced20ce628820f858a083a3c8c4091885083e31183290d6a131c10791f1089d083e35a83290c46131c10791f108a5083e35a83290c46131c10782779066) (ReplayFast.packedGroup 6 0x60e62880e50896313403b921e81cb01dc6238c51058a31041dd8c4a80ef01dc0078c5100aa0afc1628c3b188200f47c28ded08b6233a03bc00f00ee07e40c180e518820b3c19c900681cb061c0074077801e0eac62180e500ee313c0fe84df1cfa488a0c3c3ab096101de0c38c350b5e112c626851f00ed061e00783ab1886050e167922280ef112c29b89ce801f01dc626800f01bb11bc623400f80ee31340c38c4f08e231140a1818d054a30f462880e50c521054269844f0f9238c46fc87dd1c2a30fc1a1800f186a3a7426e8c4b18920eec62080dd0d6e3f8a007cc3d031a0a94628862900ee31342388c45082a061c62784d3089e1f246fc87c71b7e0e5c144800f02dd01de6258143031a0a9461e8c5101ca015403b8c4709c20a9c61f832b047608d40648e9d03fa07ec0fb8c35189e310c61b87870a3e0e643a986571cad08d60a18349067a488c6214143828611c46268c5108da487a0a1cc51187a314c3128333031a0a9415a8143189a375c1688c410df6194c4108e090f9a22c4143921d188608d432b8dd0828731442378c4b0286311a15ad20f18a1063661e8c5101ca119c6298c59188206346d38e07187600fc15591e7241e46720c6cc510c4a0ccc0c68183189a30d415a86fb072e0a2c3c088270c4a483c3294c5998a2189419982b10d66112c6268c59030630d437d839723d20a2a62ccc59188e314435982b11eca11b46ebcc3b23ce4672233cc3d08ce310462c8c4709c2039402a8ee101920d242584c5998a20ac422590f71899112e628818d1eca312c2378c3b0896311a233cc5108ce312c23783bb188d119e61e84670722313402a8c5122f6313c19e80e51bae0bdc62583bb188e13841538f6d0e8e3a7461f8c4303ee30d411d8c370a3e3162233cc4d00aa31448bd8c4f067a3a9461a851f1bae0bdc62583bb188e13841538f6d0e8e30fc62181f704760e6462c8c368757314423380e520b2381c0c68c4d0756487e62390f780ee312a82cc2a5059a30ec62883ab188e4026625844b889601dc87b446798a200fc622803d18760eac15f8c470896312a1d5c05501ca07ec1a280c91896138462986b109be313c26183ab18820b1406e921f0df6176427787dd10461954771861f0ca211b48f343ab80aa03940fd83450192136462484df189e138416790091d2a401c6eb86c5031a060c38a871f0e3641646268c35097a08bc71084670cd21bec28f8f2507553b860fd84b0854f138407280551f860d0c62180c91d3a0cc40fe81f7186a313c1cc80ef1dc21d546fc82a718764884911c40518814886168830f1bad3b86770921f88de3132733c6290c4a311c7338c52a43b03746254feb881230e2005c1f1009e0e6400587c50f4638dc007828c801700240058fea8ea70a343a986c89cdf1ad473742e589a20b9290dc1e503ce1e6661a83a318850aa603e8633188e014c62880cb017602dc05c82a9180203943a38c4b1872310426386b706460be415d8df306ba07a43cc8c4f0fc203ec80b8c4c8553314406580310582018c398873905521e5c620832305f20d747c9c6b718950aa662582a9098e132c623863318a50aa60748c391896032c05b874f0f8200c430f807d0552311c746883f0a3600447c980ad065a0cbc6218c53243630d40b18527027e313c1c8871ca4370e8c7794f93809a21844078c3503c6079c61b8c4307463d2a154c0e91872312c018864d0c3e092439887390e76382441287e1055230f43198c5318a20b04358864f1f26479c90bc46b18990aa611c832b05520a1a73cc0e7180200c40748c391896032c05c81e502c6485c61e8e79098a131c1228c49188e0a74151919f054a0e4428d805f1bfe480273cc0cb01ce30040748c39242e30f403e80b91cf2311c90d829d05460a94430832d235b0e746214e7981d230e40738c0102c6079403e804d1896032c05d80b700c2149c8d6851b189e1cc439d8735101e1f8477f832f1886314c75686af1cf2174a90dc0cb01ce30040748c390052058c0f2804d017611a428d91ad0e621cd43a78eff028a486662183911495485e0f2832b1bed48560af816302aa30d272ec32305f239747234fcb8c46314277cc51b0a4e3f2a0f6c1f303de07a461a8c3718723be40f68c00a4071f043a7920307220e8c61a81690289480e5b28d91188e22e630f845280e3314435b834d041a03ac038807308de31342ee817b058a22e28afc533189d398e2648e62917b37dc61e48b9917a22e4880c71f0d9a1c5c79550fd8cae0bd281cc7dd0fb238748af474780aa1d1a802c40718850e6e780839a9dff01f419687c49ca7015c0a88eff1ca6066462580a9015e131c26284c90996311c6248c4f18a6467c8bd83c91881394e77f8c01015202c40a8815f0722312c26384c50996311c6248c5308d6467c622861f0c66394c61e8731056638241454eff9896015c26384c5188e3124210806b119d3b6e2038c38830f0154072847103fa31142378c47189610542638c510776050c62084e301920c841a18347187e30f411d862905623b6a07dc1e103ca078c61a8c37030e14bc07d81569c9f31340c38e4e899f18a462841ed80a6310406e82b90062018c39887c11c1207b461e8325046e162c1428c530722138c26e8c4f1892133c1d481f303de146c61a8f4b186d07b662080dd0572)) (q (ReplayFast.packedGroup 6 0x1d5c70e87cb0fc21fe43b7844d08a63dec80b85551d6200341f287c5064a475a01fc167003630f48fd80d5007d08ae0fd82051872058c61a4021803630f415b8021189e019c39887350e9e3dd46218205040230d461b851f01de08aa0a1c179003630f402881e11c2201ec61b81ff0402050a0c1c2b70666276a010c01b187a0784103820903fa30d40108c42828739dc621403f8732310a010d0271871006e010801b187201dc0fc88231801006e00d874302ee008600d803f0e9e060c62082cf0042310c76d81f9030e0a9a06ccc3900ee3002010c03f0e9e036400d81e1040a080406a8c3501de311c0a1814118a600847264183881e101461c81fb188503560f082050402082461a80ef1fde313a01fc01b0e62035401f8c0081ab314400d818301aa31041658ed71875035606a91ae81b3006c06c8c0107ee0b2c6208c5101aa0a6439891ae8533036400d83f718020b2c620839105310fde06c8c010722060c61d803100ca1cc43a7829118860e443a78edb054f07e40fb8c351c1630da14cc74f09620a460fd8205040230e43fb8c3481e701dc6d540d9803600fe03b87bd1871006e42580f3007e311c148801a807f0a6403b8c3903063b24458401b98a20a641c880771872006c6298c3503c21354153806b18820364194803f09750a9e00d8c53030608f41538c4a828b36fc39b8066803730d400d814505220ad60b48c00852330d403b80e582ca30e200dcc35030602dc00d823d01e6381c310856708e20394628861923ce272a079cc35180203cc1488c3481e705a461c81fb188607f462781f7186e030c122829d0536051430f839118a6382c26b83350eaa03cc40380d50fa10a46600818301a6058c1488c53028a08f461d803100be1cc43a7900503c2080401080ef02810a46600816301a6060c0f08dc505220ad400080030062385c61d8329065e401462083f7187d0ad60b181830522034c0f082b500be00247c342b5906601340c181e101a60a4472c8e11186e0cd41008c42807f083409d851b030602dc0728c4d032614847038c47007a00fc8fe8c3b18960ad462940e588de311c2938c4f04120394621462180ee064a14cc0c31071060e0618867053221bc0c1429990ce0a643108c34853326ac14c886693570a94061829b047a060a14cc9ab053204ec628806b058b0b1462049ab818619440c1c1831875219e4338c5086df0dbc6204867859230020a2c0c3053a463c623829b0722187c0f08867189e134c4258c350a4e0512425c20503f2212a45dcc4f10cf082443348b180d626aa433c1fd1097401461c4145828a1d5c3e582a082f331340b5817903f230e2419c177187207e4411c16918691f464338c408543149c2294143854a050c0fd8c390542058c3a1c7bd1801050e62181430e851d66398874f1de11d0e60081691802310c19a9005187207dc0fe8c37189e135c3a1803118760b2c07980d518811d0e0fb80ef054a420c77842a1840230dc03d87bd18020a843a187590fa11ef616789aa8e87082462784d7040230dc03d80ef03c2030c60080d3054245643a18c4685431ef462842918d0e0e4405b80c30536468c150823d187e30ec03e832f10421d641488c0090430e5462144bb8976387c03e800d187e115430f8f888fef386461b47d1847a30ea3e6c409188103ce079807b03c20e5470b47bd818a02dc06180bd1802029c1978335065230fc6218c4104863f0c1028201041230e461a8c3701de313c0b183f7187600c4160805f1cb21cc439c83910e9e2094151884b1fe6187c28f8c47189a11ac8f3920f0c9d0fde6f683f71ecd1d0e03d87f10e86147c0198c4d08d63112052c05b01923d541a2833b187e30f4620807d0476399c06a80a51fb91a4619984c30d211d660fd820918723ec4627429185220d1400d80771c0e1d64623846f08be41aa3acc4490c6900861218c3f047a30ec01087590c660aa43de8c468eb3090c61f823d1876146c01480210d1a311c2938521189e31342718db71cf23df407547538c661a3627084688ca70cbc629832318820aa473c4627856e18a460d42bf89b6313a035cc3500ee30e490d80e7059e0ce41c8829d0c3e01ac703815f032641442378c451896311c20a84c7089e1f1c6df8e0b028a30dc2938c4f040647243a3406b98a200f401f8619007e00f48f38c3b186a01dc61c82cf02ca0afc03588ba8c4301dc257cc3908cf0e8c802444b857a30ea206c0e91d390f1e26380310c9a1cec3f08739104a1cc43e687c101ae0f1c62986b10c463d34276864f1c56105425787d1103a1a34348832f1e190f1e018864d0e621f0426e84e31892313c71583a90a3a149c29186270c42146c6268c350c3e0314018864d0e621d6419c8be117c60f1c0c28c39081a36821e3cbe117c6055c8e3916501da0e8c61b878b18860f1c6d043db986a0eae1d184b0856b059c2ee8c45006e0ad462384cb0756300473083bb8d6231421d5c0db099626ac12482cf06723a5435784ef0fba208c764829d18a2187c8f3864e856b14841ed87c70f9636fc3fb873b0c9a300403b8c3903ca17740b3814507621552153c077041e1ac462080e7054e00fc8288e06854f311420a8edc846b0b3c4198c40831b01dc9094183857e3142072cedb00ef31440078077188e03940c182cd201230ea0c3c3951869) (ReplayFast.packedGroup 6 0x12c61a284b0814b029462842a7898603b401284e109c613746238c4f189216043c5841b054d1a4600582b1056e31043a38c008c430d0462344038992312a200c62518a10a3675c828c846b1354152823518023f2c39242a98042312a153c487078a43f2053c0a701fa30d2053c321003e002c154840118a60094153838105461a7c064829b0806311c05680ed014e01cc600816900163fcc0a08c4f0a3614842e98c4d0bd20bba072c00b02de04fc0a38c4f0a3614842e98c4d0bd20392053c32100160aa42008c53004a0a9c1c082a30d3e0a6c152861f0806311c05880a7004e00643ab8dbf0f961cdc22782a108a6001c20d8415189e146c2908063189231142ea85d3189a3004332858d232646e443786168b7306346004401866a310c190800b07021002201c2a70aaa314c19a84031885155601284bb87023932201c321003e002c2018c4909b203241c08a4a88070e0423f82a9054e0c840138019003e009472686690ce219e483f82ec85530a9c1548c53065e30fc1fb8e44865b12ec0a342a9854e0c8407680250552138427184dd188e313c624832d05460e442018c350a4e05bc25dcdc10751100e01282a706420cb415183a318863f6c25d432d804e006400f907f0552187c26e8c4909c6313c2708c47054e0c84076802500160bd461f832d1886100c73f839109d7215c61a42a9854e0c840138019003e009400580c907ee0bd461f8323188213ac1548c3b119e37b2275c6a706d60a72153c2a707ef009c00f801920fd0a9e61e800b0662310c1958e0d187d07de2658c49195207dc32c841723e50a663128333056e0a1c3c088350d2100461a38031054a00840058c51054e018c73e873101d20dac3e0874f187205dc1fb8c3505de004414c86aa87ef30e41fb900489770cb461f43f78746292a177cc3903ca3bc490c813e80d707c439a804f00423bfc61f87310f8204ec00580090022203c1988327187a31040358c0105323e247c282a5187631441538e7d080e03a461c42a789c20f1c62342998c3e18cc41f8c4680d7090c167806b23450a460f8804f0042058c14082830e621cd43e0874f240204fc28d8009002208ac62991fd188e131c41f8eff0c3e3e2461f428380423952140c1f1009e00840008007000600c409f8c3b0eae38747c287cb0c3e20fc623863318a608ae26583350f89030615780c0840b311c7e58c47082a131c2278e310fba0eec42f403f988a311c20a84c700a6008400584db040a314c01f8c3908ee015407387471cfa3a1419d8c3d187e310c31681e723c63bfa01fcc47098e0084005807701d2300473e8c3d0c5a0ccc01f420589b6002c19e874708ed08063e58c450042060c62384c7202e105476086af0d6a113c28e8c530c3e313c7568790830717740c18c4f099207ee8f88c508307177462891f10996060c62941f78042312465484c509d5060e02d8409188601c46db417989c2002c0b3c33d0e8d05160108c3d188e08dc7ea87810fc201dc61c83bb202d037603e82f91be5003e265800e801b002c19083290019003e0f2804f00421774358903909dd00363a38c408017312c00584c91175002e62581e1001e30e40a28c43040a08041048c3501de313c0b2800b189a147c0a08757101216e2005c00d1802002c06e4145801e3b6a00dc167189900360078c391896008400d8c3d001a01ec0008009186e07fc1008c351886058c8128eea801b312c010800d003630f40f08c51056e3a0c1988c43040a08041158c35186e050e03387310e9e3aca007cc4b0042006c61e81e1001e07e40fd8c01186a4214621402181ae036c06c400d8c3e002c6238c4b003630f406280c30042300403b8c3908da11bc6288c45189a18942ee8c53001a002c6238c4b003630f402881e10286467c28d81450166203c40287d909d612845a6857f0b9216dc62741458016311c210801b187a0cc41958c43187e08041048f768287312c00d8c3d00a207840618c491952105c27587dd0fb61f643df87cf101e1e94242832b064a30ec32b8c3f188208fc18782ee8043008400d8c3d06620a0c1408c430456051414840218c3e006c61e8183189a05e462882b7004200040a141838016311c00d8c3d03c20314061846b18a2311415b81830066314c43d800d80fa01fc61f8fe91891002e625801b187a131c0058c35040a07e46218c390662036c0068c01099e1c8c06ac2b718a100fe1598722801b312c263800b186a07fc61b807b03c2006c61e805103f230e406d820518860cc43e28e31040e313c06280c31cc61abc06a8c4d0a3a114c7bd861f0d56314a005cc4b098e006c61e805103c20034626803f1872036c0058527189e08241018c43186e03bc198839900f61f1470b8e3102c6300406ac47118a23aa4622400b989600fc61c80db098e002c6218201186e03540b287f081ab0354625803f1872002c6218209189e176c26380db00c230040068c4d003630f406283330656314c61f847108a6311471887dd09d613bc65486af0269035600d84cf1879002e625803f1872131c06d801b187a0cc4267800a807f312c263801b187a003c0fb81fd03f6300461b8c4f1886035c2938858801b312c263801b187a14840068c39001e07dc0fd8c01186e310c06b8858801b148462584c7003630f402881e117c6036c2ee8167007e))) (q (q (ReplayFast.packedGroup 6 0x32c007828d205636441528011187e017c6298e790e760eec61a87e110be3b9c627428d98a203a461c828d08ce30d2146c0cb1f0a30ec16080670e621d3c0748c39072239e47058c3f186e101c7c4824318860d947a442359882017405c8c11080a46b2100c24507420a8a0d0c00f0016146c2908c35074605720cfc2af064a4874007800b0e6a38dc03380c102be05ac0c3c39102a9060e157921d108a31420a3cc3503e239da0a0c17d00cd03b6007800b0a3614740ab818518990366007800b02ae055428d85330722313c36585bb0ef60f142bf80d881cb0b2462840d9836e30da05fc15f030605aa059c16900cd02a62718f7c814f136c6d9400f801e0b8a027c6671cd9007e785919908a9003e0078c470682029c621804f188202fc00f800b004e00640548391028d02a60278c41243a0362053c04f188202a461e80fd186a0e64072404f8166314c0548c3d01fa30d40f580a700160cf4154804f0e8e37dc600404f8166314c07e8c3503d601ec0078c47009e029c26184dd09c61d346248c4f0f96106c293844c81cb02fc90e80b318a602a461e80fd186a07ac03d800f188e013c05380250016061c3a2885901ca05043ad87cf0a36149c2908c3f078a313c62682a705ea195c3338c490836121c2bf85cd0bd23faa05fd21d0166314c0548c3d01fa30d40078c4706920d0c6218c3f07320d0407240b3855203f461a80a9187a0e5c0078c4709aa03f461a81eb014e01ec027874d0f961d2c6fc80a9187a18b414640a98552061c07e8c3501520cfc1a28339187e310c620839501c902a60548c5300f603f461a81eb014e02fc0078c47004a0a7411a8c4a815301ec07e8c3503d6029c02780bf030e02cc6df800f188e03b4012834705460e440544187801e188205fc025017e0d140c383810535036607e8c3503d601ec05380ed1c2e38940b280d8830f312c14b80bf0552187c07e8c3503d601ec0078c47009e029c26382350e9a314c3e582a10e3a313a0c1c5e9046105060078c4701fa30d403d81eb01da029c3d18521189a149c6278e1702be013c3a2875b0812067c61c81b91d4503960078c4701fa30d403d81eb01da029c3d18521189a149c6278e1702be013c3a2875b1d9606e42048ea3187102fe621800f188e0d0407e800f0c6a0aa461a81eb00f6311c02780a701da02cc6df8187015305bc62784e301c9003e054800f030e310a007c00f028230f405f829501520e440138019003e002c0a3d07f07f102fe05480fd186a051c0548391004a390c8d1829b188230fc1a2921d017e310a0a0c0fd186a0e5c05440bf87de0682007cc4b01fa30d4172800e803700cc010886909da3124250835a801f009c10084690792313c29680fd001e30040b580210a3630d40768141017e36fc39b82e700ce035461e400f804e080423483c9189e14b4626851b01fa30d405380ed00ee006c61c8c5103ca003c0a08c530eae05e43f0818318810f260108027040211a407e8c350b5e07cc26480bf180211bc29b40bf804e0804234851b01fa30d405380ed0792050405f8e1a879303f441142b587a630fa100c0a9072203f461a8025018e0a8c0a3c397187902a607e8c35009e029c07680a90986137c26c84e1189e31246258c5303e601fc010874d0f461f8428f8c4d08d6311462886b11fc502a607e82b51b7e1cdc1008c01015230f40a38c4106b205ac235874318890d6690e91af18a10b9e01284cb0976314a0a3c2e7028d02a61008c01056a36fc39b87551bf2029c0608359188202a40a34201856a1d5c3f0807708da11bc61c8c4b189a0804620814702f23bf21acc0a701aa0d461a8806281830abc0608351800a0a1215ac0fd186a0ad4172c1eb05c502960528c52856b03f461a80ed027e006c15a42ad856e13c4432401b80ee11bc00d8c38828f03f461a804f014e03b401382ad06720cec19b8c3d188630fc0f8807d028e0aa43e242ad81fa30d405380ed003e002c0648747019603a46008c3902c6079409f8e17017f36fc00080be834301f407e8c35014e03b400581f1034231041568c3d06720b9473e874701d2300461c8163030e385c173cdc50aaa314a0c3c0fd030d0b960d08c41055a30f419c80fd186a07c403e804f014e009426184df09b21384059874b189e312462987af100e196436583910d26187c15142ad81fa30d40f8807d009e029c1cc82ad0986137c27080b3189e314c3d786ca83430684171c0ff186d0ab607e8c3503e2029c07680270732051c3d683f4828f387471b81471c460d620d0c0fd186a07c41f682df01da066c17181a10afe1a3c1a88c3d05ca312459d8657055a1e1a172c0ed01fa30d40f882e30342029c03e857f0d1e0d4461e83990b6a313c11d804f004e0b94234851b0f461b2424182e685cb187c1728c5307923faa347c4df09b2313c2c08c4886a301f405380fd186a07c402782df0d4e02cc6df8f7f100e009c012835118a61c9430f8f5318a2312435986590d1d1c9607e8c3503e2029c076802708d2146c1ca87a286a30d1c31983508d4f009425d8c5309a23d4c62442e381fa30d40f8807d009e029c3ae875f1c3a02cc1718c3d0e4a0d1c35347439e063142392c4c301fa30d4013802506a218cc353cdc518a50d4615184690722146c36442e38ec21e243ae8e3704760e6417183510509) (ReplayFast.packedGroup 6 0x19c031815f00660364622846b02d50146199800d1802130c1548723188e137c26c8c4b189e31243588b01053207bc0fa823b186e310c61f83d31ece08dc61d402180160cf401080c8807f003460082b7058230f47c28c3a8043312c0068c0109ba31242708c471c561f2c39d87c91bf238c403f84e3189e130c010833d007e30f402880e500c501460068c01000600c461d8ded07220e84275403f801a30040058f750c4e0f44621400d801601540068c53007e38bc0c68c41067a014434d80c8807f00fc6238c5100ee30e40388c3d0c5203b405c80bb0196039c3488c4118960b9419284c703da22348cd40ed807e311c6288071187a18a40068c5300ee30e402a800b01f603b4620833d02ce312c0648c49098e138c20d8c4f089e36b442f40ed987a00fc628805500160ac40bc80c901da312a0bcc00d18a601dc1738c3881f7314435780511f263102028c00d18a6014419e837280e30034629805118a201dc61c805500160d1c8398f89225a194490d8c3f187601c40648c4b1e2e03ec35786b706dd03ee03b8c39001a314c62584e3189e008403e803f188e014c0288e6306460db4620407180fa00fc623805318a2032c0738c4118960c8c17c82bb098e42ea01fc00d18a605e4620803f189601dc0388c3881e7457c61a403f801a314c27080550016032403b8c39001a314c1a48c4302f21f32006c05118a20154007800d0c3e18943118c3d188e3e2461f8c4b0042132c358803f187600f411e802b082610742108c4523ea312201fcc51001a188c6238625187a187c028803f0172268c14e403f98a20144006861f0c46311c62586b1099600843128c3d1f1230fc19780771872002c236846f188a31342ee84ef03ee1f7c26c87971cfa310415d82f906b90036625800d189a03cc6238c51041e3104358802100ee30e42388c45030e08147188c4f0fba00fc07d400d83c622840798c4718a21ac401084d500a601dc61c90170fba1f84718844f08a6106c28d851d0a4231246278c3504ee136c006874c83c703cc6238c51041e310407386b10042135434380771872002c31d8e7d03c631142388c4d202e1f74718844f08a6106c28e82bf1891078e0798c470d0e18ec628800b041e31040738e7d0d62008403b8c39030e08147188c4f0fba136c07dcfe3189103ce079845f01e6314462586b100ee30e426f8c4f0bb603ec5d9846f0be503ee34380f318a2312c35880fb04fa01dc61c84df189e176c26c81e305121c5c33f867b0cfa19cc0ef8a1f17562cd45d8898307d609342fe8ca906190a2634386c50e360efc5da427d80ee30e426f8c4f1896176c028845f13ae27440f1c5f5028b1c7c8e840fb81e6312c62886b10d0e01441a6835501f6117c4eb40fb869a312c0638c51056230f422f82a681e7314407982c501e6002c0738e7d242230f2079c00b01e630f40c68c4101ce39f2079c077187203cc62780fb18861f340798c4f00ee30e40f484d7001a015400580e71d0a30fc1548a1c81f7135c62880771872002c1788c4106761d1a079cc51001a01dc61c80f3015e079c0f18c43186e483c13e40f381e6003402a800b01ce3a143a38c3f0676310c1c98e150efa1ebc3bc87cf001e002c3bd83f5186e0f140db857f0b1a31242688eb710b50146154818d18820b4461d82cf187a08dc07382a518a201dc61c8055001e002c190874709860144056833306620cac6258c53188630fc0bc816709c6399c6238c49189e106c2ed844f0f8e1f244028df905120e4477c85b70b02220a028cc510016063462083210e8e130c1678c3d054a01dc61c805118a605e42718c47189e18a40f4919a80a33144005818d18820c843a384c3059e30f402882d118760a9403b8c390c4a3f5c71b83370f8a07a462780fb09be312c0a28c4c866f314461e86250d0e01fc4508dfd18910c860c68c41059e30f41528c5100ee30e4190833d06760cdc6298c43187e18940f38dc514390b9e1a4879085cb0c94263862923e21f747188e371d75059e26e816684ef30e400581e903c6313c61b84db073616342e641ed80ee30e400785db0bba393c6274187898e39d2076cc47187a0c9401084c304ee314c26e84e31892313c07684cf233503b6007800b03d207cc61c8c3500ee03b460083a90f921f2c6fc873b00ce0d440af818681bb0d3462984dd1892138c627841b00fe014c01084c317c22f8c13f823d048630ec61f832303da03743a587c50d6e1e247188f4f089a113c32d85250a461f8a0f6c0c700160b8c0f642a798821adc90e84e109b2314c62482a7047a090c61d8c3f05761e12153c4d91892137c62784e118a6487400782a3053a0a9417182a70b710b8e0f981f50f310a9e026807f0652130c737887b1ebe00b420e8dbc851b08d462784c900423e1461d803100ba138426c8c531892314416086b100c621a439d8c450fc213bc2ec9216846b137c02e828d09be0164026800b18820a9c2348533186a05ac1ac873505c608d406442e380420d1419f8347188630fc62981f100fa08aa153c0210052104c20e8421188a312426282a7054a3e248968c3f18a61ad48fa42a7883a31140198421189221a4150c6b718a10a3626f846b0a5a31148cf80331892314402e8c41058e1adc434405d801639f4008c0e9187205dc7c28c3b006203a461c8c4b00ba)) (q (ReplayFast.packedGroup 6 0x30e414b8163031e0af4435403f803e00240008391000e30d40f8802101960034600803f188203a461c81631f0e395201fc01f0012001c61a81f1004200fc7ae8fea807f0e440038c35001a300401f874f02d204fa01fc00d18021cc416180ec803f312c0038c3503e200346008391003e3894620401f804200346008007186a0e44074801118720a5c1484013800e09fc1d2400780420034600800701d230e40bb803f00260a941be80768027019c61e800d18020acc0338c3d00ba00fc0a88391003e3824010800701d230e462580cb001a3004026801310d63a2439a8c3f00ee029462181e7236a0cc4115861f101e314c7cb84c50cce3122052c05d02a2008400380e918720f4c1bb81d7116a15843ff407780ce30f400f8e09007e0e447448c3f0042001c7b38c3b202a37ac6214067807e008400380e9095d00fe01f8067187900fe005800f02aa008400380e900ba003401f801f0f82312c02e851b098e133c22940678016003c0aa8021000e02e40068c011bda30ec01888390042003460080070022187c62580e900ba146c1528e8d007f06642988c46803f008400380e91872032c0068c01001e002c398801f187a091401f8e43242a036201fc021000e03a461c801f08ce30f200fc731001a300415980138042001c0748c3901960034600817700cd001e02e8007188e14cc6278531189a00346008c41007e30f40cf87dd189613242ec81fa800f310401f8c3d064a003460082af00ba146c00387310f823824267828700261142003c00d1802310401f8c3d055e0084065800f0016001c7098154800f00346008c41007e30f4157805d0a3600840658391000e313c29780f2800f0c940068c01055e0084269801f03d230e47ae864d0182001c76f8780803f0084065801e807f3104005800f007e0eac0aa403f9882017401080cb017202d40068c01001e05440528c470a6214cc62682451072313c1518e4d054a1194629802b18a2135c01686b3007e01da052c05d02a2057c6208021019602e40068c01014a1cc48d48c3b047a0a6c06cc2a500cd02963e0805d02a2146c0528c4f001a008405c80bf0c3e304205fc4d30f82114a052c05d0a36008405c800d001e3b9c1228f5d0546131c45c405d801e002c02e80dd18724014007800b073e057202ec00f0016055c010800d00ba01de7ae819880bb003c00581570042003402e8077188101760068c01189a003c005815d02ae394c0af8021019602ec1a680eb044e0b0c033873b0fc201740fd407781d2066202ec5d90ba6313a010c00d1802003c005802101b2311c62580fb00ba137c2708c4f18a607a40f98c39186a01dc05280dd189a176490640a581f60364623805d09be313c0f98147186901de07d80d9188e017426f8c4f03e630d40068c01001e002c0af817d02ae14c4626405d81f60034600800b00ba30d40f981e5189e30e405f80d9188e00346008077187a03ec02e8c3503e2310c005805b1eaa30fc0a087311c12133202ec0a51896039406c8c4700b6008403b8c3d064a003460082af001e002c0ae81570722057c0a087311c123a24142828b187e001430f919f1d5603246248c45068601746294141801a30040108077187a0abc90e806681e7050462640a581e6310c07d80e501b2311c02d800d1802008403b8c3d055e002c0a38c3503e6313c6db80a4828f312c07280d9188e01dc61e8021001a30042988533189a313c2ec819f0fba07ea079c0fb01b2311c0f881f501e503ee0a38c3f01ca0364623805b004201dc61e8325001a3004157921d009a002c07d87c500fe312426c80c90686314c0b3861f09e1059e03b8c3d080222820a3c0e5004201dc61e8325001a300490e804d00fa1f1407dc00d1802008403b8c3d055e312c39a80ed188a0364623846b033d03b6019864c81cf079461c40e59896100c627802100ee30f4192921d001a300415780e701ca051c62180d9188e016c2658db718a5039607280d9188e14b4625800d180202bc06c8c47004201dc61e84c51892060c8cf40e781b2311c007800b01da039c0ab40ed81b2311c007800b1ca60574073c53301cb100c62740dd830a055a00fc4cf003d0366625802100ee30f4192800d18020abc90e84c7099e1c8a03bc0770962008203bcc4b00b200841a6800d1802002c62882c7019203641538c47041e314c06e84e309ba0a8c6278c4907220b8c1ed8527065a0ea4001807681b3314406c845f188d036630f84c3001a300401086b7243a002c1078c5309c613746278c491c5638c43e587dd0e7647c442f91af0bae30e40af8230804331040108c5080e300cc434405d995221a420b864d0d121cc43dc848480a3485461c403f8bb23b443264021801a3004010861f007e0174010800b0c4a18a46298c47067a1d42010c02100ae016461a8c3d00a22204448802080a33f94010c00d18020b240108c53001a3004005807101ca30f431d833300a23a140648c3f05520cec70a8c430efa38243d788050e62019c0af80d9186a07c41cc8dc5055903960388021001639f422f863480ef1f2c39d864c80e30034600807100bb30f402e8f85187601dc623828d189501de0068c01078e312a038c02118a60034600800b0666014474280c9187e0aa419d8e1518861df470487af100a1cc40388c4709aa1c8a038c00d1802) (ReplayFast.packedGroup 6 0x59e62d8cd28103020462a8cb5060a32fa0b1c0b921dd038625484a71ac5028607080a0828f13042ce849f0971050e167829c82832d3423a413f808e010c0ee40fb90821b6c30540f38b42049428940ef8cbe1e9c1e540ed88b210fc46740eb81c2010404e40e784de039a074c3b914f5039e38b912f0c35039638f8f4080d30a5c85f815106fa14dc29c8deb09be082423280c9119e0cec034807f05a503762b38e9681b3265457040d58b824532065c67710fd030601482ed05e60d0c80540b38a9a3902058c567146502be33e871f1b3102b633f8263223902ae33991b718ea2d347ef40a98d323afa053c4270c15029636c86d51e3501fe023803d032901f611385f680f70f941ec896a80ef041c78d406b946a28842738a0c80bf400c02f85510aa62d4a02cc059068e437a033c91716c5018e26d8f688017002c63b8c6d05f231c202fd003170a400c2a78b5a80bb16c45cc404d809a246c4818541121d014610181b6809b01344af88fc809b153447d403f807e32bc0b48c22807f05dc0b28c1680672f945f38f18805b305451140218aba144a00fc4372365006e0ec8f4b00ea063a009c67905d619ba008c4911d99003e38984b6801b1a147d1400b801634d41808d1a80170c1417e8d1480131c540ef4007882e1d02001c6a30d5613743374001800e30d400d882100360e440088c3d0012001c61a800d1802000c61c816300020084065800f0016007c6f68c3b0062194c02f8c3f0e62090c3a7801301de0bba00fc00d000603ac010401b802230f40038c35001a30040018c3902c6000401080cb001e002c00d8c4106460c9c61f8c4318a2090c8d780130e62397c61b401b802230f40008007186a008400d8c43003e30fc3298c3b073a37b200fc01b1886004461e8009000e30d40068c01000630e40b180210196003c0058243002630dc72c802d006230ec165830f10ed006e0108c4b002230f40048007186a003460080031872058c00080b1015a032c19a828118a6017c398806b1115004e1e98f6f1e9206dc2cf920a8023000401080b900160cc41958c43187e00448fc8c368023001c61a80210012003460080031872058c0658142801300344334003800200840748c41064a0c9c61e8c430006000401080e918820c9c6218323187e0ca46298325187a02c40568007186a00346008009188e004439892030a3606842938c4d0152313a008c021001a30040038c35019602ca004c001064e310c1918c3f0652314c1928c3d073a2d92000c001015e001c61a8021019600346008c4b117a0d04623800d180213242658c4f18a618cc11a40018022004c61e800100070e74152800d180237bc2254001800e30d40068c0102d2001c61a800301ce00440098c3d073a00847ae820d0006019c39d87e10e7220943988783000e30d40f58c3703e600440098c3d0002007c62080b900162f845f18e3b187e002461d86a50c3e314435b91f11dc6102c7d7400984723972001c011002630f4000801f1882001c61a802101960034600804d1c2200b400180330062385c6228c3b07220172000c007186a008406580b9001a3004005807d00f602ac0008009187e30dc02f83d30e621d3c739813e8027001c61a9211002630ec11b801b0e6238241cb82848037004c61d800d180200c49088062802700346008007186a05a401f8c41242200440038c35004202e40068c010016014400981eb03e6079461b8c4f18723d7403387310e7638243f0801b188e162c629871d07220ffc74482b4803700840038c3503ca30e47ae81f3189e07ac61b9211016a0034600800f00ee3114150801a80ef012c20e8dde80cf0084065800d11a1004e9088013004101460038c350042032c0068c0100fa01ec0558c3f186e3fdc3bf403f800e30d401080cb001a30040748c3903ca37da00fc007186a00840748c3903ca004e065800d180201346f84011800e30d401080cb001a300462181f1002631040748c3902c6004461e80d5183d00460038c35001a30040108013188203a461c81630022310c0658ded187600c400f886100be00243ac401f801a30046f68c3b006200840038c3501d230e40b18c4b03e2032c02682a5234630fc77f87350505004e008800d1802004c15c82af007e30ec11e8c3c80270084065800d180201340038c35188607c400987c51c6e203c398801f187a0e64060401f8022001c61a8c4303e20034600804d0042032c009880f0e62007c6228051005a00c461d805d847a008405c80b5001a300400782a30c3e00ac8b0841d1892311c4318c5080a3001c61a8c4303e20034600804d0042032c0098e26803f00346008033003d004e0088c43000e30d401080b5001a3004007807d00fe00040048c3f1892004c61d823f111e311401f801f0e621d3c0b48ef0807f008405c800d18020a94157829b1879007e01080cb001a3004007800b01da017c7ae80508027310c0068c01000e30d40b4800d180200240038c3503e20084065839500b900466218013187a007c01f8c45001e01f461f824300fe312401080b5111e30ec03d8c37001200041c88007186a07c4065800d1802004462080eb00ba05ac03387310e9e0d4c28d846b188e05bc62785e9014d019e0068c010572018e01080cb00c5017609f8dff235100460038c350042003460080e90022))))) (q (q (q (ReplayFast.packedGroup 6 0x36c206bc0d71e0d0f6e16e82db21b60f6a0b5c0bb018a08a20b3c16702d205ac60384a3095230120eec45303b9086e0cc819504360572297d1651e4114b605b877681f32df47904017802e03e2292c01720b90fe600b83f88043005c01042a7802e0a9a150c01705410c8e00b83228593005c16442a9802e0aa2182c017060906be00b81ae83db005c0f64283802e0a0a291c01721d103b600b80ec81cf005c0734185802e0612031c01700c5054e00b815280d3005c03440a9802e02a2290c017111d147e00b91808443005c110451d802e3bda278c01722c113be00b916e89db005c86844eb802e44ba26dc017119d135e00b901c89a7005c83f44d1802e3ee2267c0171ed5133600b8f6c8997005c74044c9802e3c4a064c017019100ae00b802a89871a1438c44bd8902122a25dc24921e112c62fd86f11bf503be2fe82e101dd06ce0d98592894f191421384a7093d12be08e89ac851b109c14684a78dae1b647d5860a893f444482944858d0a026418e44838e5a224c35d446b85c220da234c3d9080d119e00b88990055115609e8bee88a722fc0ef44518a4e022a0abc0fd02ad05ae0b58c02889f30640bb8cb086db0db46598cb8889b05a40b28c2488971b5436e872e886313cc13b44298ff6465a121c3df0485106e2cd8516882f1a2483d4299813e075a05ec7110db6183a05ac0990d0a0c7a02bc607191d005e44880170762221a00bc0171145015609590a8802f22444438017075e21c200bcde3002e02f405a805700aa15ec8ae8298802f15d46f18016882b150c7fa44098bf618f430544078dca422a201c7170801042631c81090c691006334866f068646aa1b7c68906de1ae21fecd7d1ad2196469f40f981f20a9a1e9ce45063104a60948a7a830f075c01181b6806b12a401a8415030e1eec21443c588b611ca14fc6e50dce2db214dc6ed2161017e33f9040809b017c026427384e60ec41d689cc84e726e41df8acc847b0efc4db403d859a00f41e9829e807b0a6c11e82cd078a09cc01e80550c6a116c868429b85360f143198472853708f416683c504e611bc1ba829a87f30b2428a43f5880e103c66043db9c8a0c6a1e8c3d115d60efc4de43d187620eb44e9416798b6059c1e88c5c87a70f1411e837504e50f462548cd687931a1411943c797da26ba14dc29b068e18d21e2c3c5068e0f2443743c5859a00f411e8055078e0b341e2829e87930b3401e823d00aa0f1e8c6861306090f1623686348777343c683862d19dd0eae2fc81fd0be10ea63848f8287470f841f2894885d70ee417543a18e162c9a1cfc28f05a50e760b4816118190e6e645817318250e6603982dc86e709841c742c7880e0fb42028c631921071e0e38bb881170b1c39f808a861f0c3c4ba436f894619721b6c3971f65093e0d585c90b2109364d8824d049e27b21b0ca710a8629921aec35d06c223ac2a188de86c315142a88acc86bb2374558854b157d0d6e5eb8bdd0c7a2f3a1accb7b0a9e2f0a1a8c35103ad0d4e21582ae86a33f640ff434f937627142a689b6868b1c5c389892281c71c7c2d186cd097a038c19f43418ece0722053c42721aa029a19fc4bd1cd612da19dc28f05b1007e2b8801e866f14fc0c943358e121c2c52843338dca36e2198c7e91f1d0cb627386be8077159c0a8819301f200ea010c0210aba037c164841d0a210cae0a88e3c820b2294903897b020a299209bc027003a04da01dc1510326412401d813686531a843344327833a13d43d483cc864b43d44a2432384b6098c0154087837a021a190cbdd09ce2d42187c3ef12c90c361868cf50d663422186c6b70d6233e2182c381218d0bee1dc907685f32efc2a78b768423085c108896c85e3246410a88ae85df1fbc1c542eb87822352173c2471c8a39b431b416f82de165207fc0ff03690b9637a8afe85c70ec456242c98226048c01542b185620b9215ac48d23b9009601282b484fb15c413e42c7898e3b020a1c339028503362d38430805f00bc06640df8aba037a162c33b1c4104d626e81348587156479940eb83a203aa160c6750c290afe33991b683ff07fc6fa42bd8dce3eb215dc7090b0d0ae63399140856f19fc1b041c587c6071215ac019229d0ace38382fa855f16748aa42ad8b463a3a154c6690cde138481942a7808e377a150c3391ed507ee19981fa853b1c7c87f42999dda408a148c70b1cd10a36213854d23810a2e84b80b2851316a408f85711e610a1e1a7868b0d750a162fd819f0c7a1b4c05342838d0a0f5485b907e850311f4755847a84fb048c21f851484ef1b9c78d4265885a1442122c5770331090e0ce8ad68477138c354412f89ea3e3c2c28101025d08de132861c80ef1b9c03b4107820e1cba11ac5630a7508ae21384f3020e3762107d04f074e0ee457d42099f4a374a102cbd717ba1a245ed41fb89aa18b470041f78b9245320fac7150e0107c65ae8551122107be337866906861aaa0f6d1c30d9902060408c5518ad07ae29c80f5228907a60ce83df04220fbc6f287630799079e08e819883c719d430d41af82a20ff403f88ce834313f46d0419f8a82430a030c4c700c1063636186c10e3106161c0837f1f7237520a9c5370a6a054c7b1418387c60f6449f405b80b6452a0bcc6e71e7105be0d781b50406163a003c4d1000d05ae61884a5185d) (q (ReplayFast.packedGroup 6 0x28423bfd11715c91a96375877e8aa323842a88ab480cf019c31f86a48f7f159c3fe42af8cfa10ac90282af167611da3dec2c507620f0447247bb9f2e43b23dcc2c51b3618fc3d6c3b10772291a3d3cadb0a9a2ae2041c7a70dee020c16282090f5a18fc87087af8cf60dec28f47ad87622bca3d4c3b115b51e9e16291508d4b3e7435247a380aa1e5e21f842d09d91e2e7d090dc8f0304741bd821a82bb049c13384ec829f07dc8b5913281bb053c06e4083858a020c0ae8ebd0d5d1a7616288b683cf01d40f343f386f64512117cae30a9a2b02093c38f024e13b20aec789045e0fcc04182c50f021abc03a909b023a0dec13384d708b618d434d869d0442423c0c7809f016e05723c0c789045e020c16284610c6a1a6c34e86af023a088479446af87623a62117c08300461cfc30b822e87e7020c1f987890d5e0ec43c0478787c60f644f74781858a3a62357c07521360de41bd82670056197e215845b08ed10561f083e313c10fce04180230f3a08be3d183b10dc61e043c381c10f2d020e3c4861701060b141d8896481071e2411780830f0a1e2416286e307820ec43c5885d0fda23b42c38eaf0aee3c8c5608acf084a1052117c3770305052e1f78b0b0a9a2c5a041c78906ee060c1f987850f121abc16282e707f60f041d88083080a103c32f822f0295197e11688db11ce230c1708cf0829701d47da82db0492099c0a583550c663a2c276422f80ea04942b880b1045e065405b8ef287e71e241bb8183058a1e241bb834d0d5e020a117c075024a15c40cc819503f208ba041c6e30762020c591882f0f6a104410a8ae281072c8c30f8cb713fa2124423881d0f1a2be44428a9f0bfa0b841f983f10cbe3c9c18480831ef11e9609291948f470b1465b86490f460fbc4e34785858a0ec43c247a39392192458d4799871e0de4084845b02311e5e16289b30c922a5a312c01d0135052e1628ac1058a1e2c3718847102e1bec557814b15ce109c88b86df0c1d052e50c8aec816301d4230814b04fa02c483886248f2315c48c5478b8e0e2be23c4c3b1058a0ee45274787858a27dc324899e8f0b271c3248aec8f030b14573864913811dfe37686ef158d1df61d88aaa8ef70ec44df46c78d8e0c623bcc69b01911dbe1d888e88ecf1bdc107476384d2426a3b0cb9d0b622e323afc2c521b91d7610185d28eb70ec43a1475987b20f8c504461d84d218723abc70b0e0e2c7a3aac6dd0a051d461dc8a3e85df0fa4177474f8b3205ba0d5c1ab1e111d361ec83e31405158608e85608e970ddc3a2c2e71eb51d0e1e088e28e830b146cd473f858a0f9a39dc0bb06e11ce686582d68e6f0cf416d473588664222397c36500de0b7238ec3e307b226843258a08846b054411a443d887a1bd603a871c858b0ee416286f50c820dd454246f58dea0ee439742c58da6177c162472f86ea2a32392c70717b1148633a902905820e048de91230a420df4200472384d6097c015471d8ae211f230bc67b0c2e09c46ea871b885e13b237ac18505891b4e1ba864c8d97043c89a46c9807a18e2363d0db06351ace2ae91ba8c5b02ec062822e81c718b433e86b301c51b0e45688f5010a232235fc6bf16ae152c48046bf8aa2150c48546bb8e3e15dc8858f231d56137c27091d28d73109c0bc46b38d0e3f32353c3e9021a09da2ddc5711e6e16ec8c542c5858a43e2352c9150a9a23fa350c6d30c1d1a4e1dc8a6a858b0b1431f83750d230ee45424569885a1452265c67f09961b32099c1330ad11a3e5c48bab10222da2321c571221515a64ea8643178d04ce31f864913b1009685381330b3e00940d285688ccf262c5148085167d0e0e05b83828cb719cc34a86c48ca7406c28a85170ab2166c2e542c586ea0b12328c4490a550b16162864d8dee26ba323cb5516c10466096811883070f940c1462d8e3e3cf22c0c21f032d0ffe38f867d053a07b42c042eb8e2e1c5436342c585d60dd416283ff2021017e1b3805e83e307c42a1854b12090ffe8bc857707fe01d48858ce308be0dac2668ed3032d0fb61f29078858b0ee416283c106ea2362162d00105d60a5c65e86e307020ffc03a83ed238a338c16c834d06ce135c1628117208627b453d917712a916de2db8b870aa624422dbc54720a90ffe14b91e1074a18dc270814d0d3a0324291806f19c50b161be82c507fe05342db818e8c4f116429c4625885a00aa310d191191d185631f8bd48c27040413b40f781ee06d2175d0f90c7e19141758bd48bef467c23b4593854e0662175c5930bee0dd487c864505d5181e3038b830a962462303c5530a8e24322fbd0f90c8a0a5c1c0900100ea0b6426b913a8be7157c0a880752092089c10f85f305260e941be8e0305b517ce2af80c90bbb117488545d98abe01d411190488b9b054406e4119823200aa2e4c4f300ed16ee21682c880fb443403e45b9867a18da2c9c6f706ea164a2dbc11b09b5090688f82408b6b0ee453445938772191a282c70717950bbe279810d05de14122c5c0f70261041e2a881068ac30dec2b045878ada03ca2abc5571e8516161f591888a6f16f429b45818e3e168c2fc45618b4a088c7808c33015e00e48a485f48aab34642de8ef50a6d064e2d2822303b207fc0c9454f84160322299c69f0d420322123c24705e500ce04280328a630b8483744538172) (ReplayFast.packedGroup 6 0x83e2bb822303cd042e122810f01630d1428f4057804a0b1437b820f004a0b141d8810b15d20f5417f8af50e0e0c6c1f8805723be0574265845b111218d202bc0250762042c17f83f1058a0f5457a870706362b7c371896100ae1e941bb80b110922b5454d84291595042e01282c50dee042c10745518ace3c8c02d910a8a57159c2ee431b86360ec41f88577004a0b1408582ff07aa161c03a80931d5e1e0228cc0751e461efc22344b38aee12ca122c07504460912085c2c5004a042a282c6151799132e57a802313f20b8454d44118856057218ac31514f90fc601282c50edd0b8e2ac827188c20fca0d6c927123d024e3c481ad0125042e0818d8c81270b1404986f7021619141e8410b804a024c085413b88b611e2049c0931d5e09c42bb86450a0a009475786e310821fa43fa80990c8a01d416286fb02760b8a138c025012615dc39286e310821fa43fa80750df60094162826b013204ee8f58ff5020210940ca847902761942135c3b11595024e3c482c50126040c084c26b021106b61358103035909ae138905e82170b146c6410384d61c6c7144093858a1bdc02b864507a2015c32282c520ce3abc02b8025012601d4322815f058a427c04c86450f120b1437187070e22210442e88490f6e1fa43fa880d103a042c35886b70cc20ec456c8ac509d213942798811042a2b240818621082216cc1bb8449152e14ac1f88e1682171b8c1d88e3315b1015e012805707620bfa02bc025058a472c0128eaf16b2026475782a5004a0b1402b8707206d015e01282c5206e0ec401282c50356187c02b8aca81330ec404c40578dc621043f4802509e647ac081810b1b42015c3018601113e227432788250e4d1306322874087b70f6c320898684d709ac82f44b388723c8a24cc5510a9a154c46e43d389320f4c55a44998a9a151c55843f795be153455e43e7975a18fc5d943db931a18fc4c443d5858a2ba431f8af086a715342a18a6686370b14012876685ff0b14574864913850b5e4bc91eb12f909b656f85471595099655b8543158906ae37686ef159504ce1f0894c81eb066407a819681330b1455e8645156d024e5ac86450c8d020e16286f7041e19146cd4025804a04cc3d182c501060094049813305fe0d9c7ad81ab0132428a099c73f01060b5c049c083004a024c099826504da1a74166c4ed085a226a132c2c50f31082e1fd822d041506c621f80470a3104ce39f80938106024c7ad82e706ee024e0498025058a37a42b890dc8127020c099874501060d9c099867f0d9a1c5401282c5012606c2099c377058a00943c5837701060d9c33f86cd0e2a009416290cd0127096c86e80918ae2144c2b88265059100960418091004a42840498133001a0d9c7dd809986aa42b43a44093804a0244041886d087610ac04984ed0e7d024e04c8367016a0d5419183f70fa1009604982cd004a0bfc04141a38c7e2c72049c083004a02440d18093059b020c0d1802505070d9c1308f5b1c8a0b52049c09304da06b6162810989da116c084409381060b141bc8109056e116c04984ec83470ddc012c73f0106024433f836702fe46f401280b9016e02ec047807321da132c18f831b0e2a096c17a8f9709a60f5c01383d5147900963dc808306ce0d5433f86cd0e2a02440bf805f0dee45e434d80c9004a06c40d182830a7e0f5c03a82cd009a3a442238dcc834706942ca914d2182126420f81fd004e11dc03a8cd4804b020c1b3809102fe017c16286f7004a0d4c29f83d700ea013423083f722890096048808306ce0d5434d91790192068c33f86cd0e2a3c940d681fd2182126420f81d908ee01d4012435385060b147da90dc835b167c0d6835287a7150c561435386ce33dc064417f812602b2048c0830cfe05fc05b80bb06d2132c1aa871506a60234048831f0636130411f8e6d0856134a1a9c08307a60d4c39f83d382fe02ec05c808306d20d54356874b07a50f5e23d847d08b6111a1e9c083237a05fc1b4867f220606c412489470c2d0bfe341813282ff020c0bf82ff06a71a0c3c242ff8e7e05fe162817f01060d9c1aa869b05fe0d9c7ad8261112d0bfe041836706aa1a6c16bd1bd0f7105fe04183e7237a05fa0d5c3670cfe06ac7ad417f81060f9c1b3835502fe3d6c1bc83771cd906c61e982d482ff05fc3af41ab9b22098439c417f810619fc1f3836703561b1c16f807523060b140d8824905ae1a1c37b8d9b217a28ec5248f3f02fd0b5e04183e706ce0d52141c249058a1bdc6cd90bd1476292417f8a408363020c16b83e6835b06b42ca41ab810606ac1f383670cfe0d541ed915b0d5a1d241fb80c307ae06c41a9828287b70f9c04181ab00ea197c259826309a506ae04183e7035601d41b3867f07b5185e16286f71b3642f451d8a19149112ce04182d786ce3ed20d5c08307ce01d48c187b907ce185c8bc80c90df601d4041867f06ce0b5c12482c5230606ac1aa86f71b3642f45248a4105b61dac31991908357020c27c836706aa1f4433f807505ae1c5415a8323035612cc23b875305b50b5e1e982d68fa30d9c33f831f0636096c8b9461781060f9c03a91831d5e1ee21f3c2c50f0a185c1f347cd98220b6a1e7c5ff079d1f2e1f183d914091f261d889b28f8f1f1c583477f8db21bbc375902d0efe2aaa323d0e30c8d1f1e55b8b6b1b2a))) (q (q (ReplayFast.packedGroup 6 0x39c323401587621c1c01286e303921a6c2ee8847108220a442781c5077e0f4c28d83f70bfa43c41998f1106de00dc1bb832f07aa12ec02b869d0df214046d0887d154227c4078841904963e2c00a469d8efe390225dc9bb136a0a344db43d583921b8c38383b1004a1a6c2ee8841109e07141fb836f077e211c40b885d0ed20f5425d8aa10a9a2a9a25dd04d12b22ad44f88215220d0fde1d880250dee0f4419280571f922b921b7c1c9004a0ec40e283bf0e0e1b8c357869b0bba211c39688290dee17f4878833304920e3c08083d50df20d3c6d080570c9213f43d383f706de2a821eac3b1004a39043bf80a500ae26da1e9c3d307a9071637187070762009435781c90d361774420884f10ba1da437b812506ee12ec34e895d15b22aa41e889f7152e015c0e28ae5033a3f244a08ad28d3b43c4124900e897704941b9900f09760f422eec3770bb91a6e0e483b10e0e1abc01286e3023a1a6c423878d077e426c1bb824921e22a5c4de837313ee07042028d328d371abc1d881c907b2122c8ef83bf0cf70ddc3e4448b80461e1a197ca93152a2a5c1468a90864b441455b41c9804a19ec38383b10dc61a6c323885d0ed21abc01286f7065e0c941dc80d91476366c10a89df0666021421281c90ae2040428a432f8e0e0ec4371869b0c8e211c414885d0ed21abc01286f705ee0c941dc83bf01b228ec6cd821521e20ccc01b84250f2215c452084811e1a122c197823904a614543b881010f063794723469b804a1e2c33d45018e0e1b8c42388170a9a14047e290aa8cf71bdc06c8a3b1b360a3485e401f8d5e049400f4663909a213c40980fa8cc3182c36f85088ca301d4157464f8aba379a0ffd1bd0bd506462b182230b4a047478081d900720644327837703fd193e2b185bd1fa1192e37b80d90a9a42f224fc26f21350e8e4a5849f074512be11184ae81cf0494073435386a629642a38a5a888b467c23a40e781ce3f9c689844509d9192603a9182886b0f941f188a6824f015421a812686d319fc05c836920ea0c62323c3e507c22512321c71f0f76157c89883ab875608a2319c3d907c627fa310c3f30c2f1164276461595962b1c20b89f28c070ce415145cf8d12120a14cc67b0b9d056e0ad8f4b214a02dc0fc82988c0303f40ac45dd87ca0f644ab45b987ca0f8c49e43df87be24ea2b0c3750ac10b9619c85b8851b153414640d38dda0b92030c0d300c10ad62ce82b4853f1b8c14f455b8e0e3392145c54d051503ee37280fa814b1b3c05244ef8d7e2e42155c2ab2339049e2778126890b121433184be898342d445682171301086e0248ec680af015c260855b0a7e17741bb818306ea04741bd8075230a086a2eec26123be0ddc80789690a8601d48c2897e8ab7130402b80250ab60ddc0c184150ec60dd484d874d0f0e092437789e68ab7130402b91bd04c2477c1bb874b06e6403c4b482ff1b2e048425383f109da01d432f451f87c60f6446244d787c60f6450044cba12a1dba260c05706ee0dd41ec83b10782236a255c3e507b222aa24cc12b1fd910561f183d9140d0fc61f283d912cd0bd627680750aee116c2158478855b0a541af82d2853b01d41eb426d863e09b418e40b5890a02d4136c35f05e909ae024844683db13240ec405b930a340a02bc10306ea0ddc357805700b6161c38f80750aee4494885845b0422111c33e82ad03da0a72108c2671ee1016e1f88025082a016c35741ab842240ba02bc37506ee015c24c84ab04da161c0d580250eae39045bc854304d509b60d5802506ee1d5c72083b104d912ae757849986ea015c3b7446b8232135c1c7405786ea0ddc2358057004a1b8c591849922523abc212829b1c820ec413291b115751266591846b00ae009437b83b122fe126414d835d1c81126601286e3227e10946dc874289130ec41ae446b80ae009459184158d5e3abc14d83c51c810f561ea8e4087e31c2c38383b115310f5637686ef0ab62ac4551828d15890f161d883d285c70ec424c40578f46015a13ec4890385015e1bb805700b709f437a805b0c85015e02b8797205d084621681192035015e1ba80250422015c17182459c821bb437783c111bd0846116870b0e0e2fd410888ee80af0dd41bc853f00ae109428a8083878a046202bc05705c6091202bc6e3076246c456e855311cd00961ea8083058a1bdc1f883d500ae009420a89e90c9610a61f0899c882b009402b83d506ee1c721f8c6830bd50f561ea878887bf008c20a43d58206020e012808306ee00941ea82c500ae0f641d88a9a87ab0f5426043dd87c221521eac3770c8a015c16283b107b22a5a18dc3e114890bfe1ec83e512dd0b365d1823b2265079e01187588217042c4b883dd1285042e1ef83eb1411024e2bb810a80af1e2402b86410c96024c1d882c5020604244df40938762015c32586410c8a0b1457289bd06360b342bb82ff0126088c0f38d9a85ff0b3418d85870f110b361d880570c960b1432289bd06362b9c383864115ca1b8c56c82cd0126211c3c68d9b15ce477c84d837713ee09242358a96859b0b3418d8057058a0ec43228ae70e0e190457286e305fe2b1457b81250f4a007c56984ab15510b3618d83b100ae1914162854d059a2ada18dc2c500ae19143ad42ff9d8615648738aa90b5e38b2166c78904fa0b32122c9091701) (ReplayFast.packedGroup 6 0x2ab40f48b308bd733ec0b28cc48b8f33240b28cfc88cb110c16785c683d700b48528e7103d6030c05b8465090900ce116803313f90fd61fa85dd919a235c6348d3c87eb0fd402e85c7999a059468045b98b7205dc0b28c128b7332ac0b48c1c8a6f0ddc29ac4ed01820fda158ccf317e22fcc67e8cfb19da3ebc15845058dca42e2280c377057210841f944eb92420ec447142b98ce60ae433444bb804e166c24a816e895f030c05b8370893f0f041d78962893b0fec1168c2100b5122e2e588d71ae512161b891cc87eb11d40b283f488eb33cc68286b519f9113e02e893915be2b542e38aca889b33cc35b8cfc8887333c0b28d028867446413b4419921e246c4818921125223dc1428930880b1c243858b1087ef0cdc27643eb9696373c16d43e7856a00aa1edc45b08f50f5622d863487a7109c1d443cf8a0a19043228bc6872f01743228b8d1c922e72167c2cf00b90e4e3378421083e11d2193c05d0215000e17680028217042c5928999174e0c9c5bc436f8192117c23d43698abe18821a7ca27079e2c6219bc48f1d99071e56f8919038e2e0c09e8cde865f1a245e3431f88e20b6a18dcd830b210be61ac893481b30be44984033933603645a883eb006507260fb81c90a390c2631e864517ad0b3e16782e10c7a1d82170cb9f0b622e4a167cbb70c7a2eba161cbc3175216c45cd42bb99ba34346bf8a4d1b0a149c0b28906856f467c145c41f08e50a261ed86e31626042c02e81ad22720f9a139c45b038909be2738bc284cb0c5c18f867920e9092e00e84230a7a40342e8859f091a42ca0c0c53d030214d211ec37b02a908de7db80270939086e33986cc84273a4427641ff9a1a059466e41d98092107c27641c9892603220e2c2cf0c7106a624784ec8007000c33541a186860bb20cec19d072e0e4c665419d997634aa0c8c44d089d04c6013801d02610426763838e80971a04219861a80930124025838e81e31a245c9405d80ba2f02073cb5b027a2afa071cb0705c2284206cc9351786084c4cd405d80ba2e9a052c92515de04f45c7409d84360e3a02bc56302a214da012c0a51c8100567c08fa5002a040c8a8401f86d2027415b401587622bb47d2801f0762009400a805681671b8c0d08e4080af0ccc3718707109217f456081c90211005600a86af00ae3e941d880b3002a0ec435780e7032216e202bcfa5003e1c1c1d880250dee1b8c0ff80d9158a0f4455b826509e6015c37e8ae5109a17fc42140d981b23e940ff801f002a1c1c1d886af004a1bdc37185fd01e239044178847066643c441d88290492426c0ce80e3226e150c13980570c290676212853f0b461b8c34283c9096e025c27684211b4211d427e8075047903c600a83b10d5e02ce05980f081b33e940ff801f0e0e0ec4357802501b2099472083e301ce27da06cc3b11f4a07fc00f80150e0e1abc01280d91c820ccc29f8425077e067479189b6833b150c2138aa281b30364078c0e70b71036611185a5023a426c0ec82491e960cdc4f340b3895e06a43c3401f802a1abc2c38fa4802b00543ce80b307621c1c35780250dee1b8c00f80f101b220bc420884d102a0fdc7e28425077e067429f8f23069d067638380b3003e03c41d880d90dc620bc42683f7004a04240598025003e0ec438380f101b21b8c417884d07ee210440a8fc5084a1abc1df819d136e1bf429f8f2281e3007c059801507621c1c35780250dc6039c07881c515b217f419981091092072627e86f90e55071635783b1002a02cc00f802501ce03c437b854d02120f441fb837323be0ddc42681010242257454b876523da13b415a8ad282131c1c8788e4104921b64309838e81e31c1c3718ab5077e26dc42e837323be0ddc3b481010242256454991ed09da0ad455940e787b20efc2ee91df0cf5007e059801f0029036624585b88167005438380250dee03c405980d9217a039c14584252111039e37b85eb002a08dc1ef40b381e20ec438386af004a1bdc6cd80d90bd642f407383330166109437586ed0f5a3e7c3a840e78dee03c485e864b0bd6366c00a83b10d5e0094073884d0dfa3f2436c86ed0f5a446c3a884251f3d03c600a83b10e0e1abc01286f702121acc07880d90ea2049e37685471c8103c622180f110da0f7a084c01507621bdc06c81270a8e0422093cd9b002a0ec438386af004a049c1998e41084a1bb43278750824f00541d8802501ce213437e86ed02133b0c3a840e79056204c18d83df0bfa3f147c88425049212143234015802a0ec407381090c961bdc1df8103069d042601283b1002a039c0938fa50e0e071472086eb077e04244da80570ef9042638383b1004a390436c83bf033a09dc08083770dd61b8c423878d02123cbc3e4899f126e0b840e08085080a0c220cec3b103390426357876302121dea0e2c3b1002a039c0938fa50e0e09bc7f3838f084a04040e28179156907167f384250e0e0efc1d880251c820a2c0cec9b700ae40b2093c01507621abc09385dd093e122a093c01503920f7a073c01507621abc0e28fa5024a039c0938377049614fc79b828912b62a9c4fa8ad1152a12040ce82e105750a26092854705861bdc081827284971abc00a8025038a3e9409287071c8207fc2ae84eb0a2907fe37686f704e6015c35241c98dee07fa0e2c01507621abc14480f18b72)) (q (ReplayFast.packedGroup 6 0x110c0d68a4300ce0d620d6c3fb045a00cc02d826101ee099c05680830e5215f42378471083502b62dc808396fa193c1c680b7013602b203bc07700b609a4130825d0106184c63a887305d9020e02d83fb04ce08b40198083058e09c4016804d05a2290a041c05b006615f423086c908c2016c13083fb00ee099c116838d0b1218d42768b7d0d2a197c00a8e7b22ae02b203bc37700b609a403b84eb010612740d689290c7a24c20d6c6450359020e019805b04d201dc2758c2107f608b40418271009a33fc6ba82f10c8a24d2041c1bb0066016c03b80830af906ee02d826703760b1a041c46104ce0984116837b071a38fc31c8635052a0b3429b91a7010501866af8d031856333c0308d6e837700cc2be846100ee016c1338261045a2df4327838d0c7218d46cf8ba307ee020a03bc05b04c209a401981bb05a20f2c1fd822d00ee03dc225c44307820d6a20dc37b071a13b429e84231ff202b203bc72907f608b45be901300ed0f2e02d82d107f608b401983cb04e2013452143cb80b60b2e01e846f0c7106ee1fd805b04ce09a4130822d059606ec18b864f0322068c2dc4317818612bc3e642cb805a0b1e07e862102b106ee02d826107f6099c11680330afa11841c6858906f618e45be8155059602dc04d807780ee02b60dd849e80ef08b4163830e80b708b4019838f06ee0de404e810907f638a4020806d00ee02b416e82d906be0a8c02d8de30e061c04852853f0e260c7416f8317184212ac04688f307961eac38883f58dca13045f8431787f608b42dc830f05120f941224289845a1c2c4c28c0908aa2a7a122c30f041730242e48b0a82cf2e640b381ab8e162c920b3c5c9075e2af202dc37702ce308471483fb09d6016c49a4167845a059c23c802d08c242920b3c1ab0af9016e08c822d00b50466322876e811b08b44c28bf280ef01b40208e2906ee0fec098822d05ba0b6419c82a30356429403b802d0e0630840268d211a9e33fc6ba8609098101de03682dd05b20ce41bb81831c520fec116853f0afa1c0409c87130e2a12bc1b88eef01760e0c046831b092e01dc61088d70232354469186091af101de58983fb0b72059c1878b0b0b9201dc27a8b2a8357118423b40a9815217446e180c7090903de1e09156804b112c01240a9818602dc2424033806609740d58033015203da0f5c3b11269068e65b81a322ad04ee1fd8443196e2c742fd850481530ddc054412d8fa624d208cc22d09821b0c63340a9815200cc1308119025a11bc23885170e2e1c5487d412d8ab20dec0ac856f045a16243cb8ffd083603fc0414119871a00ca054c033015203de1c687970a2902a63cb803304c20ddc0c183fb0ab20dec0ac838d0ade14fc11682691ffa194c20d80ff01061624237803d0c72119465b9157048a1914144408387f6308430d403386f206ac3cb803301060ddc381838f025a188485280a91bd20de48c5851101ee172c38b820b219a04641af874704e6115c15b8422815308b41fd802d0f2e30848c585cb11ae122c68085b71152085448d408386f206ac1bb80331b921c0c1c7812d0c42020c09d80730f2e42948c5851101ee172c38b8715041607ac05486c483d7172c11683fb002a184c8ab82c3088635446918609179d04ee1bc82d905ba0d8c3cb811902760a8a041c79703d637a40398377025a1884852822d01461c0c1fd918b0a22172c38b83f51b3e29fc18b85dd2316172c1bc808308c90c5e0c189fd196e455c18b8c6b0c8a181a1fac5cb045a0fec16a837122d20cf431b80150c26455c23243179842455c122854b0766154c56141eb845a37a409680a30e060ddc1fd83790f2e0464310918b03d603dc2e588d71842339c6808c81037a22a2019c37906ee0e3c2b5856f0ab2143c28690a51c5200cc18b83670cfe3d6c16a90cd0232391424790a2862f38a4116837707f61c8438c84c30cf200548ab89350b72110c77d846f07ea39147f0831687eb005431c844e80670ddc0c1838f0ab215ac2b7850d0a1e0de433d872908de0fd46d180331b3e3f841aa8687068e0a8c63a80150232108c23f8bcf1f9e2f6a019c38f214a0de408083770c720b548b3818d006619cc3354033845a0fec00a86130066110c227cbd7234a0ebc57543f58cf611bc0398729071e1564852856b0a1a143c2b7853f06ee0de41bd87210e32113c6cf8a7f0c823bbc18d83f500b2108c23543f58b96060c11683fb0c6a0fd465b9157163a18fc122464186f2030c06281190546108c1ea86650385113e1c7850d0ade15ac33d846f00e61ca41bb81830ab24294287853f07f60de431c82d5095e0dc477780c7067a0c6c08c85d3084611fc2278c2111ae35b46a88c811a4635e46ae8d93006b182401a444f845a0fec232844f22ae2c7432082448cf70e3c28783790cf602e408c868188ee0b6422d82a28cf70e3c287837906f619ec23b82d905ba0d8c151845b08d519ee16c82dd06720dc2327c0fd02a90916589824522ad192e4fd835715f5191e6b28d3b0cb235da253cb7303822c2211ecd9712d2129c1f841f983f208f230dce7b037622a20f4c16703d225da0bec17d199605a4613417d82da05f460943298cde0ca417646159ce20e3430a444d87f608b42608bcd196e11346814615895e0b72309c0151842232c4788921125a1b940e041e99606) (ReplayFast.packedGroup 6 0x2b633b8ecd034219a2054ce5b15fa318202fc05b00660e3c090837900be01d405482dd05b20d8c15180ad0cbe13b2056c37900ea0b6416e8363054643941c7812107ad02a6019805f07f602b4054915706f20bcc03a838f024204241ed84ec8213081435180dda28e3502054c0ad22ae016c019805f071e048408883fb0a6a042405180a90b960b0c6b98c81142a2d44042899a815b016c0198103053e017c1c78121022204040c180150a6a042405180ad01ba0f14054c10300ea0de41c781210262111c20e81811d5e02a2098c07506f20e3c0908f9f015213b422c818081bb2c4c0c188410fd20fec63f8667162644dc0bc8f8f084e0ec455240ad815a052c11740ad820632dc589829f105e213400a90d9015a2c7406e90e708c23f4c2e8405f86f200cc1c781210222040402d81830a7e062c0c4856700be439416e82d9053e0d8c8b382a318ea00545439157027503fe5869171142d017e1bc818302060a7c07f91570742017c1f385350866019a02fd15707420a7c0c183fb01461c443d5805f0262042409dc06704ee13cc5cd41318586172c64081259a0206f44cd40ff82060a7c0c183fb002a0a6c29a80a302122c4c07f85cb015a210472083270fd20e5c3228ce7190234040de82d68213033424a84ec819b100c0b740ad820632dc14d829f1626210472087e90c8a2e947c78b0a813b2c640e08a2680cf129c509405f879a2c5482b897280b70fec0198125201e09741bd805b00ce455c23580cd00be39ec07f808d0aba15a2046c2c30b96339c6518c81037e266a033c5730a261c5437f405f819a166c25d816f092640ea02dc033024a00542b885130a2a1c5c0ec840080670ddc02d8575006604b2020c11909d500ce02d80330aea019c130809d06e6042402083c900da04c408083fb00be455c04690a502fa16e40b585e90bda3b942c8849703d102362af83f302fa118473880c304020b6202fc05b006615d40338261013a0424036847d00b615d4033837300be00cc130809d021201b402083c9002a19e404690a507f6041c05685b8820f17bc2f68718815b016c2ba8067002a19e429f837300be00cc130809d021201b402083c9011a429418e868306f20c3c65b908708ee39343348b4d219217bc0c886451b2e059a046c55f07e6118422e81ef0aaa0502033c12d00ce016c019808d04d200cc02d8067011a1c7c1fd813b0c0202b400a9157020e05f403982d12082440438b83aa820f005454381830a7e041a056c03300b6019c046813b0c02099c38f83fb01ca19cc32d821b20fa0b4434b82810bda02b40d18190827700cc02d8067011a099c1fd855f058e09c409d80150c86455c38b817d05a2410209dc55f04ce097438f8501043602bc22382d108f9023638f838f06f20274084810106f6010403680af08ee0b6423e8e4d0abe05143008f41002a43043a781e880cf019c09640838ede396c275406780ce09a404186010066092404683fb027605f4168803d02c605c61d7835c82c70fec0ce8d490782192a09dc0330106060c29f83c10742041e5cd8b7b0b92266a046c183061e32dc8ab81f11cb6059a041c03300ce09a4133825d04920fec02d855f058e09c4046817d00e6020c04dc0150d4608146bb816d19a1020e1fd855f02fa1ca413880831a3216642de8eef049e119a041c3fb0abe05f4083853b013611b40418b4c820f1714114844a819f0f3c1ad409b8abe14ec22e81ef0e261c5c2f8408d853e060c1878cb722ae2c740d186eb1c6a205c1d988470faa1b740834067825a00cc084806d01360e3c04e8e2907f6016c03390a5011a16e204dc1631b5e0b72046c183061e32dc8ab82dd05b20ce46d7847d032214fc3228166810719dc1194067821201b41bc838f0abe1854138802d02c636bc8e6405b86ee016c041806704d2098409c83fb1842091461083fb011a10d441787b5130a23348be893281070ddc16581ad00ce378c02d826704d2098412e8249045a00cc15283fb05e6020c0fa837b0e0604e40ac86a302761624158872900e60b4401e846f0bd6171c0b7834b098e13b424980c903c2026c0b081711955026e0298001192a329c64b8795019d020e130825d05e60fec6f18267045a429404187bb013606ec2dc82d1130a33cc6558c6519e20bf488441bb8306378429f8de3061e2c8c105408384d2099c2c58de3214a04c413083fb049208b4041813b0b720b4401e81bb0b5e3b541fd813b045a110c351822b038d091611683f4845708b44c282f119f6188c68241c787f608b409d8443030609120ddc6a30b22165c2ce919f0456113209dc1bb05122e642a28b7881071a8c8528b2303060fec11685cb08ca04ec041828917320b3c2a481c685970ddc16542f1972615245db41ff83fe0b3c685816519b508ae116898505e20eec1868b4f146e26645bc822b17310bc65c98991145e2d1c1158b70859706b40338de300b6099c1348261049208b401983fb06f61c0c380813902b214fc38984ed0376100424a82b08513060c65b8b1d051217ec31e85048563172c23241bb830606ea122c985056106ee1878cb7163a0a242fd85050c7a059a0d6c0671bc6016c1168703071a0dec0ac82cb0b11020e59181830489019e1bb806680ef0ebc57f4067825a01dc02d826107f609a40198267045a03dc05682d10106)))) (q (q (q (ReplayFast.packedGroup 6 0x107c02a84dd07f6159485280630e021c4c18e8319011e07440e6835f0a9d02ce017801f02ba00a40278f5b06e6098426e81350e42022c33c81c30d45022e18e81d50e31020637280e280ef03dc610402f805e007c145815c805f007c0ae841f00aa01dc017806389ba15f42e985cb027212545d1402f80ee403400f815d004e3b3c29f841f00aa00a40818565005e11dc039803900c602042cf81f72101020602a900d218a38e434c81fd0546075c080838d025a2c4c1fd80810346022c1e08b5116f61ae45e7408187f6110c4fe8cb707c602ca031c69522f2072411b402f89ba020480680271d9e16bc20f847f0c72070c23b8295092a01cc01c806303ae040409683fb01ee171c1e0802f0b062ea2062ccb70232455a040c6ab0d46030c24a8e3880ef14fc00f815d083e015401384dd00ee15f409c813508ee1c0403980390e2a020435586a3018612541188c6e8103007c0ae841f08ee00e4081801d02b601541fd8639038609cc01e8495071e04040058081018a30842ee40c5962644241f18099027a10c45604099965e2dfc5ae8b8d09ea445a040c3fb010227f451b8cc10d6e3322005c3fb001627f46678d6f1abe354c6bc8451190501de2b280770259022e3a691a50f95021e020893480ef0f0403b406f9ade357c6a9808b190501960378227032d00ce1708bb6803f0ddc00f402f96ce2ddc2738b28803f00bc341803317da00cc108801f00ca13b4215912880cb00cc03a802f04c20de403280be80f7108422b81ee80cb00cc0178261201e033400f404b99d2340c61580871905007e01780330c9200cc108802f003e1a14276837904c20bdc1fd815f070e0a9439084c300ea10ac03d80150096455c1ea82051a4e3554616803700c901ee21581a90846115c02cc45b03dd012e34286a31cda0c6418e835f096a3b142318422803f00cc017826106f20bdc1fd821102be0e1c152804b002a007c8ab807500b208143518d27185a00c4032c0650e661dcc1298f73047234c46c88d4080b300cc1fd802f06e60984807804b002a0de4108801f22ae01d459181011d5e3ed4156872f05b20b9c8ed831d0e2e13b41ed83d50d0214fc5d1823b00b210940d9809905862f6c03d83f10902359a025c02f04c219e48678033042200bc33c84ed06e60404130900f0e421c642d684950cd2012c0f780c509c63bbc2cb404b80ea19e4334868708b63ed4211834d07ae10943df853f00960bfc87083a10131012e079804b07422f7404c896907e2142c3f5872d04de1af204cc17916f5012e1fd829b047a0494322804b013104965fc8e4081e7455c585850b0fd61cb484a8d97009706ac0bc402f80961ebc025802f015e00cc108802f0b0e012c07985770a321aea066c21100ea15dc1eb408d802a455c04640ad908242bc06640a3802a451a025c0330422028c0568269009613b2056c033005e028c02f8587024a15d4591801503060a7c1028a39019e37745ee405f842206a402f825d0159049601980a3005e084417a40a3820600bc2ba80a321c22f3a084cb23002a1b94420881517b62dec067904d16a1028e07980330422028c017858703060fec2ba8131049204ec08480cf0dca210440a8dbb0a0a38d436b8b451c82049489b413ba2ae2c740d185fb0a0a1c2c1d88a9e826300cc03a80f306f202fa092c4fd084e048462f877d168904868908b450de62ab2059c6e5108220548ab8b1d1616278c2fd80b31e0903ce019802f024203cc108829c824300cc2bb802f80662fb401740e38dce2fdc0718b6a82232cec13e410b8c5a0a0205fc2dd0c060b6202fc38f024214d202dc5cb0c120b3c6a8402f80b6060c1fd803300be092412e826904ce0a7c03a802f017e005454382f322ae0234420881502222f6c04e8f610ace109430b8478817f00bc02f826704ba06a4056402f80b6017c1348267006600bc276829f002a455c0468a87030621043f480750f7e02fa066cb73169229d45ca40bf97862e6c5a8819f16f5027616185cb228e34f2046c09d179100be02f8e7b00b600cc134826704ba09241fd802f22ae02342768075004e05140c1807507ae0e8414f8bcf108220545ee83091b763d645a2408d8ace13b401380cd036a0b0c2e5808d19ce32040c48124805f017c13384ed029600cc03a805f04ce0974013814500b6017c12e8269006601d40a583fb1cf604c405f802f02160ec4192410b8cce31fa05fc027092a04ec0b78717072619a41a18002805f016c02f825d04d2099c019807502960fec73d8131021209240c1802f053a0a7c42088150df638d43d4854d16e100be084829f1082213c1528c7f184e050472d90d9005e146c22c810b0e6202fc6ad414b87f6017c73d813100b600cc03a826704d209740c1853f0ace13b40a0c29b0212009c72080cd02820ae427890348283172c19383970c8a199c64040cd804e1254066413180b600cc03a805f04d20a7c133825d0492060c09884ed004e05040a2c2b909e2108423c4141996e05043858b0b164a2c1458b86450519050665b829f108220541eb8b1d034638d2098ccb713fa0c3c0c1853f0ace396c14d8c61034613b422d813b162616143f9813118ea1a546cf863a8277009c24a816f0e2e0ca2098cb99174a017427b82430a520e5454d4111856a13b2084c70b17d625d458280851415) (ReplayFast.packedGroup 6 0x19e4080866b1b220b54188807900a60b3c6b68d7b1a4634b4358805b055501e665b8b0b163a302461086e50bf613cc3788fa91f1901be2e58b1307f606e401c806f0202025402982cf1aba35b46a88d7b1902188c35884a91685014e2e58d7d1abe35bc6a98c831af2333c02984d500f20344044803300ba07cc39e868b101d025665b8b0b163a30242fd8431012a18f43ac40958862029c319406f83ea0772018c41f08e6007c20f806300060f5402a8721092a0fec29f809d05ee0dcc8ef8679020215f438c851b03aa02543de83fb1f8e2134018806e813b14fc00f841f00c6000c1ea8055092a11dc03a803907f600bc04ad15716a2033c02ccc831ade12a46a9402f96261ef401740318fce32dc58591111f1e2cca017c9e31f8e3904426874d09ae44443194003803e000c024802f0b56057420e80311b4a0252017c01f02ba007c00180490052393402c80a9027200a47368f5b002a0fec8ab8459005e0272054c2b904c21b4202cc00300b2025622d86a280c709a40f140598006007c02484e100c619e402c4063800600a4726801d004e007c02484e108b2116c03d802f00da36a438b809f05aa0e340ee404988420572020cb73161203bc509403f908e05e464788171f8100c625f815d01820cda001c031007e007c2088002807f046400f40318006007c0188095003e05740018031091e194400f800302ba123c00a841f00aa1234014804f00623d6c00e84dd08fe16ac30e829f08ee11cc046853f0afa00fc080838f01f200f41258213225500fe343803f17b63f3c2fe865d09ae0cc4416403f9742286c7e74031803e0574247848d02221a8a001c0410272000a017c59f134a1654271875c800701045f680411db200bc00f87a3023201242238e9f005200c4130803f0d46018c23887050e26000a01fc2610e0218e438983471b3e10041c68ec51ea22e8c11d8cd90eee26940c340318082378c76c801f0f4600bc1fd81191d3e056402484470052109434382a5071e040438187010a7e11c43898715017e0b6416e861f068e0d34054836501761aa411d8cd9134a00fc2dc88d71ada30a46b38d5d1a4600c406b403f98422c2c01f850b00ba1fac3f3872d10161af405685db019902ee17b834d0a7e040434383fb03721a7c299866f062202ec069820d03963df42ca80f311ae017404c910f0dce142c3f5872d0d7a03fc2d88f4481ff0a4458b4099962602641ec8b0e81e730a46408851199a05a461440d38372076c2dc81a50406235c6148851190102ee0808c211616302427985070fd61f943f3872d0ff6202c05d820d03961654066cc09015a17942f085b11e8a017205dcc0903b6066c0d28203007e017435e80ad09ce392c59940ad962e0fbc57140a988023d441b8400383de031c001406d817202ec355406199b222fc7be89a480830104885801f0082477c017837900c20ae400a915716461d8c84d82490a7e15c42b3829f011a019c07f80d309e6046421280ad057a17f420a40618082442c00f804123be00bc1fd80750ace018c31c82951b3e018400a823b22ae269404e4061803e04748ef82110802018438b8f4b21650186031818f0c720a5434f822080830184130837900820d9c7ad9173112d010600f8041093201841bd9145009a0dcc852837904c20fec01791bd08f601b416a834704ca0744521406d838a050c6d48f47033a33644d282bb03fe4822030c01f00821264017806101e600e4036825d05a20ae400a82f322ae0be4045c3fb0116352463f82fd1a7501b6079801f008201841fd802f0262109401c806d09320e3c0668101022a0de436081c5028610048a280151646056c026819d015104c600f802f023104963148bc48233108c0ae40f3808211ea030c01f00821264017847b007201cc2398425018a03341248269007a0184025c3fb0c72012c071cd651ad635d47498c7e8097068c02540cd803e12641c78115228a013404582d51b3e31aa062c33d06e1022e1fd89fd1aca35ac63f84a5141d018617182f8809732dc8ab86111b3a3f1a020c3fb005e1a1c00f82a50a7e0574014802700c20bdc13083731e1e0404211857d084a134423880bf055a0b748c1834d06ca1c84166851d0cf22c4c04587190622073c0e9808f00960104059c0a9075e24d2054cabf230e2a72020c11900820ecc3a1404b809630ac0bb8d02811f32dc8ab8b0b0a161fac39684ca80c300bc03084710845018600f87a30afa0fec0178061011e009c01480bf04d211dc15c80151f2e455c05486130a7a302c2dc40a9871a02a2047c061004e14fc1fd802f003e0afc00a8b2322ae1e8c2118103084a11c414f861300ce0234047838d073a0e6c054c1f902aa14b41a8408f8d0e0e3c16e8101031a142c0bc859f0fd610543198a1b105212f2030c02f00c2108c238806380c60d1c39b40638d561cec3e64061804e14fc1fd802f003e187c3d1857d02063a4428d8423052a109423882cd0cae100438b806104920e3402280f90a7a080c71c857f00c6023c1ce80838a3e020c49a408f998e3a1c6624063a2ae32dc4fe80c507c602a2030c01f0f4615f428d80270a7e0fec1c782dd020212bc6d7815500c616e4030851f00820e840bc890280c730840628190805f007c017815d00ea3992017c0b30e0602cc017837304c2007c0ae8029009e)) (q (ReplayFast.packedGroup 6 0x564024802d025901261c682dd069a01141bd8639003e04ac00185750c6a0d1c34f84c920521a1c08081590a7e11dc212812d07f6023c2dc404586ee0016001801f001e0014019c01f02ba00cc001400d803a14dc247800c806700741b4400f9dd216f40ae84212132053a003cbdb164e070451c4005823a158c0c9400386ee007c0ae8003003e00140078283000a00cc09c8006806710bc14c4007803e0fec0018005001e00a4179803307aa2c8c00a87a321da02045e78045084a107c20e842b0eee01245eb85fb000e211c40b860b0c1e188c6ab8d3918f619641808a3080930fec06e4045803e000c002800f002a1e8c5e783fb006600a417983d508260a94022867d055e0d5490282d10286108404491a517ad01161fd8081179e2c8c5938b7b000e21243c98045084e028c69b4045955a28346ca8b488067007c0018005001e005409c9156801f43b400e80270052402c33986690cd61254007826106ce0ba41ea82a305a9003e04f82ed22ce030c1758052800f0f8c51c4005800a10ac00180052016007c01480310e6a018c037805b000e01345e64007800600148058b23003e00a4018873507f60154060806f0102018c02d8045108e205c42487fb002a08146f185ab000e012422b8061049200cc038800f0e0900ce1fe8e3517a5001e25080950b9600cc6ae8d791aa234f48ff86230f861f3c5cf8b93176e001c6c7403380ba00cc3448b9680b71cd41fd8d7d00b601e42468f09012a26940d284570ba501e616785cb1af5016e805801507f6378c02d406f803e01540018005201600a4018873500c62c8c00a9157163a32dc58585fb0dca378c60486f109e601bc0228da080df007c02a8b0b00060014805801522ae018c01480310e6a378c60484f320b62c743788cb70dca17ec037844900c2092403c85fb0c5e1ecc306406f80aa2c2c805801522ae1cd46f18c0909e62c743788cb70dca17ec013806f00f318f40f38078812b1234211407996463682037cde31812361c6c0857b1842056467081650a4e343c6c48cd91ef9016e805820501820372026c32f179500c613080b4800b00a400183fb003e0014024841d00aa38a4026845908ae00c400a805b00de09841b991df017e0184852841908de026a037c029000a1074714804d08b2007c001804908ae00c402d8b2300aa0fec179808100de1d345e68baf167e139c03c807108fa00e46a680e118f901e61fe8a251e7501be1fd8005083a38a4014804d08b2007c001804908ae00c402d805505e6020400a807900de1c0c038c2a508de0c5c2e989a5059e359c6b68d7b18523544358807080f32c8c00a804907f6354c6b48d7d040a011442388170e0611bc05f8d6f0492128c5a0405b803e00548ab905b00b60984030c0bf08de1c0a02dcb1d18121bc402a8b0b09e632dc591805b0c7a079c62f405b96462c7460486f1161613cc65b85fb012a04041c782490e1a1412026c45b000901163ac84150d121f2a018c01d004e00a433486710e2e19e417680b90186027c02985d308cd00160148003003e00c402d8063009a001413080bf08e21c0a002c01f000600c402d8063009a001438140099aea35dc66586471ab6188c0524005804e00a402d8031003e000c031804d1bc600142bd8471017e0c5c1c6870103ea011403081b70012163c1c18776809b009c01484d10f46005400e83fb22ae08146be806f04c2477c05f84710c4201346bb406f97ba2f3c31e87cb0211018e00183d480b70014211403781721f32002c01f0062005420980270052000c1fd8387054a107c02a805b1db218d46f1847700ea056415b806305ee09841b981010e021c4c38a806f00f209b40e6831b01860a8c04480a7006e02740548255000a0962054c7710eea1f044138f4d0caa1ac46ac40379ac235546b88d271a62131c01b8256814f029c04e86091a96362c69440a79aaa182469340899afa357c6928d8b1a5d01e60138159082600a424d90c5018e336423282a311ae3574696893903f635ea037cb2300f1018e20f800300b618d423b80391db200c401482f3004e378c03a815900e6007c02a801d07f614fc037859f0926018c01e82d1071a0d2c0ef85252165018e1fd805b1db200a401882f3003e107c02a847f000618d46f1853f004e11dc03a815900de018c040849300720e3c08080a7011235546a58c791a9a354c69b8d1d0d62188c1808a2a814f2c8c3a68bcd0e22217442387ab0fda20a43e3868f1f7a10c45c54089807200a4179802702b20fec152808905aa0a8c06185d32342002c3048d17081e33aa044c039082600a40a184af234202243048d27013b344468f836d03f502262218d3f00b23e544634063964632dc5858b1d18121b942fd84f30de220c437087ed218618cc420405b883e00c400a800307f6455c71483d5040a033c6be404b85e60372018c01d004e00a4001801f006219a433887130e2e19e417680b90186031c04f805308ce174c728801d0006009c01886690cf219c46cf802905da031c0618717003e02e404f805308ce174c211842522ce40f41fd87a3063e0b5416d8551049246840258cad05c6036449a817b08e9014e0db81dd22da076a018c003006218d46f182b7003e000c01886351cca12546f185cb083e018c02a8b13004e0fec0dc853f0af60564037826106e6) (ReplayFast.packedGroup 6 0x1b602a83b90dee26bc02b808d00ea0cac229862d0102037c78f806d08b2133c1cf805c81030b140404073873e00aa02bc08d00ae01541dc8375058a1bdc4d7808706ea15b4542808f14ee01cc2128f4280af02343698055011a0ee402b82c50006020e53283610105015e001808700ae0b143718a6514ee0f4c542409580da155a047c37f0b750236046915080df0214037408d8dee000c104408b849a303a044c25117d1021e14b90448107109c024408194f629941468a5680f3198c532842714ad01de5fe8e4080e71b941d44071903602f2037c3e9068101b607680de80cf1b9425840638e1611a2030c37f0609005630c8441085e136c00a405fa0c2014a02ec55d07f1016e1dc836080931b8c024884d0dfa1b5484b40498fce012202cc3e112a1015601b901080a7390438390d680a31bb43758692809f269c2a189a8809b15740a890d280971244065806d067d01263aa882e806f0dd401b40458006454a00ad029002900de0019150801700dc0ee8043001501068cf868d0cd900e658a8b090a822c3201bc13f216500d6371883c80672e545dd854116e500c61858280803b0d2400e402f96a22dec5eb8bdd050a2f0a016c591040e0c6a014c85d108e1fb440b860f0dbe17ec2848b6e804f183c7b085fb17a1007e14b8cbc803b383c8ba859080070dd4001401b8bf618c2007c4e303dd003629986368013111425b40059326001482b8bba800f1c245d4400587ca264a001c3770006001c057800904d20984001801f000e158400286010b4a03948b1826704920fec00a871f0aea1e8c8ab801b006a003c8598f0106f605740cd88bf001a007401e82d106aa1a1c01385f10b1a05c4045402787f6455c00e829f08e211bc211847f004e00b45e28029069e2f22014d157164600a427f84270bf62d245818a0d024214c2016c161198500a626b8040804f326464a8c9b024a3292006c92d11ee2484481800d1431006e00f80030b4a001c07280150aea455c0048561000a18041fd800f02ba116c31c803d003a24d2007c38d0011002e00d81dc8013007c00185a5000e03942b0871f054a0e3c787811506f230cc79680af1f4e04e4123800b004e1eec05f80290012003c0e591e50b22108420f8e04801f1c7c2d28f2b0bea3efc13c846f0b1a108a004c01507f6455c14f8b230e3e1694007808d00ce087488c80088053057400f4009a14a04040168029084a107c23885090be21f9475084e3001213bc1ae86f30e1d00a60148422805b115c23785d50be100a620984210936031c26e82a3014e0222013cc33022a16948bc80270bea003c2df85c10192148c1cc4027a2f20874112815d0ef20f52007c5a50bea44340288fbe801700cc00f400786ee007c0ae8003003e083c005800f002a000c2ba915707f6001c3518205194e009c016893502b20584668400f803e002c00a80030aea455c3d1802907f6001c08e802d214a00bc3418031001e24840068108801f005410286a319a2026c007816508e234146be8d711aaa074459c84a9190900be00a857522ae0fec10286a3009500b60058015000615d48ab83fb000e1a8c102855f1aee24d404d817b03f2341200ec39d0735003e66881691859002e0038003003e057400e800b23be047484d822300be00d4780400b800615d400f815d0006169400e800b005a12541bc837b08ce15fc1c6800f02b2104c32b83fb03721e8c03b802f006e12240ba8934806f001c00f815d003a098429b838d04d2000c01a8f010bd2038a01ac315013e00e401b402f991632740178ca1091205b449a402f8bae17a464f8c9301b613140f281650432121c3e7876c8017000c2ba8103071e007c003815d003a0dec1bc80030b4a02fc0058467092a47942df81cb03de1c4c13c811908de17e2005c01f0006001c0ae837900163c3c1c7810106f6003c0ac802f0cf200d449a817122ae0fec0678d75020e110a01ac489019e00d2017c0bf00e600bc49a804502e2455c58983fb019e00e46ba8ccf1afa11c423780e71aa601646af9119178a18cc59e862b18bd0116062911505a900be244802e806b3f1c42680990fce47ac8898ac0801f007c0ae801d00061694007802d0067426c019402d871a09841bd81dd0a6e42cc00dc09f016e06da003c377000d002e2158677091e4812003c003008a007c2d28007023a088c00d4007803e057422d8007071e09a41b9801d06f6000c2ba8045003e169431a8639068e002c5d1823b2122269421181b7085642ca005c38f0c7200f431a8347049200741bd81590b4a1a7c29b84c903da3c042c4809f016e06dc24a84010e2617e429f8082800f116c08186350c720d1c00590910846109400f823b000615d400a915706f239b41c6812b003a169414f802d1fc211c42f8871323b2001a016c12b002a3d44591810105ba031401883d70a7e02ca006c3d911e1002e31a8639068e007c0958045000615d434f84c9005a3f84005800d06ba0ebc0f5400d87f6290a005c01f000618d434f8639068e01141bc837b02560e342ba84c9005a01cc06480d51fc240a408081590c3e169429f800d08e2108c02786650e3247642f380390016021c589829f07f603dc2e380350d6e1d6442e87ed01322f748f58b78806b35146398d17006a351a016c04506f618e400f80030aea18d41a3869f0992))) (q (q (ReplayFast.packedGroup 6 0x1fb4281837d007100de0048bd6805f00245f68bdc804f01d479187bf04d5009653c904714c5005e0048bed000a008400280170012000c5f6903100ea1b94013802506fe2ef4195800f020203ac3168037016a01648e78028805715045bd40278ace00960178b9a802f1814004800317da021c8009031049247dc791853f002e00865a8842716f5005e00b8bfb06422f0a00bc6e5007e2dea005c14d0b010016010800b004e044c2b8800506ce3ed40128322800b3e8400580a70ae21c0c00480270246044c0158003212601340808041008e0df43728a8710921fec1028005002e3f3a015c37f01be11640154017808a005a023c0750b76096c19d40418ae201d433c8041085a01ec23c404589022ea2020c12309b500162028b210009009e0058fa10ae201d40ca81990292114c316840d0a2a10b421f832300e5002e005857100ea10dc23e4017965a2cdc5818977232e2cc2005c4ad00123e840058003127618140208101002e46fc01b80450dca211c40b812300ea15c4023824904f608fc23e801b084a3ad401340478ae241a41648025885a3c8a005cfa10c0a010400b80cf0015006e5a6910a801700247d08003127601040808017237e00dc02286e510ba2034423872d00361094005802506fe037c22c805c804b0b0c023802480171b9442388171c6a002c541404784a22a3a022c6e510821e6c423881700ea000c2dd8791051e109416c82490c1e17ec1c58a82806f00dc4cd8bc3151e28e45a88249042a01ba00bc0872002005a020c0750ae22ef40cc819508a618b42068ce3010100de4cd8a8f147202245a8401b8dca006c7c18a2c804b2884506806b146a178c207832c80371b941c28f831505003614b800c80171b94832400980120114808800986ea1934302801b0012002c01b8025007b05442b180650656087c05782930192170c22e8234804b00dc302801b0012002c49d82c5177a04041dc8a65004a153453d4025804a412a01bc0bb0011003e0a88bbd0ace043c08d86270055002e7618ddb06ea025401b8241007900261ba800900820efc162801b009e0ee4214808a80130ee402380750082002c02986bb06c2006c2bb85a30772014416280bd109a204c3f3904b001e2a247e2842500120d1402f400f8aee168c33b8009084a016c248804b001e225202dcf051ff629ca029c2c5008202a402380510036016c1ef805280b7002c02082c500360ee405480bd109a1b945328f35084a372c05480bd109a027c8a140478036021c124804100160b143028047002301d467182e5052e021c2bb912907fe442c78a837108be18dc11f807d00221aa2023c6e5015202f442688130c1a1b6c8a14041814e002e1ba82c50016006c02d80bd109a0ee453280792222234a005c00b00430dfc010400b86ea006c1628605001615c4041824904ea01d40208fa1127643c486b86730102011c04d919f2215020608581988083006c12482c5011e02ac1ef80408017002c00d8605010615c413a80752002338c1c082e51b5e164a005c00b0492020a005c0830ae2006c302827500ea02040ca81991e6e03f408585a91d4e06c4005842d09a50206162801b0202047c49d8081181d020e7d0803681031a4471a881b0f3e0e2c04c401b86ea4044326801b009b0e048008323010d010687890d68037193400d80410bb2006c020804d012e02e2026c01b00820cac10f8075009a05442b18065006e096c13180828083193400d804100af15dc03a80311fa10136149835f05b50106326801b009a1a1402882c5014615dc894910b0856467c6da80571f6a32340204057809a1a1400d85772216467c6da91290856028c02882c506260106020805b00bd013601b825b0036015c010c5a10121006e37b89af003602ec326801b004200ec00d8021009a2ef201dc5670a5600ec05a8fb500b30a84875404d826e098c26d40219d8600dc12d80210b3600f678f80df09be1574026902103fa42fc01e90488037193400d80a50152014416286fd109a020402c909d1e6901664268813077202da00dc059014a02a416280bd10a6207c1b3805100ea0b6c1aa827f0d0e006c3484059814a02a402882c50dca1bf44268853015a02cc05f868500a604cc02c85cf129d02fe0099061017d02ce16280b2814b3e8405240bf813e20ba052c0a7006e096c2dd857120c2029204bc09708760f22034c56300d102f61dc906c81772ef408d80b98ace054431384da816f297c84e8f04815f01d4057837d217e380c16940b5800600ec03a80af217e1334169405587720152059c94701521bf44268813109e390407d8053084a0ee46e583348107157c06485c302a5015e00182c520c2015c1dc8082815f000c5de8381203d02b601b824900a202a41d18c0e81530ee41a940a78b4e10dc2b88510814b027c01b8249058a36ec21282c50a2a04041be86e51626141442085fb0f360e2c54240a38ad637a204fc7091fe1006600c81a7021e42ca04ec5f72409026e13d823f0cdd003e007866880f7116c03d406d8922371a02aca610a8629b2009c491002500de02a83750006005437b803707a1015601b801521e500de046837520c200dc02a80578772295a02ac08d06ea015c1dc806d00aa0266074854714e1015604682c500ae0ee40368055010215c453d8a7117fa049a040c3b90101) (ReplayFast.packedGroup 6 0x24003857700ea1aec671800b238a0dac1b74007802600242bb80750022001c11186cb0161001e0008013001200442ef800f0aee01d400582c5000e16648858031050213642c74007a3aa15dc028893b00ee0154003801504be01d404f807d2096150c00b86a307d6435c07880351a86321c17e913c802f15dc33a801b0552442a008c00521e60002007c013001200041628005096616d41ee9129084a10dc52e8543009100060008009001e15e44d7400f8aea22d2000c0010012003c2ba91d5004a3d5a000c001001215d454740018012003c2ba80130022024c5cd84b300ea15dc0038b7b09e628e44cd8b51021a0214000847d084a47bc6ec820d01e9004e00485751ead004600791d50011003e00280090aea2f3a006c567035e0052004c009001a26ba003c7290142001a006c00f030a003c00682c5077244f408b8a8d0bbe14841ab869120862a243448034801f003400290f2801b00245e1800d030a004a006c00d003a0cac1bf81510ace2ef400784531b5e3ed429c845907020a9a006c009151e004c00e801700122e6c00986e9003a10f4004903100322a1c00880230056003200cc013003a10f400482c120521094217843904921c8c8188b7b0a821f5c0238ba90b3e006200ec0091ead005e043900107021c8a008c20517b6451c0088bd6802700240028bce802317fc2ad400d80762dea004cbed0012001418140098e021c4c030400586ea0012003d1bf033100160038005135d001e5f68375000a001c1da83bd11b1001e78e88c0800b0df40018a53000e378c00385750012001c00280030dca00345ba87030e0214fc38a801111ae24747cd885d0fda21243fd83ed1f5e083448288b3025e244a008cf9b0dca0edc09489eb00210036003813900120014001801d0e021c4c38a8017076e1b9482188471512004c006863d05661a2424189ec802f005c8b2802c803b001c00480050e061c042b78715123a001400186e5125e1c1c2fe885d0fda007400b891112562414378804e802f0a5c00b401d9222241440881010a5e041200bc37d074a007431b4009800e378c0038575002e001c09c800500060024381801f001a14fc009863d0022008431e83b7042e29c41428a571b96172c0948bff1f310086372842508e23e0c022817317bd007e00689330c7a17ec27d86e5123a24443788285009e23e4384870b122623cc6e5806d084a04140224017800e001400187030ade200a009c3b7151900461db8a7a801b24ac1db8a84801304e414b87030c720e041be900108de338c16c8323095e0a5c0ab83a51bd60032003c00500063d5a002c009000600140038579002500161be8605000a001c00885790006002437283a1004a1aec5bd9129084a2e6c2798841002e1fa4010850900ae007a012c5d900790086545863d1505007e2798389021a265c033898e8023000c034804d010e44a40088e9a802f1b947c18a830dca36ec4208389102a1fa43304007800a000c00480070272005c818909300720d9c0bf804d1f6a02e402082490bf6007c21284270042418a00fc6a10051005e0028003002e05441bf8bbd0656159c00781370c5a02d402c8fb500fe136a00bc007027200140048017009a2dec5e1801f084a109c5a8802189f21c543d8919f224d007e1b38fb504921b94025803e802f001c09c8009178600240028007000604e401380170042007c547402180ea04e42128427004219f404e9127233e12dc25c8715207e1b141b586250d1900860048b50803f1b945cd8a390a82094401f4017801200140038139004e1b940439001003e09245438847102e005c2138b51084a19f4893845f028e010c26d40178dca3d84019803e800f0024003800317da004e1f08a8e800f2fb40098425000e159c7914007800a005c009802f084a0024029802700422ed45c284f30de2001c62f4021804210940af8009006e001c31e842500060a9400486e50722211c396886d00b621e41e18875004a29bc4a987a1050e38cc1f684e509d216cc3e2405b8dca21743f685fb0c7a1414004838910222e6a029c0090006005c0098425005e00840298007800e372c54340538dca210440a8bd713ca3d62027c4f31b4100be5f68013084a3e7c1c08013084a005c0028075009a338c043900105ca36bc80c82491e4614fc013802f0012000c5cd8047951e0bbc4cd403b89e61a9c4cd402f854e3ffa009cbed000a000c00480132062424c017804d0082102440c87ed017600a601c83e1004a3fd4537401380122f0c0018005002e0084004804700261b94027837f177a003c080803b049200a436d86dd1002183a027c00917ae102420388190dba1fb4281804b8a822e6a009c00314c62dbc31e84091036204c3c7883b080e018c199870916122dcc5af8013142618f41288357082e0c1c83d8b7305be1a1c33b8c88808f01d40268ce3010e0b946d782490b9a2dec00186e500e21e7c01f853f004a0664080838a807f00fc36d86dd1f56183a022c5fb0dca182c7c188190dba4232010c00917b9005e0028bed002e0024010402780122dea00bc00917da005c0268003004e00bc020863d0812204c41d83e1081629e41968a5480830f84541403987c2298a017c3e11515009e5f68005002e0134302802f00722ef42b38026807300245bd80370812101c40c870b0dba)) (q (ReplayFast.packedGroup 2 0x2774003c3ad000e0efc005400797da001a004c3af001100361d3800680030004104400b80022bfa003c007001300041db83bd149e000c4e34007800223b2002c08d00030dd400083c70039000600091bd003a00145f68a80800300140008013000e002400682fa8013002400385f30025001e000864d0026) (ReplayFast.packedGroup 1 0x18bed0001000e00280010006001c0048bed11810016004800c8003000400280030015003600688d88017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28145 : (runProg 6 (evenMask 217) (s28145,get4 s28145 0) p28145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5225,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6713,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u57 Z2524 57)⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨Z924,(R (R Z5407 u63 63) u127 127),Z924,Z924⟩,⟨Z1879,Z7006,Z1879,Z1879⟩,(R u126 Z2815 126)⟩,⟨⟨Z440,Z4863,Z440,Z440⟩,⟨Z1082,Z5539,Z1082,Z1082⟩,⟨Z2151,Z7458,Z2151,Z2151⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z576,Z5036,Z576,Z576⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5796,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2310,(R Z7832 u116 116),Z2310,Z2310⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z5296,Z795,Z795⟩,⟨(R u65 Z1698 65),Z6789,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2616⟩,⟨⟨(R Z297 u69 69),(R (R Z4707 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z968,Z5454,Z968,Z968⟩,⟨Z1924,Z7141,Z1924,Z1924⟩,Z2864⟩,⟨⟨Z480,Z4892,Z480,Z480⟩,⟨Z1129,Z5582,Z1129,Z1129⟩,⟨Z2198,Z7535,Z2198,Z2198⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z625,Z5059,Z625,Z625⟩,⟨(R u89 Z1381 89),Z5833,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R u126 Z2386 126),Z3583⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5319,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u100 Z1754 100),Z6890,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2671⟩,⟨⟨(R u71 Z329 71),(R (R Z4767 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z986,(R (R Z5472 u63 63) u127 127),Z986,Z986⟩,⟨(R Z1976 u104 104),Z7239,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2908⟩,⟨⟨Z515,Z4933,Z515,Z515⟩,⟨(R u71 Z1169 71),Z5743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z7659,Z2243,Z2243⟩,Z3375⟩,⟨⟨Z663,Z5098,Z663,Z663⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5851 u63 63) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2431,Z3642⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3876,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z901,Z5379,Z901,Z901⟩,⟨(R u100 Z1799 100),Z6923,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 Z362 71),Z4806,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,Z5492,Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z7292 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 (R Z2948 u25 25) 57)⟩,⟨⟨(R u28 Z549 28),Z4963,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1212,Z5768,Z1212,Z1212⟩,⟨Z2274,Z7781,Z2274,Z2274⟩,Z3447⟩,⟨⟨Z705,Z5194,Z705,Z705⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6029,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R (R Z2477 u46 46) u64 64),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z5232,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1614 32),Z6731,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2576⟩,⟨⟨Z269,(R (R Z4418 u63 63) u127 127),Z269,Z269⟩,⟨Z941,(R (R Z5414 u63 63) u127 127),Z941,Z941⟩,⟨Z1898,Z7038,Z1898,Z1898⟩,Z2826⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨(R Z1100 u54 54),Z5549,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2161 u46 46),(R Z7482 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z585,Z5044,Z585,Z585⟩,⟨(R u28 Z1302 28),Z5802,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2323,(R Z7852 u116 116),Z2323,Z2323⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z805 u96 96),(R (R Z5302 u63 63) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1735 u36 36),Z6853,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2623⟩,⟨⟨(R u7 Z306 7),Z4736,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z973,Z5458,Z973,Z973⟩,⟨Z1937,(R Z7158 u104 104),Z1937,Z1937⟩,(R Z2875 u127 127)⟩,⟨⟨Z484,Z4896,Z484,Z484⟩,⟨(R u7 Z1139 7),Z5715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7597,Z2212,Z2212⟩,Z3326⟩,⟨⟨Z635,Z5079,Z635,Z635⟩,⟨(R u28 Z1397 28),(R (R Z5837 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 Z2393 126),Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z5323,Z864,Z864⟩,⟨Z1765,Z6895,Z1765,Z1765⟩,Z2681⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4778,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u28 Z990 28),Z5477,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1986 7),(R Z7260 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z522,Z4941,Z522,Z522⟩,⟨(R u71 Z1175 71),Z5748,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,Z7701,Z2249,Z2249⟩,Z3386⟩,⟨⟨(R Z678 u46 46),(R (R Z5114 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1461,Z5858,Z1461,Z1461⟩,Z2440,Z3649⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z905,Z5384,Z905,Z905⟩,⟨Z1817,Z6950,Z1817,Z1817⟩,(R (R Z2766 u113 113) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4810,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1053,Z5496,Z1053,Z1053⟩,⟨Z2050,(R Z7368 u116 116),Z2050,Z2050⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z554 28),Z4969,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1224,Z5774,Z1224,Z1224⟩,⟨Z2278,(R Z7785 u116 116),Z2278,Z2278⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z5205,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1519 62),Z6047,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2487,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z770 32),Z5271,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6749,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2586 u54 54)⟩,⟨⟨Z289,Z4594,Z289,Z289⟩,⟨Z947,Z5420,Z947,Z947⟩,⟨Z1905,Z7071,Z1905,Z1905⟩,(R Z2850 u63 63)⟩,⟨⟨Z469,(R (R Z4875 u63 63) u127 127),Z469,Z469⟩,⟨Z1105,Z5564,Z1105,Z1105⟩,⟨(R (R Z2183 u105 105) u122 122),Z7492,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z594,(R (R Z5050 u63 63) u127 127),Z594,Z594⟩,⟨Z1341,Z5809,Z1341,Z1341⟩,(R (R Z2344 u105 105) u125 125),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z809 u96 96),Z5308,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1743,(R Z6858 u104 104),Z1743,Z1743⟩,Z2635⟩,⟨⟨(R u7 Z316 7),Z4749,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z977,Z5464,Z977,Z977⟩,⟨Z1955,(R Z7200 u116 116),Z1955,Z1955⟩,Z2884⟩,⟨⟨Z488,Z4901,Z488,Z488⟩,⟨(R u7 Z1146 7),Z5730,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2224,Z7604,Z2224,Z2224⟩,Z3351⟩,⟨⟨(R Z647 u69 69),(R (R Z5087 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5843,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2402,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z5332,Z882,Z882⟩,⟨(R Z1789 u36 36),(R Z6899 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2690 u36 36)⟩,⟨⟨(R u7 Z338 7),Z4790,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1008,Z5481,Z1008,Z1008⟩,⟨(R u7 Z1993 7),Z7264,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z529,Z4949,Z529,Z529⟩,⟨(R u32 Z1193 32),(R (R Z5752 u63 63) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2258,Z7773,Z2258,Z2258⟩,Z3425⟩,⟨⟨Z689,Z5173,Z689,Z689⟩,⟨(R u89 Z1484 89),Z5864,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R Z2451 u127 127),Z3671⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4046 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z910,(R (R Z5389 u63 63) u127 127),Z910,Z910⟩,⟨(R u100 Z1859 100),(R Z6980 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨(R u1 Z396 1),Z4824,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1073 u69 69),Z5500,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2056 u36 36),Z7425,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z558 28),Z4976,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1232 u96 96),(R (R Z5782 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2283 100),(R Z7790 u104 104),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3488⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1555 32),Z6313,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R Z2501 u104 104),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z5284 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1668 1),(R Z6762 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,⟨⟨Z293,(R (R Z4646 u63 63) u127 127),Z293,Z293⟩,⟨Z958,Z5427,Z958,Z958⟩,⟨(R Z1920 u69 69),Z7137,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2855⟩,⟨⟨Z476,Z4886,Z476,Z476⟩,⟨(R Z1124 u94 94),Z5575,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u122 122),Z7518,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z598 u92 92),(R (R Z5055 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1358,(R (R Z5815 u63 63) u127 127),Z1358,Z1358⟩,(R u126 Z2377 126),Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R (R Z5312 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z6886,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R Z2663 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z321 71),Z4761,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z982,Z5468,Z982,Z982⟩,⟨(R Z1972 u104 104),Z7206,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z492,Z4914,Z492,Z492⟩,⟨(R u71 Z1161 71),Z5738,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7653,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3357⟩,⟨⟨Z652,Z5093,Z652,Z652⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5847,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2426 u63 63),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z890,Z5373,Z890,Z890⟩,⟨(R u100 Z1793 100),Z6906,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2735⟩,⟨⟨(R u7 Z342 7),(R (R Z4798 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5488,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),(R Z7284 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨Z543,Z4956,Z543,Z543⟩,⟨Z1198,Z5758,Z1198,Z1198⟩,⟨(R u100 Z2270 100),(R Z7777 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3441⟩,⟨⟨(R Z701 u94 94),(R (R Z5186 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5870 u63 63) u127 127),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2459,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z914,Z5401,Z914,Z914⟩,⟨(R (R u100 Z1868 100) u116 116),Z7001,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R (R Z4858 u63 63) u127 127),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1077,(R (R Z5505 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2105,Z7443,Z2105,Z2105⟩,(R u28 Z3081 28)⟩,⟨⟨Z564,Z5015,Z564,Z564⟩,⟨(R u121 (R u89 Z1270 89) 121),(R (R Z5787 u63 63) u127 127),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨Z2287,(R Z7794 u116 116),Z2287,Z2287⟩,Z3500⟩,⟨⟨(R u71 Z736 71),Z5219,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),(R Z6595 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2506 u104 104),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5229,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),Z6723,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2525 57)⟩,⟨⟨Z261,Z4362,Z261,Z261⟩,⟨Z935,Z5410,Z935,Z935⟩,⟨Z1885,(R Z7007 u116 116),Z1885,Z1885⟩,(R u126 Z2816 126)⟩,⟨⟨Z447,Z4866,Z447,Z447⟩,⟨Z1087,Z5540,Z1087,Z1087⟩,⟨(R Z2157 u46 46),(R Z7459 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z577,Z5037,Z577,Z577⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5799,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R Z2316 u46 46),(R (R Z7844 u104 104) u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z797,(R (R Z5297 u63 63) u127 127),Z797,Z797⟩,⟨(R (R Z1706 u105 105) u113 113),Z6790,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2619⟩,⟨⟨(R Z298 u69 69),(R (R Z4730 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z969,Z5455,Z969,Z969⟩,⟨Z1925,Z7142,Z1925,Z1925⟩,(R Z2872 u127 127)⟩,⟨⟨Z481,(R (R Z4893 u63 63) u127 127),Z481,Z481⟩,⟨(R u7 Z1132 7),(R (R Z5583 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,Z7536,Z2200,Z2200⟩,Z3318⟩,⟨⟨Z628,Z5067,Z628,Z628⟩,⟨Z1384,(R (R Z5834 u63 63) u127 127),Z1384,Z1384⟩,(R u126 Z2388 126),Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z6892,Z1755,Z1755⟩,Z2675⟩,⟨⟨(R u71 Z330 71),Z4769,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z987 28),Z5474,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z7257,Z1977,Z1977⟩,Z2913⟩,⟨⟨Z517,Z4934,Z517,Z517⟩,⟨(R u71 Z1171 71),Z5744,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R Z7687 u116 116),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R Z675 u46 46),Z5099,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1418 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2432,Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3877,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z5380,Z902,Z902⟩,⟨Z1803,Z6935,Z1803,Z1803⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z363 71),Z4807,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1044,(R (R Z5493 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z7296,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z551,Z4964,Z551,Z551⟩,⟨Z1215,Z5769,Z1215,Z1215⟩,⟨Z2275,(R Z7782 u104 104),Z2275,Z2275⟩,Z3451⟩,⟨⟨(R u7 Z707 7),Z5197,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6031,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R Z2478 u46 46) u64 64),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,(R (R Z5234 u63 63) u127 127),Z754,Z754⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6733,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R Z2581 u54 54)⟩,⟨⟨Z270,Z4562,Z270,Z270⟩,⟨Z942,Z5415,Z942,Z942⟩,⟨Z1899,Z7044,Z1899,Z1899⟩,Z2832⟩,⟨⟨Z458,Z4871,Z458,Z458⟩,⟨(R Z1101 u54 54),(R (R Z5550 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2162 u46 46),Z7483,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z587,(R (R Z5046 u63 63) u127 127),Z587,Z587⟩,⟨(R Z1313 u25 25),Z5803,(R Z1313 u25 25),(R Z1313 u25 25)⟩,Z2325,Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3803,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z806,Z5304,Z806,Z806⟩,⟨(R u100 Z1739 100),(R Z6854 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2630⟩,⟨⟨(R u7 Z308 7),Z4737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z974,Z5459,Z974,Z974⟩,⟨(R (R Z1945 u46 46) u54 54),Z7193,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2876 u127 127)⟩,⟨⟨Z485,(R (R Z4897 u63 63) u127 127),Z485,Z485⟩,⟨(R u7 Z1141 7),Z5717,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7601,Z2213,Z2213⟩,Z3327⟩,⟨⟨Z638,Z5082,Z638,Z638⟩,⟨(R u28 Z1398 28),Z5838,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2394 126),Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z871,Z5324,Z871,Z871⟩,⟨Z1779,(R Z6896 u104 104),Z1779,Z1779⟩,Z2684⟩,⟨⟨Z334,Z4782,Z334,Z334⟩,⟨Z997,Z5478,Z997,Z997⟩,⟨(R u7 Z1987 7),Z7261,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z523,Z4942,Z523,Z523⟩,⟨Z1177,(R (R Z5749 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2252,Z7769,Z2252,Z2252⟩,Z3388⟩,⟨⟨Z679,Z5159,Z679,Z679⟩,⟨(R Z1469 u25 25),(R (R Z5859 u63 63) u127 127),(R Z1469 u25 25),(R Z1469 u25 25)⟩,(R Z2448 u127 127),Z3651⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3979,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z906,Z5385,Z906,Z906⟩,⟨(R u100 Z1846 100),Z6955,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2767 u113 113) u125 125)⟩,⟨⟨(R Z386 u104 104),Z4811,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1058,Z5497,Z1058,Z1058⟩,⟨(R Z2052 u36 36),Z7402,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z555,Z4971,Z555,Z555⟩,⟨Z1227,Z5775,Z1227,Z1227⟩,⟨(R u100 Z2279 100),(R Z7787 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),Z5206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),Z6067,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2490,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,Z5275,Z771,Z771⟩,⟨Z1659,Z6755,Z1659,Z1659⟩,Z2605⟩,⟨⟨Z290,Z4602,Z290,Z290⟩,⟨Z948,Z5421,Z948,Z948⟩,⟨Z1908,Z7073,Z1908,Z1908⟩,(R Z2851 u63 63)⟩,⟨⟨Z470,(R (R Z4882 u63 63) u127 127),Z470,Z470⟩,⟨Z1108,(R (R Z5565 u63 63) u127 127),Z1108,Z1108⟩,⟨(R (R Z2185 u105 105) u122 122),Z7508,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z595 u92 92),Z5052,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1346 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2345 u125 125),Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z810 u96 96),(R (R Z5309 u63 63) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1744,(R Z6869 u104 104),Z1744,Z1744⟩,Z2658⟩,⟨⟨(R u7 Z317 7),(R (R Z4750 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z978 28),Z5465,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,Z7202,Z1957,Z1957⟩,Z2885⟩,⟨⟨Z489,(R (R Z4902 u63 63) u127 127),Z489,Z489⟩,⟨(R u7 Z1148 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z7639,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R Z649 u69 69),Z5088,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1404 28),Z5844,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2408,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z885,(R (R Z5339 u63 63) u127 127),Z885,Z885⟩,⟨(R Z1790 u36 36),Z6900,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2691 u36 36)⟩,⟨⟨(R u7 Z339 7),Z4794,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1017 u92 92),Z5482,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z7266,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨Z1194,Z5754,Z1194,Z1194⟩,⟨Z2261,(R Z7774 u116 116),Z2261,Z2261⟩,Z3427⟩,⟨⟨Z691,Z5181,Z691,Z691⟩,⟨Z1487,(R (R Z5865 u63 63) u127 127),Z1487,Z1487⟩,(R Z2452 u127 127),Z3675⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4254,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z911,Z5392,Z911,Z911⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6983,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4825 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1074 u69 69),(R (R Z5502 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2086 57),Z7435,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z560 28),Z4977,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1233 u96 96),Z5784,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2284,Z7791,Z2284,Z2284⟩,Z3489⟩,⟨⟨(R u7 Z723 7),Z5213,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1556 32),Z6315,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R Z2502 u104 104),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z785,Z5290,Z785,Z785⟩,⟨(R u1 Z1672 1),Z6780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R Z294 u69 69),(R (R Z4670 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z964,Z5428,Z964,Z964⟩,⟨(R Z1921 u69 69),Z7138,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2857⟩,⟨⟨Z477,Z4887,Z477,Z477⟩,⟨(R Z1126 u94 94),(R (R Z5576 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z7520 u116 116),Z2189,Z2189⟩,(R u126 Z3301 126)⟩,⟨⟨Z599,(R (R Z5056 u63 63) u127 127),Z599,Z599⟩,⟨Z1361,(R (R Z5816 u63 63) u127 127),Z1361,Z1361⟩,(R u126 Z2380 126),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),Z5316,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z6887,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u71 Z322 71),Z4762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z983,Z5469,Z983,Z983⟩,⟨(R Z1973 u104 104),Z7223,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨(R u71 Z1163 71),Z5740,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2240 u123 123),Z7656,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3359⟩,⟨⟨Z653,Z5095,Z653,Z653⟩,⟨(R u28 Z1410 28),Z5848,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2427 u63 63),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z891,Z5375,Z891,Z891⟩,⟨(R u100 Z1794 100),Z6909,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2738⟩,⟨⟨(R u7 Z343 7),Z4799,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5489,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z7287,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2942 57)⟩,⟨⟨Z544,Z4959,Z544,Z544⟩,⟨Z1201,Z5759,Z1201,Z1201⟩,⟨Z2271,Z7778,Z2271,Z2271⟩,Z3443⟩,⟨⟨(R Z702 u94 94),Z5190,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1507 62),(R (R Z5871 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2463,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4310 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,(R (R Z5402 u63 63) u127 127),Z915,Z915⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7002,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u65 Z424 65),Z4859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1078,Z5506,Z1078,Z1078⟩,⟨Z2136,Z7454,Z2136,Z2136⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z565 28),(R (R Z5020 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R (R Z5788 u63 63) u127 127),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u100 Z2288 100),Z7795,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3501⟩,⟨⟨(R u71 Z739 71),Z5220,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6611 u104 104),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u57 Z2509 57),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z5230,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6725,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2560⟩,⟨⟨Z267,(R (R Z4365 u63 63) u127 127),Z267,Z267⟩,⟨Z938,(R (R Z5411 u63 63) u127 127),Z938,Z938⟩,⟨Z1894,Z7008,Z1894,Z1894⟩,(R u126 Z2818 126)⟩,⟨⟨Z452,(R (R Z4867 u63 63) u127 127),Z452,Z452⟩,⟨Z1088,(R (R Z5541 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z2159 u46 46),Z7460,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z579,(R (R Z5041 u63 63) u127 127),Z579,Z579⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5800,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R Z2318 u46 46),(R Z7849 u116 116),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z5299,Z799,Z799⟩,⟨Z1712,(R Z6791 u116 116),Z1712,Z1712⟩,Z2620⟩,⟨⟨(R u7 Z304 7),Z4733,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z970,Z5456,Z970,Z970⟩,⟨Z1928,(R Z7143 u116 116),Z1928,Z1928⟩,(R Z2873 u127 127)⟩,⟨⟨Z482,Z4894,Z482,Z482⟩,⟨(R u7 Z1135 7),(R (R Z5585 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,(R Z7537 u116 116),Z2206,Z2206⟩,Z3322⟩,⟨⟨Z629,Z5073,Z629,Z629⟩,⟨(R (R Z1392 u92 92) u123 123),Z5835,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u126 Z2390 126),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 (R u65 Z851 65) 89),Z5321,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1758,Z6893,Z1758,Z1758⟩,Z2677⟩,⟨⟨(R u71 Z331 71),Z4770,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z988 28),Z5475,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1981 7),Z7258,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z518,Z4937,Z518,Z518⟩,⟨(R u71 Z1172 71),Z5745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z7697,Z2246,Z2246⟩,Z3384⟩,⟨⟨(R Z676 u46 46),Z5100,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,Z2434,Z3645⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3878,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z903,(R (R Z5381 u63 63) u127 127),Z903,Z903⟩,⟨Z1805,Z6937,Z1805,Z1805⟩,Z2748⟩,⟨⟨(R u71 Z365 71),Z4808,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,Z5494,Z1046,Z1046⟩,⟨Z2038,Z7298,Z2038,Z2038⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z552 28),(R (R Z4965 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,Z5771,Z1220,Z1220⟩,⟨(R u100 Z2276 100),Z7783,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3452⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6041,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2480 u46 46) u64 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z5266,Z758,Z758⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6739,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2582 u54 54)⟩,⟨⟨Z286,Z4570,Z286,Z286⟩,⟨Z943,(R (R Z5416 u63 63) u127 127),Z943,Z943⟩,⟨Z1902,Z7049,Z1902,Z1902⟩,(R Z2846 u63 63)⟩,⟨⟨Z459,Z4873,Z459,Z459⟩,⟨(R Z1102 u54 54),Z5557,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2175,(R Z7484 u116 116),Z2175,Z2175⟩,(R u62 Z3183 62)⟩,⟨⟨Z590,Z5048,Z590,Z590⟩,⟨(R u89 Z1322 89),(R (R Z5806 u63 63) u127 127),(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2336,Z3531⟩⟩,⟨⟨⟨Z35,Z3805,Z35,Z35⟩,⟨(R Z807 u96 96),Z5305,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1740 100),Z6855,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2632⟩,⟨⟨(R u7 Z314 7),Z4745,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z975 28),Z5462,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7198,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2877 u127 127)⟩,⟨⟨Z486,Z4899,Z486,Z486⟩,⟨(R u7 Z1143 7),Z5723,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z7602,Z2220,Z2220⟩,Z3335⟩,⟨⟨Z641,Z5085,Z641,Z641⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5840,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2396,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,Z5325,Z877,Z877⟩,⟨(R Z1787 u36 36),Z6897,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2687 u36 36)⟩,⟨⟨(R u7 Z335 7),(R (R Z4783 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z999,Z5479,Z999,Z999⟩,⟨(R u7 Z1990 7),Z7262,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z525,Z4947,Z525,Z525⟩,⟨Z1182,Z5750,Z1182,Z1182⟩,⟨Z2254,(R Z7771 u104 104),Z2254,Z2254⟩,Z3390⟩,⟨⟨Z683,Z5163,Z683,Z683⟩,⟨(R Z1470 u25 25),(R (R Z5861 u63 63) u127 127),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2449,Z3661⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4010,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z907,Z5387,Z907,Z907⟩,⟨(R u100 Z1848 100),(R Z6957 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2769 u125 125)⟩,⟨⟨Z387,(R (R Z4812 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1070 u69 69),(R (R Z5498 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2053 u36 36),Z7414,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z556 28),Z4972,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1229 u96 96),Z5777,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2281,(R Z7788 u104 104),Z2281,Z2281⟩,Z3470⟩,⟨⟨(R u7 Z719 7),(R (R Z5207 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z6083 u104 104),Z1553,Z1553⟩,Z2493,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z774 32),(R (R Z5276 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),Z6760,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,⟨⟨Z291,Z4614,Z291,Z291⟩,⟨Z950,Z5424,Z950,Z950⟩,⟨Z1914,Z7098,Z1914,Z1914⟩,Z2852⟩,⟨⟨Z472,Z4883,Z472,Z472⟩,⟨Z1114,Z5570,Z1114,Z1114⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7510 u116 116),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z596 u92 92),(R (R Z5053 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1347 28),Z5812,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2346 u105 105) u125 125),Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z5310,Z811,Z811⟩,⟨Z1746,Z6884,Z1746,Z1746⟩,(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4752,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z979 28),Z5466,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1959,Z7203,Z1959,Z1959⟩,Z2888⟩,⟨⟨Z490,(R (R Z4903 u63 63) u127 127),Z490,Z490⟩,⟨(R u7 Z1149 7),Z5733,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7641 u116 116),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3353⟩,⟨⟨(R Z650 u69 69),Z5091,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5845,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2412,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z5371,Z886,Z886⟩,⟨Z1791,Z6903,Z1791,Z1791⟩,(R Z2692 u36 36)⟩,⟨⟨(R u7 Z340 7),Z4796,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5485,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1996 7),(R Z7267 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2938 57)⟩,⟨⟨Z540,(R (R Z4951 u63 63) u127 127),Z540,Z540⟩,⟨Z1195,Z5755,Z1195,Z1195⟩,⟨(R Z2267 u36 36),Z7775,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3428⟩,⟨⟨Z696,(R (R Z5182 u63 63) u127 127),Z696,Z696⟩,⟨(R u89 Z1490 89),(R (R Z5867 u63 63) u127 127),(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R Z2453 u127 127),Z3677⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4305,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z912,Z5393,Z912,Z912⟩,⟨(R (R u100 Z1866 100) u104 104),Z6988,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1075 u69 69),Z5503,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2089 57),(R Z7439 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z562 28),(R (R Z4978 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z5785 u63 63) u127 127),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u100 Z2285 100),(R Z7792 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3496⟩,⟨⟨(R u7 Z725 7),Z5215,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),(R Z6343 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2504 u104 104),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,(R (R Z5291 u63 63) u127 127),Z788,Z788⟩,⟨(R u65 Z1689 65),Z6784,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2612 u116 116) u122 122)⟩,⟨⟨(R Z295 u69 69),Z4681,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z966,Z5429,Z966,Z966⟩,⟨(R Z1922 u69 69),Z7139,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2858⟩,⟨⟨Z478,(R (R Z4888 u63 63) u127 127),Z478,Z478⟩,⟨(R Z1127 u94 94),(R (R Z5580 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,Z7531,Z2194,Z2194⟩,(R u126 Z3302 126)⟩,⟨⟨Z609,Z5057,Z609,Z609⟩,⟨(R u89 Z1378 89),(R (R Z5827 u63 63) u127 127),(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u126 Z2382 126),Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z5317,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),Z6888,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2667⟩,⟨⟨(R u71 Z327 71),Z4765,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z984 28),Z5470,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1974 u104 104),Z7224,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z503,Z4922,Z503,Z503⟩,⟨(R u71 Z1165 71),Z5741,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7657,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3372⟩,⟨⟨Z654,Z5096,Z654,Z654⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5849 u63 63) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2428,Z3633⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z892,Z5376,Z892,Z892⟩,⟨(R u100 Z1796 100),Z6911,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u7 Z344 7),Z4803,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5490,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7288 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2943 57)⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨Z1205,(R (R Z5760 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2272,Z7779,Z2272,Z2272⟩,Z3445⟩,⟨⟨(R Z703 u94 94),(R (R Z5192 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1509 62),(R (R Z5872 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2472,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4329,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z916,Z5405,Z916,Z916⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z7004 u104 104),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4861,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1079,(R (R Z5507 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2138,(R Z7456 u104 104),Z2138,Z2138⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z566 28),Z5023,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5794,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2291,(R Z7796 u116 116),Z2291,Z2291⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R (R Z5221 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6695 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u57 Z2512 57),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z5231,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6726 u104 104),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2563⟩,⟨⟨Z268,(R (R Z4366 u63 63) u127 127),Z268,Z268⟩,⟨Z940,Z5413,Z940,Z940⟩,⟨Z1897,(R Z7036 u116 116),Z1897,Z1897⟩,Z2825⟩,⟨⟨Z453,Z4869,Z453,Z453⟩,⟨(R Z1098 u54 54),Z5545,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2160,(R Z7472 u116 116),Z2160,Z2160⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z581,Z5042,Z581,Z581⟩,⟨Z1288,(R (R Z5801 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2320 u46 46),(R Z7851 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z5301,Z802,Z802⟩,⟨Z1729,Z6852,Z1729,Z1729⟩,Z2621⟩,⟨⟨(R u7 Z305 7),Z4734,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z972 28),Z5457,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,Z7144,Z1931,Z1931⟩,Z2874⟩,⟨⟨Z483,Z4895,Z483,Z483⟩,⟨(R u7 Z1137 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z7538,Z2207,Z2207⟩,Z3325⟩,⟨⟨Z632,Z5078,Z632,Z632⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5836 u63 63) u127 127),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2391 126),Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5322,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1763,Z6894,Z1763,Z1763⟩,Z2679⟩,⟨⟨(R u71 Z332 71),Z4773,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z989,Z5476,Z989,Z989⟩,⟨(R u7 Z1984 7),Z7259,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2926 u116 116)⟩,⟨⟨Z519,Z4938,Z519,Z519⟩,⟨(R u71 Z1174 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,Z7698,Z2248,Z2248⟩,Z3385⟩,⟨⟨(R Z677 u46 46),(R (R Z5101 u63 63) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1450,(R (R Z5856 u63 63) u127 127),Z1450,Z1450⟩,Z2438,Z3647⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3879,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z904,Z5383,Z904,Z904⟩,⟨Z1808,Z6943,Z1808,Z1808⟩,Z2761⟩,⟨⟨(R u71 Z366 71),Z4809,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,Z5495,Z1049,Z1049⟩,⟨Z2044,Z7367,Z2044,Z2044⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z553,Z4968,Z553,Z553⟩,⟨Z1221,Z5772,Z1221,Z1221⟩,⟨(R u100 Z2277 100),Z7784,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3454⟩,⟨⟨(R u7 Z713 7),Z5202,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1518 62),Z6043,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2486,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z768 32),(R (R Z5267 u63 63) u127 127),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6744,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2585 u54 54)⟩,⟨⟨Z287,(R (R Z4586 u63 63) u127 127),Z287,Z287⟩,⟨Z945,(R (R Z5417 u63 63) u127 127),Z945,Z945⟩,⟨Z1903,Z7059,Z1903,Z1903⟩,Z2848⟩,⟨⟨Z467,Z4874,Z467,Z467⟩,⟨Z1103,(R (R Z5558 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2177,(R Z7488 u116 116),Z2177,Z2177⟩,(R u62 Z3190 62)⟩,⟨⟨(R Z593 u92 92),Z5049,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5807,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2342 u105 105) u125 125),Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),(R (R Z5306 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1741 100),Z6857,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2634⟩,⟨⟨(R u7 Z315 7),Z4748,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z976,(R (R Z5463 u63 63) u127 127),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z7199,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2878⟩,⟨⟨Z487,(R (R Z4900 u63 63) u127 127),Z487,Z487⟩,⟨(R u7 Z1145 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R Z7603 u116 116),Z2222,Z2222⟩,Z3337⟩,⟨⟨(R Z646 u69 69),Z5086,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5842 u63 63) u127 127),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2401,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,(R (R Z5326 u63 63) u127 127),Z879,Z879⟩,⟨(R Z1788 u36 36),Z6898,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2689 u36 36)⟩,⟨⟨(R u7 Z337 7),Z4789,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1002,(R (R Z5480 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u7 Z1992 7),(R Z7263 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z526,Z4948,Z526,Z526⟩,⟨(R u32 Z1191 32),(R (R Z5751 u63 63) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2255,Z7772,Z2255,Z2255⟩,Z3422⟩,⟨⟨Z685,(R (R Z5164 u63 63) u127 127),Z685,Z685⟩,⟨(R Z1472 u25 25),(R (R Z5862 u63 63) u127 127),(R Z1472 u25 25),(R Z1472 u25 25)⟩,(R Z2450 u127 127),Z3663⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,⟨Z908,Z5388,Z908,Z908⟩,⟨(R u100 Z1853 100),Z6978,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2770 u113 113) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4822,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1072 u69 69),Z5499,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2055 u36 36),(R Z7421 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨Z1231,Z5781,Z1231,Z1231⟩,⟨(R u100 Z2282 100),(R (R Z7789 u104 104) u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3471⟩,⟨⟨(R u7 Z720 7),Z5208,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1554 32),Z6175,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2499,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z777 32),Z5283,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1666 1),Z6761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,⟨⟨Z292,(R (R Z4618 u63 63) u127 127),Z292,Z292⟩,⟨Z952,Z5425,Z952,Z952⟩,⟨(R Z1919 u69 69),Z7119,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2854⟩,⟨⟨Z473,Z4884,Z473,Z473⟩,⟨(R Z1123 u94 94),(R (R Z5571 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7513,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z597 u92 92),Z5054,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1349 28),(R (R Z5813 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2347 u105 105) u125 125),Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R (R Z5311 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z6885,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2661 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4753,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z980,Z5467,Z980,Z980⟩,⟨(R Z1971 u104 104),Z7204,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2897⟩,⟨⟨Z491,Z4906,Z491,Z491⟩,⟨(R u71 Z1158 71),Z5736,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7652,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3355⟩,⟨⟨(R Z651 u69 69),Z5092,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5846 u63 63) u127 127),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2423,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z888,(R (R Z5372 u63 63) u127 127),Z888,Z888⟩,⟨(R u100 Z1792 100),Z6905,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2719⟩,⟨⟨(R u7 Z341 7),Z4797,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1019 u116 116),(R (R Z5487 u63 63) u127 127),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1997 7),(R Z7278 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z541,Z4952,Z541,Z541⟩,⟨(R u32 Z1197 32),Z5756,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2269,Z7776,Z2269,Z2269⟩,Z3430⟩,⟨⟨(R Z699 u94 94),Z5184,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5868 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2454,Z3679⟩⟩,⟨⟨⟨Z188,Z4306,Z188,Z188⟩,⟨Z913,(R (R Z5396 u63 63) u127 127),Z913,Z913⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6990 u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z418 65),Z4857,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z7440,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3071⟩,⟨⟨(R u28 Z563 28),Z5010,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5786,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R u100 Z2286 100),Z7793,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3498⟩,⟨⟨(R u71 Z733 71),Z5216,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z6457,Z1591,Z1591⟩,(R Z2505 u104 104),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z5293,Z791,Z791⟩,⟨(R u65 Z1692 65),Z6786,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613⟩,⟨⟨(R Z296 u69 69),Z4683,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z967,(R (R Z5430 u63 63) u127 127),Z967,Z967⟩,⟨(R Z1923 u69 69),(R Z7140 u104 104),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2863⟩,⟨⟨Z479,Z4891,Z479,Z479⟩,⟨(R Z1128 u94 94),Z5581,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z7532,Z2196,Z2196⟩,(R u126 Z3304 126)⟩,⟨⟨Z620,Z5058,Z620,Z620⟩,⟨(R u89 Z1379 89),(R (R Z5831 u63 63) u127 127),(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u126 Z2384 126),Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z5318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),Z6889,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2668⟩,⟨⟨(R u71 Z328 71),Z4766,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z985 28),Z5471,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1975,Z7227,Z1975,Z1975⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z514,Z4923,Z514,Z514⟩,⟨(R u71 Z1167 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z7658 u116 116),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z657,Z5097,Z657,Z657⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5850,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2429,Z3635⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,⟨Z894,Z5377,Z894,Z894⟩,⟨(R u100 Z1797 100),(R Z6912 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z361 71),Z4804,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,Z5491,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7291,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z546,Z4962,Z546,Z546⟩,⟨Z1209,Z5766,Z1209,Z1209⟩,⟨(R u100 Z2273 100),(R Z7780 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3446⟩,⟨⟨(R Z704 u94 94),Z5193,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1510 62),(R Z6023 u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2475 u46 46) u64 64),Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z5406,Z917,Z917⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,(R u126 Z2813 126)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4862,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1081,(R (R Z5508 u63 63) u127 127),Z1081,Z1081⟩,⟨Z2145,Z7457,Z2145,Z2145⟩,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z574,(R (R Z5028 u63 63) u127 127),Z574,Z574⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5795 u63 63) u127 127),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2295,(R Z7828 u116 116),Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u71 Z742 71),Z5224,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6703 u116 116),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u57 Z2518 57),Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28145 ok28145)
