import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s22339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863185889493046) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 8412535051706494795828) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 6272586620770541846548) (lf 129207314784459) (lf 129207314784459)) (lf 16175194319)) (node (node (lf 112711552835717) (lf 8412526029114077249560) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 8634058111277509328950) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 7969759136447480545306) (lf 6107619411) (lf 6107619411)) (lf 16577847519)) (node (node (lf 99516071190675) (lf 1116978477548240924) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 8855446079352376918102) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564368537) (lf 7969930282029413957674) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 102815008792731) (lf 1116994970222805032) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926021586976) (lf 6272640657369000624136) (lf 175926021586976) (lf 175926021586976)) (lf 15369789635) (lf 3359091))) (node (node (node (lf 1597579) (lf 1117004867103031372) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 8486457135990288580660) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495237412451287052) (lf 7231844335302459260950) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507191877809)) (node (node (lf 1433739) (lf 8264979098121896673304) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8043735281518988918842) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 8191291202118238208026) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 9150539909450900865052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 9150666047623862812768) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 7674737355146901635140) (lf 122610245066907) (lf 122610245066907)) (lf 3490125)) (node (node (lf 1279039888305635340) (lf 981902372551442472) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128323) (lf 7010429357724455305228) (lf 46734412128323) (lf 46734412128323)) (lf 15369543845) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1117021359777448042) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 9150593965840568942644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 7969786155846221561878) (lf 14027448523) (lf 14027448523)) (lf 2023603)) (node (node (lf 5436219409) (lf 8855392002071987912728) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 8634031101774372962380) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748119) (lf 7674728328156437577760) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 7896026205551489900678) (lf 1008900880973791272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120606761) (lf 972865488697360416) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 8781650087062056714310) (lf 53332690034775) (lf 53332690034775)) (lf 3440987)) (node (node (lf 10805829783) (lf 1117018059967332392) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 6272613637970259607564) (lf 14295801989) (lf 14295801989)) (lf 131407143526599) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 1035911484024356888) (lf 10268844169) (lf 10268844169)) (node (lf 129204361732267) (lf 9150503894947532996662) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448525) (lf 8781587010278994346006) (lf 14027448525) (lf 14027448525)) (lf 2040055)) (node (node (lf 10403094675) (lf 8855446045267516456984) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 8634058127770183745620) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 6494019617145101828134) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 119307280507029) (lf 918834384642424872) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (lf 53332690018337) (lf 3539301)) (node (node (lf 123705863954585) (lf 8265096202707324796972) (lf 123705863954585) (lf 123705863954585)) (node (lf 1712327) (lf 7674737324360576057356) (lf 1712327) (lf 1712327)) (lf 13355992209000575549514) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 1053942377691824182) (lf 548875) (lf 548875)) (node (lf 55528088969251) (lf 9150404814656219037748) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043708269824413548682) (lf 5903651740395191353366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943791)) (node (node (lf 7527046286980775231620) (lf 9150395792063801491480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 8634085132875273601078) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 7969786158045244817434) (lf 14295916691) (lf 14295916691)) (lf 16510730462)) (node (node (lf 99516339658901) (lf 7822230220953321111580) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309031) (lf 9150639020528540401750) (lf 4228309031) (lf 4228309031)) (node (lf 16711884953) (lf 7969885249331675054128) (lf 16711884953) (lf 16711884953)) (lf 3227973)) (node (node (lf 120409073868947) (lf 1008918473160097832) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 7969741112153366380552) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 3539315))) (node (node (node (lf 7158066364012550996100) (lf 1117009264881107028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 8043744285419708792884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 936861435992506508) (lf 8191075027137100775446) (lf 936861435992506508) (lf 936861435992506508)) (lf 958563)) (node (node (lf 1433759) (lf 8043699234030272217112) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8265105217603160948794) (lf 4228243495) (lf 4228243495)) (node (lf 14564368533) (lf 7674593220167616217120) (lf 14564368533) (lf 14564368533)) (lf 3178765)) (node (node (lf 84022336846697872777953286) (lf 9150593952646429409308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 9150639029324633423974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843419) (lf 7969930296323065118788) (lf 1843419) (lf 1843419)) (lf 3260753)) (node (node (lf 88521223348365) (lf 1117010363385823272) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 7231799293808627335180) (lf 55531042021381) (lf 55531042021381)) (lf 65427854647335) (lf 3539325))) (node (node (node (lf 73735) (lf 6715317487938654404632) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 8855491096656953032756) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 7674701301061115166742) (lf 16040714443) (lf 16040714443)) (lf 135255098540210)) (node (node (lf 14026940557) (lf 8412679151501408124952) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8265105227498765598796) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 7674755349754201849888) (lf 122609976631447) (lf 122609976631447)) (lf 3522841)) (node (node (lf 2214797335) (lf 837768490630152232) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 855780694075883568) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 8191327257303536304202) (lf 15101321431) (lf 15101321431)) (lf 3375457)) (node (node (lf 12819095707) (lf 1117024657037197352) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 7674566187574735667212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143297191) (lf 1026906486276390940))) (node (node (node (lf 352267) (lf 7527046284777389129752) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 8412670160794827784246) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353743) (lf 7010483408616565243930) (lf 132506252353743) (lf 132506252353743)) (lf 2023639)) (node (node (lf 12013723795) (lf 8855464059666025971736) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8634085149367948017748) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 7969786164642314584102) (lf 53332287332377) (lf 53332287332377)) (lf 3457325)) (node (node (lf 119307817394325) (lf 1008906378532012072) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732412989545260630046) (lf 7231799291609604079624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1585320401457315872) (lf 3457383)) (node (node (lf 725166411895472272) (lf 8265123224305089069100) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1777861) (lf 8191291194421656813580) (lf 1777861) (lf 1777861)) (lf 131407411765419) (lf 136348770959400)))) (node (node (node (node (lf 1106053) (lf 1116992771199516683) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8633913994989921583156) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478159274122) (lf 7231817313704694988822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385)) (node (node (lf 647215) (lf 8043600154838469885976) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 9150611981338590085174) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 7453376403172240179226) (lf 14698569923) (lf 14698569923)) (lf 135255903944894)) (node (node (lf 117110136316053) (lf 8633886960198017777692) (lf 117110136316053) (lf 117110136316053)) (node (lf 7986405399) (lf 9150612001129799385178) (lf 7986405399) (lf 7986405399)) (node (lf 12765696389844703002698) (lf 7969930285327948841008) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 963886874261880872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 7674638242969750470664) (lf 15235326147) (lf 15235326147)) (lf 1876069) (lf 3424633))) (node (node (node (lf 4630618117) (lf 1026940571136852058) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9150548929844295155764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 7674593214670058078230) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 1187857) (lf 8855355973274968883224) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8634058113476532584506) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 7674638256163890004000) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 100615582834835) (lf 9150666010240467468316) (lf 100615582834835) (lf 100615582834835)) (node (lf 450601) (lf 792710508485935116) (lf 450601) (lf 450601)) (node (lf 1843413) (lf 7674755370644922777670) (lf 1843413) (lf 1843413)) (lf 3424597)) (node (node (lf 2214846487) (lf 1080983764853276712) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 6125012663782550487052) (lf 13758931139) (lf 13758931139)) (lf 16040911075) (lf 774702708119928856))) (node (node (node (lf 1122439) (lf 810731499300388888) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 8043618185729653817398) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 7453367393773962166294) (lf 1712209) (lf 1712209)) (lf 958517)) (node (node (lf 11879587985) (lf 8265123213309972791320) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 9150593979034708475980) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 8781587015776552484896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077)) (node (node (lf 2214797333) (lf 981883680853491752) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 972881981371777086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070935) (lf 8781650092559614853200) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 14966841503) (lf 6863008545114027376684) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 6494001588452941152268) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1974503) (lf 98965375057960))) (node (node (node (lf 1400971) (lf 8412490000317058220056) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150539923744552026166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079633) (lf 7969714100451206758426) (lf 16175079633) (lf 16175079633)) (lf 16577650871)) (node (node (lf 1220629) (lf 9150638986443679940632) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 9150621005030519259220) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 7674737338654227218470) (lf 14564384981) (lf 14564384981)) (lf 3359035)) (node (node (lf 972861642219094152) (lf 1080963973643681832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325087) (lf 8191029983444245594120) (lf 12819325087) (lf 12819325087)) (lf 15101321377) (lf 3457387)) (node (node (lf 1008894837687255184) (lf 9150611975841031946284) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1777801) (lf 5903633724897170210836) (lf 1777801) (lf 1777801)) (lf 129207784521898) (lf 837768495797583924)))) (node (node (node (node (lf 1597573) (lf 1053944576715079738) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 8633995059783214399540) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 6125039690877872898070) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792661942320)) (node (node (lf 1302673) (lf 8633895965198249279512) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 9150666024534118629430) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 8781541976481743814682) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 8633913981795782049820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 9150666044325327929434) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070923) (lf 7674737351848366751806) (lf 14967070923) (lf 14967070923)) (lf 3195211)) (node (node (lf 18143888236557) (lf 1035944469373550632) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 7674728314962298044424) (lf 14161633475) (lf 14161633475)) (lf 13134604253569890156580) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 8412724202890844700724) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 7231916392896497319958) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 2214731785) (lf 8265096191712208519192) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 7674701306558673305632) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 118209782145171) (lf 918828887084204072) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623129) (lf 855765300913094676) (lf 8120623129) (lf 8120623129)) (node (lf 1745053) (lf 7969930297422576746566) (lf 1745053) (lf 1745053)) (lf 3424599)) (node (node (lf 6375596059) (lf 1080987063388209192) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 7453178237092054122508) (lf 125908377182403) (lf 125908377182403)) (lf 16040911047) (lf 918817896196046872))) (node (node (node (lf 1122313) (lf 963853888912687128) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7896125297933001785398) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 7969885235038023893014) (lf 62128917192721) (lf 62128917192721)) (lf 8121147447)) (node (node (lf 1204243) (lf 9150566928849641881624) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9150666036628746534988) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7674593222366639472676) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 5972893705) (lf 1053941275965161512) (lf 5972893705) (lf 5972893705)) (node (lf 104466155454634) (lf 7674476113383164837896) (lf 104466155454634) (lf 104466155454634)) (lf 14967038111) (lf 3391845)) (node (node (lf 6509830173) (lf 9150422824656682041388) (lf 6509830173) (lf 6509830173)) (node (lf 14430101703) (lf 7453250294686092181516) (lf 14430101703) (lf 14430101703)) (lf 2040037) (lf 112159514787880))) (node (node (node (lf 81000833945388945089052676) (lf 6862999526919656341528) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 8634040096878999814198) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 7969741122048971030554) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1007723)) (node (node (lf 46732801155093) (lf 819740897712603164) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716796102272647188) (lf 8265123247394833252438) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885015) (lf 7674737340853250474026) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 32437673631771) (lf 963872580610506792) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 6125057697579801018376) (lf 516145) (lf 516145)) (lf 7181475939) (lf 3441009)) (node (node (lf 12013838499) (lf 7822239241346715402292) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 7231799298206673846292) (lf 58829979639883) (lf 58829979639883)) (lf 132507192090855) (lf 1116991672695062580))))) (node (node (node (node (node (lf 286725) (lf 981884783653765174) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 7010456383720266088468) (lf 129206509461699) (lf 129206509461699)) (lf 16175194287)) (node (node (lf 6346382602072256233604) (lf 8486313005409049673752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 8855419040162426601526) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 8781415875692177211418) (lf 14430150867) (lf 14430150867)) (lf 16577847487)) (node (node (lf 117108257235091) (lf 6641602571436743295004) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148048020) (lf 9150593984532266614870) (lf 12148048020) (lf 12148048020)) (node (lf 16711950553) (lf 7674701315354766327856) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 102814874558611) (lf 954875276826345512) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 6494001586253917896712) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 3391859))) (node (node (node (lf 1335443) (lf 963886877550231636) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 8634031088580233429044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920055308) (lf 7305631311597431685142) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16174948529)) (node (node (lf 1695883) (lf 8633913979596758794264) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 8265096210403906191418) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 8781587012478017601562) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 7822230220957885309060) (lf 9150548916650155622428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855784546461073558) (lf 9150621013826612281444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 7969885260326791331908) (lf 122610245001371) (lf 122610245001371)) (lf 3178833)) (node (node (lf 88521223397525) (lf 1008923970718318632) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 5682272791614206427148) (lf 55531042021443) (lf 55531042021443)) (lf 125909249589412) (lf 3441021))) (node (node (node (lf 13221666949) (lf 702645107438092312) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 8634103146174271488052) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 8781442895090918227990) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 9731940489) (lf 9150539907251877609496) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 8855392030659290234956) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 8781532972581023940640) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 1080958476085461032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 335897) (lf 792723702625468452) (lf 335897) (lf 335897)) (node (lf 53332690034719) (lf 7969930299621600002122) (lf 53332690034719) (lf 53332690034719)) (lf 3473755)) (node (node (lf 12819112095) (lf 1117019159478976552) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 7010483400919983849484) (lf 15369543813) (lf 15369543813)) (lf 131407143526567) (lf 1116976279800709144))) (node (node (node (lf 684626317392527492) (lf 1080947480969150488) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 7896161326730020814902) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595533) (lf 6125039693076896153626) (lf 132505178595533) (lf 132505178595533)) (lf 16712130775)) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 7674611237864660615206) (lf 53332287348761) (lf 53332287348761)) (lf 3408169)) (node (node (lf 119307817394327) (lf 954863182198259752) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228341815) (lf 5903633718300100444168) (lf 4228341815) (lf 4228341815)) (lf 53332689952801) (lf 3359079)) (node (node (lf 88521223381137) (lf 8634031084182186917932) (lf 88521223381137) (lf 88521223381137)) (node (lf 1777863) (lf 8781541968785162420236) (lf 1777863) (lf 1777863)) (lf 13355992209000575549482) (lf 125353654517800)))) (node (node (node (node (lf 548883) (lf 1080963975456096310) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 7527109350565335220276) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 6125012669280108625942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911055)) (node (node (lf 139275) (lf 7527091320773662916632) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 9150593966940080570422) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 7305793443383040573466) (lf 14698602707) (lf 14698602707)) (lf 16510730430)) (node (node (lf 117108525703317) (lf 8264952078723155656732) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309015) (lf 9150666042126304673878) (lf 4228309015) (lf 4228309015)) (node (lf 9150593986187843240088) (lf 8191246178216592326704) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260741)) (node (node (lf 6862900449933387776138) (lf 1053954470104891432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 8781397851398063046664) (lf 13356277955) (lf 13356277955)) (lf 15772442819) (lf 3252619))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049348) (lf 8265105214304626065460) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1695823) (lf 8781370837496880168982) (lf 1695823) (lf 1695823)) (lf 958547)) (node (node (lf 1695903) (lf 8265060162915189489688) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 9150548933142830039098) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 7969741125347505913888) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 9150611967044938924060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220062870) (lf 9150666053121420951658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794261) (lf 8191291225207982391364) (lf 1794261) (lf 1794261)) (lf 3342673)) (node (node (lf 10537312397) (lf 1008926169741606952) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918561476612) (lf 7305586270103599759372) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13208400242012121219142) (lf 3383707))) (node (node (node (lf 188423) (lf 8486204919017992585240) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 9150639001836842729524) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 7969849206241004863510) (lf 16040714439) (lf 16040714439)) (lf 991349)) (node (node (lf 10805715081) (lf 8486466127796380549144) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 9150548943038434689100) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 8781559994178788212768) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 48930482233367) (lf 918833285130780712) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 936845487368699952) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 8781623067663315697738) (lf 123710025162911) (lf 123710025162911)) (lf 3408225)) (node (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 7969714092754625363980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870067985174806694) (lf 1116978478555529244))) (node (node (node (lf 614411) (lf 7822194189957278826520) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 8486457137089800208438) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948557) (lf 7305631313796454940698) (lf 16174948557) (lf 16174948557)) (lf 2023607)) (node (node (lf 14161207443) (lf 9150611964845915668504) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8855446078252865290324) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 8781442903887011250214) (lf 66526426865689) (lf 66526426865689)) (lf 3522861)) (node (node (lf 119307280490633) (lf 1026920777309929512) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911309471) (lf 7305586267904576503816) (lf 105015911309471) (lf 105015911309471)) (lf 1585320401457250336) (lf 3359083)) (node (node (lf 1008894837821505688) (lf 9150566939844758159404) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613961) (lf 8781587004781436207116) (lf 1613961) (lf 1613961)) (lf 130857656139978) (lf 819749699509993516)))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 9150422829054728552500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 7305604289999667413014) (lf 1679437) (lf 1679437)) (lf 62129856716849)) (node (node (lf 81605370723245044590002182) (lf 8264961083723387158552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 9150620988537844842550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 7674737332057157451802) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 9150621008329054142554) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 8781587024572645507120) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260743)) (node (node (lf 8043618172539877081226) (lf 981901273039798312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 7969786148149640167432) (lf 13624729795) (lf 13624729795)) (lf 55531981545509) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1117012563415990362) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 8265123228703135580212) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 7969741119849947774998) (lf 7449747535) (lf 7449747535)) (lf 1007715)) (node (node (lf 2214731789) (lf 9150503878454858579992) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150566947541339553850) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 7969786161343779700768) (lf 52232775721031) (lf 52232775721031)) (lf 3211535)) (node (node (lf 100615985504407) (lf 810742494416699432) (lf 100615985504407) (lf 100615985504407)) (node (lf 450585) (lf 855760902866583564) (lf 450585) (lf 450585)) (node (lf 1843405) (lf 7969903275824812474438) (lf 1843405) (lf 1843405)) (lf 3473749)) (node (node (lf 4228128799) (lf 1117012562409111592) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 6272586616372495335436) (lf 14295802051) (lf 14295802051)) (lf 15504007367) (lf 810731504870522904))) (node (node (node (lf 1237127) (lf 819738698689347608) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 8264979114614571089974) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192783) (lf 7674728322658879438870) (lf 62128917192783) (lf 62128917192783)) (lf 2023543)) (node (node (lf 14027071633) (lf 8412697165899917639704) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 9150611993433217990732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 8781623044573571514400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845)) (node (node (lf 1677893641) (lf 1008905279020367912) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276715) (lf 972891876976427088) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070927) (lf 8781650096957661364312) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 13893165251) (lf 7453232280287582666764) (lf 13893165251) (lf 13893165251)) (lf 2040039) (lf 100064618266664))) (node (node (node (lf 1663115) (lf 8633850929201975492632) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 8265105215404137693238) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15101206673) (lf 8191075029336124031002) (lf 15101206673) (lf 15101206673)) (lf 2039929)) (node (node (lf 46732801122323) (lf 9150666008041444212760) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 8855491114249139077204) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 7305703380186586021930) (lf 119311441764505) (lf 119311441764505)) (lf 3506491)) (node (node (lf 972865490711134344) (lf 1116992771199516712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 8781325793804024987656) (lf 12819292335) (lf 12819292335)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 972891882010476680) (lf 6124994653782087483412) (lf 972891882010476680) (lf 972891882010476680)) (lf 1957999) (lf 981883683873701940)))) (node (node (node (node (lf 1204359) (lf 1116994971229945914) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 9150503893848021368884) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 6272613643467817746454) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792661942320)) (node (node (lf 1433745) (lf 8855256894083166552088) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 7822338323837052616762) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308436063486623812) (lf 7674755346455666966554) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3449251)) (node (node (lf 7822122132367603810436) (lf 9150422815860589019164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 9150612004428334268512) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070875) (lf 7969903271426765963326) (lf 14967070875) (lf 14967070875)) (lf 3244363)) (node (node (lf 15944730714125) (lf 1053958868151468072) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 7674737322161552801800) (lf 15235375299) (lf 15235375299)) (lf 1603345245796859940) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 8486511179185817124916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 7305703369191469744150) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586)) (node (node (lf 5435957257) (lf 8412670144302153367576) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 9150639005135377612858) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 7969849211738563002400) (lf 65427317907479) (lf 65427317907479)) (lf 3227925)) (node (node (lf 6715326495144419672198) (lf 954857684640038952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 434217) (lf 855768599447978010) (lf 434217) (lf 434217)) (node (lf 1679517) (lf 8191291226307494019142) (lf 1679517) (lf 1679517)) (lf 3277145)) (node (node (lf 4228112407) (lf 1117015860944044072) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 7674539165976971395084) (lf 15369609413) (lf 15369609413)) (lf 16040911015) (lf 981868290979348504))) (node (node (node (lf 9739988966106397196292) (lf 981868287690604568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58826892337187) (lf 8043699250522946633782) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632502292496) (lf 7674755344256643710998) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798679)) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8265105231896812109908) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 7969741127546529169444) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 84628054144109948558278664) (lf 1080962874132037672) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 104466155454618) (lf 5534689829625983565832) (lf 104466155454618) (lf 104466155454618)) (lf 8265145767599913156766) (lf 3424613)) (node (node (lf 6509830169) (lf 9150503889449974857772) (lf 6509830169) (lf 6509830169)) (node (lf 15503909063) (lf 7969759128750899150860) (lf 15503909063) (lf 15503909063)) (lf 2040049) (lf 116557561364520))) (node (node (node (lf 81000834017446539126980612) (lf 7527082313574408159256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 9150548930943806783542) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 6494019610548032061466) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 46732801187861) (lf 1008892084880736284) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9150566962934502342742) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 7969885246033140170794) (lf 14564384921) (lf 14564384921)) (lf 3375425)) (node (node (lf 32437539397651) (lf 981886979388424232) (lf 32437539397651) (lf 32437539397651)) (node (lf 516129) (lf 6493992579054663139336) (lf 516129) (lf 516129)) (lf 7181492323) (lf 3457393)) (node (node (lf 15235063971) (lf 7896026217641687826484) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 7305586274501646270484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194347) (lf 1116991672963498036))))) (node (node (node (node (node (lf 548869) (lf 1008906381149601846) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8633895980591412068404) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 6272613642368306118676) (lf 129207314800843) (lf 129207314800843)) (lf 16040943847)) (node (node (lf 7526974222789667537028) (lf 8633886957998994522136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 9150566945342316298294) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698586323) (lf 7305703371390492999706) (lf 14698586323) (lf 14698586323)) (lf 16577716415)) (node (node (lf 99516339626131) (lf 7822194192156302082076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 9150611998930776129622) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 7969876242132420296752) (lf 15101272217) (lf 15101272217)) (lf 3178821)) (node (node (lf 120409073885339) (lf 963882476215304232) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 7453232278088559411208) (lf 4765294659) (lf 4765294659)) (lf 15772475619) (lf 3424627))) (node (node (node (lf 1597587) (lf 1008922873824018516) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 8855392017465150701620) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 7674566193072293806102) (lf 112713566560397) (lf 112713566560397)) (lf 132507124760752)) (node (node (lf 1302663) (lf 7822338305145354944536) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 8634031091878768312378) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 8191327230915257237530) (lf 14295916693) (lf 14295916693)) (lf 3227913)) (node (node (lf 1237015) (lf 9150566931048665137180) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 9150639028225121796196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 8781541999571487998020) (lf 120410684874907) (lf 120410684874907)) (lf 3211601)) (node (node (lf 86322065875085) (lf 1026938369496236072) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 5903633720499123699724) (lf 55531042086981) (lf 55531042086981)) (lf 1892455) (lf 3473789))) (node (node (node (lf 13221798021) (lf 6346382606463792283672) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 9150611980239078457396) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 7231979443291280621590) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 10805715085) (lf 8043744270026546003992) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 9150539935839179931724) (lf 7583703085) (lf 7583703085)) (node (lf 122610110881943) (lf 7674737335355692335136) (lf 122610110881943) (lf 122610110881943)) (lf 3326231)) (node (node (lf 1253401) (lf 1116987273641295912) (lf 1253401) (lf 1253401)) (node (lf 991273) (lf 972868787232243750) (lf 991273) (lf 991273)) (node (lf 53332690001951) (lf 8191291228506517274698) (lf 53332690001951) (lf 53332690001951)) (lf 3490139)) (node (node (lf 14966595743) (lf 1080992560946429992) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 7231844329804901122060) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941383) (lf 810733703893778460))) (node (node (node (lf 106507) (lf 1116976278524985368) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 8043735279319965663286) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206735) (lf 6272613645666841002010) (lf 15101206735) (lf 15101206735)) (lf 16712130743)) (node (node (lf 14161191059) (lf 8486529178191163850776) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8412724220483030745172) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 7453277330577507614758) (lf 66526426882073) (lf 66526426882073)) (lf 3375405)) (node (node (lf 119307280507017) (lf 963870381587218472) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341807) (lf 6124994647185017716744) (lf 4228341807) (lf 4228341807)) (lf 53332287299617) (lf 3408231)) (node (node (lf 123705863938201) (lf 9150539918246993887276) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630345) (lf 7969903243938975268876) (lf 1630345) (lf 1630345)) (lf 13355992207350703931434) (lf 128652189450280)))) (node (node (node (node (lf 548899) (lf 1116992771199516679) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 7822257255745224917044) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 6493947550754970746902) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040911023)) (node (node (lf 385041) (lf 7822239225953552613400) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 8486529194683838267446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 7674728324857902694426) (lf 14430134467) (lf 14430134467)) (lf 16510599358)) (node (node (lf 99516071190661) (lf 8412526031313100505116) (lf 99516071190661) (lf 99516071190661)) (node (lf 7986470967) (lf 8634085152666482901082) (lf 7986470967) (lf 7986470967)) (node (lf 1794139) (lf 8781541988576371720240) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 1080976068271767592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 6494019600652427411464) (lf 13624713411) (lf 13624713411)) (lf 15772442787) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1008923973335646294) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8486466143189543338036) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 7231871356900223533078) (lf 5436465227) (lf 5436465227)) (lf 1007735)) (node (node (lf 1695919) (lf 8412634115505134338072) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8412697184591615311930) (lf 11879702699) (lf 11879702699)) (node (lf 14295802005) (lf 7231916398394055458848) (lf 14295802005) (lf 14295802005)) (lf 3244301)) (node (node (lf 84023517546408279848181766) (lf 9150620974244193681436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 972852294557827080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794253) (lf 8781587035567761784900) (lf 1794253) (lf 1794253)) (lf 3375445)) (node (node (lf 720662262378037388) (lf 1026940568519524392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512599404548) (lf 7453160222693544607756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13208400242012121219110) (lf 702645114081869848))) (node (node (node (lf 319495) (lf 8855139800492854706200) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 9150666023434607001652) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 8781505945485701529622) (lf 16040845519) (lf 16040845519)) (lf 958565)) (node (node (lf 11879456905) (lf 8634040080386325397528) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 8486484170782192386124) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076798002144061571270) (lf 7969930276531855818784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244315)) (node (node (lf 1677910025) (lf 954862082686615592) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751532957909034) (lf 936845487771353136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321423) (lf 8191327260602071187536) (lf 15101321423) (lf 15101321423)) (lf 3440993)) (node (node (lf 12819095703) (lf 8264952087519248678956) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 8781370831999322030092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175128805) (lf 1116978478823964700))) (node (node (node (lf 1155211) (lf 7895981166252251250712) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 8634031089679745056822) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027432081) (lf 7453205266386399789082) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 12013756563) (lf 8855473066865280729112) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 7969849215037097885734) (lf 66526963769369) (lf 66526963769369)) (lf 3391797)) (node (node (lf 720660063086346376) (lf 1035927976698888232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325111) (lf 7674521149379438624776) (lf 12819325111) (lf 12819325111)) (lf 1585320401054597152) (lf 3391851)) (node (node (lf 1008894837821505680) (lf 8412724198492798189612) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777873) (lf 8781623033578455236620) (lf 1777873) (lf 1777873)) (lf 130857656139946) (lf 1116987274916986924)))) (node (node (node (node (lf 1204357) (lf 981886982677020730) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 7822338320538517733428) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 7674539171474529533974) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713616)) (node (node (lf 1187979) (lf 8412535036313332006936) (lf 1187979) (lf 1187979)) (node (lf 96768634470564) (lf 8855491097756464660534) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043744303020015894674) (lf 7969885237237047148570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139)) (node (node (lf 117110136348821) (lf 8264961085922410414108) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 8855491117547673960538) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 8191327243009885143088) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293511)) (node (node (lf 1286173) (lf 1008922871206674472) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 8781442887394336833544) (lf 14161600707) (lf 14161600707)) (lf 1603345245797105732) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1117012563684425818) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 8634058110177997701172) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 6494019608349008805910) (lf 5302214727) (lf 5302214727)) (lf 1007699)) (node (node (lf 3288473613) (lf 7896161310237346398232) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 8191147090228696973344) (lf 52232775720983) (lf 52232775720983)) (lf 3244303)) (node (node (lf 118208171548823) (lf 819749693805658152) (lf 118208171548823) (lf 118208171548823)) (node (lf 991287) (lf 720657312494387220) (lf 991287) (lf 991287)) (node (lf 1843357) (lf 8191264204709729747014) (lf 1843357) (lf 1843357)) (lf 3490133)) (node (node (lf 2080595991) (lf 1026943867054456872) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 7010456379322219577356) (lf 15369543875) (lf 15369543875)) (lf 15504007335) (lf 819738704125280280))) (node (node (node (lf 1368199) (lf 918817891967893528) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 8412553067204515938358) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 7453376400973216923670) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495)) (node (node (lf 14027202705) (lf 8634058094784834912280) (lf 14027202705) (lf 14027202705)) (node (lf 131953275027600) (lf 9150621000632472748108) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798002144061472918) (lf 8781650066171335786528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244321)) (node (node (lf 2214797321) (lf 1026919677798285352) (lf 2214797321) (lf 2214797321)) (node (lf 105015911276699) (lf 7231754255613330292744) (lf 105015911276699) (lf 105015911276699)) (lf 14967070879) (lf 3539297)) (node (node (lf 2214830105) (lf 8264961094718503436332) (lf 2214830105) (lf 2214830105)) (node (lf 14430036163) (lf 6494019602851450667020) (lf 14430036163) (lf 14430036163)) (lf 16712081637) (lf 100064886702120))) (node (node (node (lf 1155085) (lf 9150359763266782461976) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8412679167994082541622) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948497) (lf 8781370839695903424538) (lf 16174948497) (lf 16174948497)) (lf 1693419988264583256)) (node (node (lf 29139004497941) (lf 774704900767809564) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9150639019429028773972) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 7969786166841337839658) (lf 15101272279) (lf 15101272279)) (lf 3522875)) (node (node (lf 972865490711117960) (lf 918836583665713192) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292319) (lf 7674566185375712411656) (lf 12819292319) (lf 12819292319)) (lf 1859683) (lf 3375473)) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 6493929535256949604372) (lf 1663051) (lf 1663051)) (lf 62129856929895) (lf 1008905281637974068)))) (node (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7896161325630509187124) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104516) (lf 6493974572352735019030) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 202317723467824)) (node (node (lf 1695889) (lf 9150404799263056248856) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8043699252721969889338) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 7969903251635556663322) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 9150503880653881835548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 9150621011627589025888) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698504347) (lf 8781587032269226901566) (lf 14698504347) (lf 14698504347)) (lf 3342667)) (node (node (lf 18143888187405) (lf 1080980466318344232) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 7674755336560062316552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789605) (lf 3375485))) (node (node (node (lf 11074117765) (lf 1053967666459263076) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 8634085131775761973300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 7453277321781414592534) (lf 7449731143) (lf 7449731143)) (lf 2023651)) (node (node (lf 3288604689) (lf 8486457120597125791768) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 9150666026733141884986) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 8191210140623480274976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 963864884028997672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434201) (lf 792721503199559712) (lf 434201) (lf 434201)) (node (lf 1008926177527169180) (lf 8781587036667273412678) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3359067)) (node (node (lf 6375596055) (lf 1035953265466703912) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 7969687071156861091852) (lf 13758931077) (lf 13758931077)) (lf 16577781927) (lf 1026904287253135384))) (node (node (node (lf 9740061023700435124228) (lf 1008889885857480728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 8265060179407863906358) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540220432) (lf 7969903249436533407766) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986798647)) (node (node (lf 1812127763) (lf 8486511163792654336024) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8855401042256591503444) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 7969759141945038684196) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 88520954929301) (lf 1116991671687872552) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155389082) (lf 5903624711100845686792) (lf 104466155389082) (lf 104466155389082)) (lf 1843297) (lf 3457381)) (node (node (lf 87046200935750735069642768) (lf 7896161321232462676012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 7305703363693911605260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136355549855972) (lf 117657073008680))) (node (node (node (lf 81000834017453136398098442) (lf 7822230218754297856024) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 8265123229802647207990) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 7305676349792728727578) (lf 5839167571) (lf 5839167571)) (lf 1007675)) (node (node (lf 46732801122309) (lf 1026906483658653724) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148162724) (lf 8412724221582542372950) (lf 12148162724) (lf 12148162724)) (node (lf 136903762043033) (lf 8781541985277836836906) (lf 136903762043033) (lf 136903762043033)) (lf 3408193)) (node (node (lf 50031738724379) (lf 1008908577555300392) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228259873) (lf 7674584199774221926408) (lf 4228259873) (lf 4228259873)) (lf 15504023779) (lf 3482023)) (node (node (lf 11476983971) (lf 8043600170231632674868) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 7674521155976508391444) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090799) (lf 837769595577647158))))) (node (node (node (node (node (lf 155659) (lf 1008906381418037302) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8855256909476329340980) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 7010483405318030360596) (lf 129207314768067) (lf 129207314768067)) (lf 16040943823)) (node (node (lf 7527046286980976582794) (lf 8855247886883911794712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 8412724203990356328502) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 7674638252865355120666) (lf 14295916739) (lf 14295916739)) (lf 16040845503)) (node (node (lf 117110136283283) (lf 8412490002516081475612) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309043) (lf 9150621006130030886998) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930329) (lf 7674737344151785357360) (lf 136904298930329) (lf 136904298930329)) (lf 3195205)) (node (node (lf 120409073901723) (lf 981896874993221672) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 7674593206973476683784) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3506547))) (node (node (node (lf 1597603) (lf 1080980467862077524) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150539922645040398388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027432077) (lf 7969714098252183502870) (lf 14027432077) (lf 14027432077)) (lf 974965)) (node (node (lf 1695879) (lf 7896125281440327368728) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 9150539925943575281722) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8781623041275036631066) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 47832447000599) (lf 8855446047466539712540) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161174) (lf 9150666049822886068324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999919527894007962) (lf 7969903274725300846660) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244369)) (node (node (lf 10537361557) (lf 1035945568885194792) (lf 10537361557) (lf 10537361557)) (node (lf 46734412128261) (lf 6493929530858903093260) (lf 46734412128261) (lf 46734412128261)) (lf 61029808136231) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 6641530511643681980440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9150620987438333214772) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 7305766419586253045782) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 11879456909) (lf 8265105198911463276568) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 8043744298613848326220) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 8781541979780278698016) (lf 122609976631495) (lf 122609976631495)) (lf 3408153)) (node (node (lf 1677910037) (lf 819754091852234792) (lf 1677910037) (lf 1677910037)) (node (lf 991257) (lf 909820591069544490) (lf 991257) (lf 991257)) (node (lf 123710025162959) (lf 8781587038866296668234) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 10671579287) (lf 1117021358502264872) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7453205258689818394636) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941351) (lf 819740903416971292))) (node (node (node (lf 221195) (lf 6641602569237720039448) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 8265096208204882935862) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174948559) (lf 6493974574551758274586) (lf 16174948559) (lf 16174948559)) (lf 2023655)) (node (node (lf 10403111059) (lf 8634103130781108699160) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8486511196778003169364) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 7674638259462424887334) (lf 66526963769429) (lf 66526963769429)) (lf 3391789)) (node (node (lf 88520954912905) (lf 981884780365135912) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341791) (lf 7010438362724686807048) (lf 4228341791) (lf 4228341791)) (lf 1585320401457315920) (lf 3424615)) (node (node (lf 123705863905425) (lf 8265105209906579554348) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712325) (lf 7969930265536739541004) (lf 1712325) (lf 1712325)) (lf 131407411962027) (lf 136348502523944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 8043618184630142189620) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058123378647646346) (lf 7010456384819777716246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8855513644349823500462)) (node (node (lf 385055) (lf 7896026202248525037592) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8634103147273783115830) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8781532969282489057306) (lf 14430134419) (lf 14430134419)) (lf 15973728446)) (node (node (lf 117108257235077) (lf 8486313007608072929308) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691307031) (lf 9150593986731289870426) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 7969903263730184568880) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 8043618172539944263818) (lf 1117004865827602472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 7453277314084833198088) (lf 14161584323) (lf 14161584323)) (lf 8634112179769926238370) (lf 3408249))) (node (node (node (lf 4630585349) (lf 1117010364392734806) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 8634040095779488186420) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 7305658333195195957270) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 7600842271574581133446) (lf 8633995044390051610648) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8486484160886587736122) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 7305703374689027883040) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 9150638988642703196188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450613) (lf 792710508083281932) (lf 450613) (lf 450613)) (node (lf 1794205) (lf 8781623064364780814404) (lf 1794205) (lf 1794205)) (lf 3391829)) (node (node (lf 2214846491) (lf 1053962166686400552) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 7674521151578461880332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13208400238163494748198) (lf 83571943735320))) (node (node (node (lf 581639) (lf 774702701744554008) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 7896044233139708969014) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297862) (lf 7305793441184017317910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958549)) (node (node (lf 14026940553) (lf 9150548914451132366872) (lf 14026940553) (lf 14026940553)) (node (lf 131953275027628) (lf 9150566957436944203852) (lf 131953275027628) (lf 131953275027628)) (node (lf 8191327264458147414166) (lf 8191291205416773091360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293467)) (node (node (lf 5972893719) (lf 963869282075574312) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 972874284790382640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321375) (lf 8781623070961850581072) (lf 15101321375) (lf 15101321375)) (lf 3473761)) (node (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 7969732107153134878732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1892581) (lf 98965106622504))) (node (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8855392018564662329398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178579089) (lf 7674566195271317061658) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 14161240211) (lf 8855491081263790243864) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987481624) (lf 7674728331454972461094) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3424565)) (node (node (lf 972865490711134356) (lf 1053942375476805672) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325103) (lf 7969669054559328321544) (lf 12819325103) (lf 12819325103)) (lf 15101321425) (lf 3441003)) (node (node (lf 1008894837821472912) (lf 9150593961442522431532) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1712265) (lf 5682272796012252938260) (lf 1712265) (lf 1712265)) (lf 130857655943338) (lf 819754097556504628)))) (node (node (node (node (lf 1335429) (lf 1026922978950807610) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8265060178308352278580) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 8781343815899115896854) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713584)) (node (node (lf 1187975) (lf 8486322012608304431128) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 9150639002936354357302) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 8191246166121964421146) (lf 46734814781461) (lf 46734814781461)) (lf 3227907)) (node (node (lf 117110136283269) (lf 9150404801462079504412) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 9150639022727563657306) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 8781623053369664536624) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342663)) (node (node (lf 18143888236565) (lf 1026937269984591912) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 7453367386077380771848) (lf 15235342531) (lf 15235342531)) (lf 1603345245797105700) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1026943869671735392) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 9150566944242804670516) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 7010555464011580047382) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 5435957261) (lf 8043735262827291246616) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 9150611983537613340730) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 8781442900588476366880) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 118209782161559) (lf 837764092583575592) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623145) (lf 792714906532446228) (lf 8120623145) (lf 8120623145)) (node (lf 1745101) (lf 8781560015069509140550) (lf 1745101) (lf 1745101)) (lf 3359063)) (node (node (lf 4228112411) (lf 1053965465221333032) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 7305604284502109274124) (lf 125907840311491) (lf 125907840311491)) (lf 16577847527) (lf 837753102903230488))) (node (node (node (lf 1630343) (lf 954846689523728408) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 9150422830154240180278) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 62127843418129) (lf 7674737329858134196246) (lf 62127843418129) (lf 62127843418129)) (lf 8121147479)) (node (node (lf 7674638256168252833928) (lf 8855419023669752184856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275011216) (lf 9150639015030982262860) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798001593970114710) (lf 6494001601647080685604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277089)) (node (node (lf 5972959257) (lf 1035926877187244072) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 7453115184498247565320) (lf 105015911211163) (lf 105015911211163)) (lf 14967038159) (lf 3375461)) (node (node (lf 53328528777241) (lf 9150404810258172526636) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 7305676342096147333132) (lf 15503777987) (lf 15503777987)) (lf 1974501) (lf 112155286634507))) (node (node (node (lf 42334217805837) (lf 6715425574329711493144) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 8486466144289054965814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 6494001596149522546714) (lf 132506252353681) (lf 132506252353681)) (lf 16712122584)) (node (node (lf 46731190542357) (lf 810733698323644444) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 9150666041026793046100) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 7305793452179133595690) (lf 123709622509721) (lf 123709622509721)) (lf 3309887)) (node (node (lf 1269787) (lf 954865381221548072) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 7969714090555602108424) (lf 860289795624386718) (lf 860289795624386718)) (lf 6913040483) (lf 3408241)) (node (node (lf 11476967587) (lf 7527091336166825705524) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 7010438369321756573716) (lf 58829979623499) (lf 58829979623499)) (lf 62129856897071) (lf 1026919680415924276)))) (node (node (node (node (lf 1335435) (lf 981896878013235276) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8265096207105371308084) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 7010483406417541988374) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175194289)) (node (node (lf 1302667) (lf 8043618169236979400728) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 9150503897146556252218) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 7969930273233320935450) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 8486457122796149047324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 9150639026026098540640) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 8781623061066245931070) (lf 122610245066955) (lf 122610245066955)) (lf 3457357)) (node (node (lf 1279039888305635348) (lf 1117009263874179112) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 6272559594774731063308) (lf 1613893) (lf 1613893)) (lf 125909316706469) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8855446060660679245876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 7674638250666331865110) (lf 7449862223) (lf 7449862223)) (lf 2023635)) (node (node (lf 5436088337) (lf 8634031073187070640152) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8043735291414593568844) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 7453367399271520305184) (lf 122610110882003) (lf 122610110882003)) (lf 3211543)) (node (node (lf 7896026202252887867526) (lf 981879282806915112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 991285) (lf 792721503602212896) (lf 991285) (lf 991285)) (node (lf 1826911) (lf 8781623065464292442182) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 10805829787) (lf 1080989262411497512) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8781343810401557757964) (lf 15369674949) (lf 15369674949)) (lf 15503777959) (lf 1053925885017407512))) (node (node (node (lf 10268778629) (lf 1026904284635398168) (lf 10268778629) (lf 10268778629)) (node (lf 102816082665643) (lf 8486421108292781178934) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078771728) (lf 7969930271034297679894) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986667575)) (node (node (lf 10134659219) (lf 8634085116382599184408) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 9150548947436481200212) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603545) (lf 7969786163542802956324) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 84122774184073) (lf 837769590141796392) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816283967642) (lf 7010429355525432049672) (lf 102816283967642) (lf 102816283967642)) (lf 53332690018385) (lf 3506533)) (node (node (lf 88521357631641) (lf 8043735273822407524396) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630405) (lf 7969786150348663422988) (lf 1630405) (lf 1630405)) (lf 61030076604459) (lf 119852807553035))) (node (node (node (lf 112711552868493) (lf 8264952076524132401176) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 8412697182392592056374) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7674611231267590848538) (lf 6107603027) (lf 6107603027)) (lf 25502367860)) (node (node (lf 83417800140907063963435012) (lf 1080949679992406044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148162708) (lf 8634085150467459645526) (lf 12148162708) (lf 12148162708)) (node (lf 16711885013) (lf 7969903260431649685546) (lf 16711885013) (lf 16711885013)) (lf 3440961)) (node (node (lf 85231410240267290920763402) (lf 1053944574500093992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 401441) (lf 7969732104954111623176) (lf 401441) (lf 401441)) (lf 15772459235) (lf 3506545)) (node (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 6125012668180596998164) (lf 129206375243971) (lf 129206375243971)) (lf 16175194343) (lf 918834388870463542))))))
set_option maxRecDepth 524288 in
private def p22339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152434441678196059c01b8dda8f131e7c3a885668f0b1c843cf432b835237f2191c3230c820caa34cc0650d3101e60598078800b013c0024001885e00023bec10d1afd1dce0688d8680bb012402e45e58cf217922f1c6790bc5178633c85e08a2b19ec28a45118cf614422ccc64d0b3105fe033817e80f7019403d43cf809e0f3a1e6c04f07990fee03583fa8797013c1e543d1809e0f42118c04d046108ce0268232825f012c097412b809604aa096c04b025904a6025812880fb019403e477188aa107217cc65105f1128632784a0893f193c24f449d8c9e12721a6c67d0699145e33d85168a2719ec28943518cfa0d421a7c67d069d126e327849a8b3719342cd45958c9a16522cbc64d0b2d1dae3c987848ecf1e4c3b347398f261ce23adc7930eb51d4e3d087888dcf1e84373400f8f16003a35dc78b0d751c0e3cc8de48e031c0c38046f58e061bd2375c7030dd51b4e38186d28d931c0c36447518ea61d423a2c7530e891cd63a987348e431d4c39046d18ea61b423b4c77d0ee11d8e3be87688e3f1df438f475d8efa1d7234bc7ab0d2d1d1e3d5876a8e571eac3b146f98df21caa36dc7470db51cee3b9873a8daf1dcc36b47078f361c1a36cc79b0db119fe3d4867e8f3f1e9c33f47898f3e19fa3c3c7a50cfd18ee3c4863a8f031e1c31d46978f0218ea007c697001d375606e804b1bb9368e06180351bb5367e33d8dd49b3b01c46d14d6f80e2367236fc0711b3d10260398408811301b4044423b80aa08ea205c0730815103e039840e847f015411f423d80aa08f2120c055048109de038827684df01c4137427180e209c2139c07104e509d60388d6e838301c413a413b80a604ea0a0c0530281050e0298142810b01b4042408380da020a043c06d010d04fe029813e827b014c09e40ef80de03ba0c6c06f0319062e037818a832301bc0c8415d8382014c0ae86de9bff162c01446e98efa1ba26fec0c503d10f7602b83dc9bf717ec3474b8f849209345c7471d8df21c726cbc0391b2d37e602a82bb0b7609026fbc1c1015d37d60fa82269be70f6c2694df1819a0abc16a4d7180e235c26f7c47d0db92b1e25c8ac68d331a6403d4ded8c2611726f5c70d0d411c663cd87189bd301c415680ae881b01cc2064ddf859602ba049c0931bbe04aa208c0730821379e23680ae9b03027416a46b181261ac43cc872308b91ae635c80928ac7158c6c04de58d62024a3c1c0930d621e64350805c8e2f1e843c1863a80b7012402d46b3809200bc02d4695801e024c35986948e131e2c38446f78df21c5a367c6f70e8e1b3a34cc69901253606049845f1b021ac26ecc0990599375624085410a251e4602a87909ba319fc3c787a10f3d018e04c80a500c535ce1ed84d68f230abc6e8473f8f421cfa397c7930f211bee3d0872e8de31bec378469381861a4a38ac099013e3752352c78b0d491b863d586f08d571e6c35546dd8c7619fc6b987808d5318ec6ec875680f306bc0cc809300f21a6635887990d511a4e03680350105001636e86e10d261a64350871500091ad635a8092800b001402e4de381260f3435a87118f161c426f0c0dd0d6d018e01b80628d6f1adc04946c18f161b026efc6c10f161ad235bc6b71b2604a2002c00507991af63cc86bc9bbb06d40944ddb80a2018a365c79b0d951c363cc870c8d671e6c359418f80de063a36fc0df02751b0e36187730dbd37663d58780845701c41154dd785720ca23b6c7a10ed908ae15a8272844b089400b822a9bab00ec0414dd380aa0ae46e8c1f50475373e02a82b903ea08f23bdc6170d3b1a743bd4dcd8032009c1114dcb868a24ea0c9c06f032537262ff868a83ff07fc10086489b8f04dc194478d82fa067a376c7a10dd91cde0848dc48d371d3434d8dc68d3f1cdc34f878d0ce9371e3c886749b8b0b8c17f4dc38cca19da3cec79d0cfd1cc6398869b0f471e8c33f4dc1858e185a6dfc1f900511bee34f86fa9b7b15a4327847d0e9a36bc24e4dbb807a089a6dcc1091b6f0b9417f4db585ca36ce08882fe8f0b1e1431d4db188de18926d7c7930e6136b6330868a9b571d143a986f28e5b1cb439ec7ab0e7936a62898da78c761d043c987848ddf1e4c3774da5804600942c74da3840a0adc1384da18cbe138c09384bc9b3f0ad41374d9d856609c26cdc6750ace1e443c9874c9b330d6c1af807103ee0ad41384d9780a2033403144d58726135208cc0df023136563898d938ee61b0a6c8c2e505f9029e05180a70051363e326859b1b1b19fc3ad87930f4507e60fc81fb0c91360e07284948003001400083cb1b0611726c5c0df023507c604b80a503d907ae0f8809903d5362633086769b0f0b546c2c0a903d9360e3868d818f321c8a6bfc101042a00a226ac073088a1022267c4d50c7e133a6bec48d091e191c17e8d7b8442086401444bf899212fc0b74d798cf60fdc6bbc5111aeb19fc39e8d738f561e726b8c2b704e535be0fe826e9adb1e3c3acc7a10eb135ae33d8d698506359e33f86e90efa1e926b2c6470c7e071c0e483269ac719ec1fb851688cb119423980ae81df03bc0c64b019ac62bac26e8b009ac713842738adc9ac3121c24480289abf0b1430e4d5d8cfa0b841b1834c9ab719ec2a084810a21356619a834512d213844b24d57866a0d144b84d55858a0a0a33ac64b0ce9) (ReplayFast.packedGroup 6 0x19c4266478585d2041c18047718f0a1dc25e0c5f50af617825dec15502b215b25dac3b5078600a201fc03f01112ec603980711c012e8e0788302973f01b4038821d05312cee2ef8cea967319742bd86dc9667199c6e4480b8aee193436e48098a1219da3ffc7ff175e10545d447ff882e1064629478988aa1e223fece7d0ad11cc63988e728fd713e473247c78a0619da3c0c637060603c424f434b8f02067639a849a8337066c3fe834b00da01bc0ce87fc855315e42cb419b80e20aa43e38199033630123e3c2a900da01c45cf81971781198e1fb85108c4313a427ec47f0939132e23e84df09390c4e33e873085a715e412e83f70bc90676265831317de30240ce8ba282c714fc289400185a600040b18663003a027c09d814301420ddc27e86208ef716c432444fd89fa1f343bd87cd05c21f1c37a834f02fa200c41a47c78cfa19fa3bdc06d00de193c3288b33167620ac3fd819b02222ce2310c01d013e04ec0a184fd10250b4e0008663003a027c09d814309fa0b4a265c06d00de318c5ff819d17610b4e1b18812835b1e1c0aec69d0c2901363bd87868003058c331801d013e050c0ae87c700020134169817d100606b2169c09f003a050c1b0864b0142025403786691c261a3434584c50be60b4c0f684cb0a6e3a94644837d18e1132e751867d0ffe0d8c40587eb058a115440343f98f0e1d742ca42a980da01c40378bb318ca0674600404d8002198c04f801d0286058c0ae87c706c202544018e13100206b40f68ea302fa0d8c038806f0fd620240ec825d18c90006050801f00da01c414b8ba10476184413c809f003a050c331816302ba1f1c1b084b1012a19a44018e130d1a1a2c40081ad03da132c262862102fa00041b1880880033a8c5da806d00de0fe41fb87ff0a6e3a9463c8c71192a2ef464f804d055206cc05980010d311ffe1b187fe976b01cc0378c9d18da159464d4ba180e201b414b80a1012a0b523e3c3630f8d201e3c3869d0c31200e039806f09161544293480180e601c470647ef8cfa3a5a0aec663013e02841bb833502c61f1c3f7864b0cfa02543cf867f0dea05743fe82ff03da0b64294834f02fa06b20aec7450e6a198c04f80a106ee0cd40b187c70fde007409d806d00de03c40ae81610222200440185290a6606b43ff817d08fe38bc5d08bb490073a9c40381d919751ff6036806f0ffa200a5d0c419093d1ff63fe8c0703362f0a401cba118d106b619a880282c7198c00e809f0276058c0d68cff0f33027c3cc4cff80e614e403887ef02120bfc29a86450a7614bc2f8833500e601c40378801100e1ffc401880909ce0fdc67f8d1b06963272753c80109ce201a3f7c335067e1fba752cea309ce0d8c4004ea386c6201a0d6c01d013e04ec0b181431cca204c19887e882c701b4037816102c606b271fce3f0f453a86398849a9d3f17ec3124e9d8c9619d43c78c038eb21d4c31985969743300c0ce8bb48ffb065c0cc8ba08cc7007404f813b02861ff440e84fd8cc613f433b47fd866a1ff274dc2b303fa08f274cc2af1d253a5e12e879d0dc20d32101c203040a192274ac649040a0d7a749c1f504793a460e4835703153a3e06881c3015d3a36156828b1d1707dc1374e89804a39dc6b0811a8197032c01c8dda9d0f0f540144e858af2166273dce7b015e01bc1af444b88961a22741c5df07f53a060da80dd02fd39fe15883769cfb1d443cf4e7b80e20ad405740938096024a73cc045005139de2c382d78cde1922167c2d701360b3a6dec4db1b7930ce1858c329ceb15dc2cb4e7388fa136c24e4e718e561d5a737c10905fd048e070818a823b048c00a811c9cdb1d6c3b74e6b81a607ba734c7870d3a1872733c6450b45399633186769cc7081c1814e61830a397e172835e9cbb1bec3ac85950c6e126a72dc21d0601396633883269caf0efc72ac483095d394e3c387690bc9394617183009c9f1e3c33a4e4d8ce204dc1934e4b843a3642724c26706bd1e5e24e87350f2e19d2723c57f0bd53916338813709f61342721c74b0acd3906369867e9c7f36bc24e4e3d8b0616040144ddf8592377a71dc603015d38e615e860e9c6f099c2f64dd19ba219d271ac72f0edd06860ec81a09c67110c23b80ae9c6315e42f24e2f88fe145a716c6690d2138ae03680c5015d38a601f808486d30d2c1b44e278d561c3a6f5c3cd1bd6017205ac5850bd501ee05a8419006201ea65fc0b5083200c434c4bc7978e106c65f4035806a0212290c52101dd15be28d856f0ab63896334868a9c4714142b941bf81c206fc0d1818a9c430b9c17f4dff816e00c420d807a9a8b16346ff4d359a6a10c421d8d309a6b35142178d348b8b17042e286489c3f163c3244e1d8cd61a221cbc397072a192270dc6010d11386630f86889c2f0b8c17e4e1580a607340574e138cd215243464e11839e04ea707c6070d1138362fd85ee9bef014c6fb4e0b854e1ad2704c1d106ed381e1a581b702fd381617f82289c07046c09180e305f938062c285f09bfb0e141e54de581be050a18fc31f062e1922361c57f0be108ce1878dd50d8608ca6eec6e10f39361e0fc82269aff1bd431d47a98f520dda3d5c3770cd21ea615e86888f4f0e141e647a58cd21a223d0c1cd01be04ea3cdc7010cfd1e66050837687230e441c786488f2706e4381478b8cd2)) (q (ReplayFast.packedGroup 6 0x1e7439e8d629f7718fc3464fb986da0c9a7dbc5411c86356a6f0c04b1bc13ed60bb8d629f6705dc12c85e49f630bac7bf4faf85d60db41ad4f9185d60db41ac4ac18cf63e424f1c9e315c22b0433d8fad858a3eae22a8e689f530bac3328f7e9f4f0e342074fa58422083c4a04f7f9efe0d627d1c66f0b131624324490d921a0d627d0c345129d3e7e1af835b056a09c26e8c64b1ba13e7619789d69f3719b432449d3865e19445348f7713a53e661978a66833b06743af4f9788fe3e5623e8afa9e1b193c3a94edf9e1a3b7a7c9c3a51d411bfe3ad86fe9f2311fc7504f8f874a39727c6c3a51ef33de4399849a9f170cec4d94f89868a2542041c0c5010538c612c8e308c731e1c3d1875d0dde0be431c85968d2f11f434b44a189421d7a7c3c90d064916ae3b185aa9477139c51d4f8583b639f27c1c66f0651149629286489d43193c7504ed38c9e3b4c3cf4f81891619c409b84d09da71cd47694f7f921a3b527bec1d903aa21fa7bdc6610d113de63ae8bfe9dc700f40444421874a193c3cf87a31dc61c843ad842104fe3b0a1cdc39907353dde1088f469eeb0e947b9c5790cf20fe27b8c3a50b293dbe1d285790cf2193c1fc4f6d8eb63b0a77ccef9143d3dae01e80849ed33cc47aa8a269e630cfc7984f53865e2a2a787cf0f067e3d4a380cf4b122501d6369870103b20d7c1ac817706c206841c08075057e0a5a7b3c33f14793d96064808489431cd42504f63865e29827b0c33b131d3d7e1a2894a9ebb110422486249eb70db4335868c9eb32c6c26d8b0488170e4c222840a9eaf0cfc5384f55865e29c27a9c33b13753d461978a849e9f25741988a089e9b120436e4f4b867624027a4c2071e8f19e42bc8f459b1a165a7a1c6690c913d0633685ca9e7f0cd45444f3d8d3615a26d5c64b0ca21fe21a8cdab06a13cee15682769c871cfc7214f398676272279bc34512993cd624680289e6704dc7684f31866a27e2797c33513f9077e0ef80ae9e570db47954f2d9bbe1892795c66b0d213c9e12285ac9db7127c729c7350ebd18ae22482b71e4d179672986290c5617943a185169ca71e74729873d1db53ca633385ca9e4f09dc01384109e4b123c0144f238c8618f42664f21864e3c7e0e380e703193c7619a89fe9c6b15043fe4bc19c6a2f0278dc57707f13c662bd8e5281ab035416a4f1783b224ba78ac02905e63c4e24786488e5b11fc717872d09353c4606f83289e1f254c1a28a408d6303043584f0d86760cfc4e34f0b868a25523a4c73d0e913c2600c8228800b00140b94edf9dbe292a3cdc79b070135fe2bd8d7e8edf1dac3b785e49d63136c07d81d91d6239ca783c32f15113c161978a909e070cbc54b4f01878a3bfe10f85a29dfb192c3278a269df70d144ad4ef9867e2bb277bc3bb0b45394e33c8e529deb076473e419f9c82067a779c5f30d2138d671a8c069de30b1c7344eef8bea353a423c1db108d3bb60fe82b304ed3bae1f085cb0bb93ba6330868c9dcf138445a419f83b2067a772c76917813b8e33c85791ca5284633e867914213b8627384db14613b7e1a289589c8b256419b8a048adf122c7224369839615ba152c2a506d132ee1a38cba9d1f0ac47474edd85ca0d6275bc5b51d6d14860e585209b3b179c6ce4275856609d2001c5a700053b6e31b85169db311542b34ed79ace0a1276ac2eb06493b4e07c84ca9da313ec2674ecf841a39d2371c7590dc53b36011801504513b2e0fa823e9d93191c1944ec785ca0d6a1e7c385079d00160a08de502e9000e00180049d8b01040904ec3874a3a12458c8e911620e9446040cd819a0b52760c35f0516366275fcaf1074a2b52061c56508bd00d606180349d7b07dc1134699816e10cc34c4e1d8b1200a26b7c4e71d3924360fe8d6e920f38741bb48fd8b160ffc2f548f591ea23f4481820f120d23f6105820d121923d647a88fd042223da75dc0d103d214d40f74eb984ce0a5275bc63d0c8607fc416c2af0479209626f84e309ca2bb2411c82d104a1384411482d89ce13744164eb588f20fca759c47f09353ac637d874b0ad939f673e856c9d4f12543244ea3837a12e40954deb8ce20cb235dc6bb0d992e7612e8d5c96b32e7420c8b589b9306146e447af8cd63a8a003c7130e22364c35a80070255047e321863d09a501e6151806700f102962bb8594812f10042f5400d9b12003404b8eb10a120cc43d740979b123aac2848230801b36240528097003600440a281ef1d4e003475584ff023d003619983430fa5000e00680031bd53ac628487b49d4f014c0288ea69d5f1a8438683ca9d5b11f424d4eab8cca3992121c243048e2e4a754c14f16c53a9e5f88ea702a22d6e0a48b5a9d4f014c5f880511d4b2d8c0a38b5c97e305540a9814d17e13a8e02a805306da0bac1964e97843a399c17e4e6580aa014c1718328846308c41a1833d0f9d08c63d9833b0f5d001600282309b930bac1ad45bf8b7e3a4a212c4251b530e342044d1b8cd61a2a67fc1ff047504be0da80dd025d33ae246839b8736192265dc343067a2572379c6f30e8a144a3a1c7690e8531e602a823d003e02ba636c67b05c205f46d44c658bfe318e3338688980f195433a4c0589063006338864897ff15e42ca44238c9a108c6c7875305022fbe3bb861c8e3f15fc13085ec88471e1c38f84229787) (q (ReplayFast.packedGroup 6 0x274c7d444238a1a289450e84551f6d0ce63f586610bb619dc26c886908460ce447744238cc219dc26c847f0c9e3e34211867b130e0d0c22a89be90d3193c4c58985115a21ec7bb8868930b193c33d81db1c6a2612469cf9f06be008c4694985868626124d6c39707b9234e0138495040521ce1728a030e4121c63268f46883f1cf43a3841e8673115433d89c50671166e1d28eb31ca6166a403c8d3068626b2211c8e9100e21c219cc8e710e60e94211400f801e0ce44d5c1850e41262633c879e867314ec19c493f866229c246bc3451321150e327879f0e6a374431885428e8311fc3a08d9e8673175c19c800e8eeb17cc29f8f7a86730ce47f888d705ca14e43ba8ae916191dd619c88d70a7227f419c88d713560ce446b8775068a26223bac8d706723fc43258774904f12346bd477585ca1e7439e87751fe5207e0fb8d908673235c32585390672207c4f18827068a26ba413c47f0cf6139c5e0481f8c9614e458a8af3066a3cac54a433991ae192c29c86790672209c40f89df1f5a2afa40fc64b05ca157c7ec84e7127e207c7e783350ea61e7c52d878f0e6a1cdc6038fcd1c862b3249fcfbb068a24fa413c33911ae14e47f18827068a260a413c5391b960b1422a86790c9639a219cc8d705ca0ce419a8a830e6e3e441b68fcd0ce23e1a19cc67911ae192c172855f1fb214e47f18ac3104e0fdc7e7879d0e7a356c56e8f43091e11ec2468d631af605dc1808faf021229bc19c88c09fc7235c273847f0cf22f0632582e51219235e46b853917823fc41728aed0c9e1e7439e87751fed2f066dc82df17822174717c33111252f0616f8343066625a246bcbc111ae2c5c16f8a81066226ba46bc679178214e446b8acf13d62b8c58c84550c9e3f8a46bc5391b72235c45bc993068622da46bcdb9115236e416f88d710b60cc444848d79b7238bc46b4ff58a2a159a7c2ce6f11e1261e32789869317262c1a188ae938b13a4327867b1f0923be477834313893fa6333868a9f6b02ac23c4bc197820b9429c8fb51fd239bc4614fe985be36e4446833110ad3ed65e085390bb20d0c4cf4a15942a260a5e0c2e51f6a2f042ec8fc79cde21d25e0cfb51f8e0b942ec8bc108aa193c33d8fe2978339bc45948078cf60fdc22a8bc10a7e3dec2f988069f6b3f1c2ec8343131e13a4327867b1f693f1e6dc8fc69fab12347a14fc78bb223cc1a189c89f7b0b140264ae995d211fc32587a3102213ac73788de8e8320443a04fbb88aa192c7f14fb588aa3e127d4c99b068622fa721c66d0c9211ec247848d093a35ec07883009c5f193c22a898789d23e12454c987068622a2403c2c5100d235e4d8834311ad2f067218510942b0d0c4524a07891a1922501c1a705fd27f61a2899493570d144d5490d8f4620466d785428eeb05dc37745438a861272390c2e50ddf36646c846218e7a3fca2afc11304420c022a1c0f105fd14563a8877e883f0fdc6b185150c6e14fc2f0841d8be63dea1d3ca671f7a11fc53e42df86da3ea212dc72b0ee9003e2ec852f001e096c51b83351efe27f212dc539001e096c29d8a1b148228d477e89cf0f0e1a742eb83a11499096e29d800f0a723bf412d8a350a720b7c1d3841d1aea28d41fb85d709ce38bc0bb8faf0b9e281c6e88bc10cb2280a20ec3351e5627da1d3ca1513961e1c34e85d7144a0e8622a8d5e85bf14e451183351e56281212dc539143e11fc51a879f0e8a3f540bb8faf1e3903ce07c8620801f14ec19f800f1efe3d42007cfc50ca21e7c39087451f7611fc079825b1ffa13a41d08f6307ee35e42af841d083e12642e7832f13ae0e9c1fb86511f8a1e8c377800f15260b7c78c827f05f10e867d781771f8e358c07e88b284b72c7c27484db11e22c2478180fd826e2432079cfbb08fe19447e2879f0e8a1cd4560849d073e03cc07e8ff51ffa3cac7da825b13ae2ce42e789f284b71944197800f88fe3f143cf8745032a0d24530880d1022358c1d083f71af2150c2e7817f15261b3478c825b001d3ed616c82db1fd23ed45304ffd8ca214e47e2879f0e8a3fdc0bb8faf1ea53fd67dd86511e563c0a7ddc5391fea3d52795c67b1f5e05dc3cf87451ff214fc7dd8f2a9ff714fc3464fe99fd236642d14ff988fe144a7fbcad11fce2c3c6b18b1e9bd704dc6f54ff59f8a2b8c57a8ac507ee3ece7d78fb31f213fce23f8d629fe319ec33c8b0c9fdf18c475042d78afa0b5a7e7c5830b023f3a7f6c3b70b453fae19a8345128d2b8633d867915c129ae32c865514d53fa632285831f3d3f9e587847f15d93f9619d88649fc70b147344fe188fa3a827efc2f306b13f76029805102e13f66037801f1f3d3f5e1fb8d429f6f15047db856707ee1d3439c8fd6940f3f645034fd7945e22145028fd7090236827edc57b0bea178a51ac67b0cf228d24fdc6590cae27ea7ecc6591ba13f5e51a8541145d3f565198a171ac628f27e9c06f00e20d7246cc8d909c62bea7e8c4831e853f3e179802903063e7a7e6cfaf03063ebc486818102793f2e04e855a85e70bc417980289eff0bac1b6866b1efd3f26197833d0676214a7e3cd631b3e2b2a7e2c67b0cf22c5a7e1ca8514f6298454b85411af13f06197833b12e53efe15b868a921b0bac1b6866b121a0cb2795c2eb1e560db433583591b3a19227ddc36d1f753ef633c8a7d14ba) (ReplayFast.packedGroup 6 0x19943e3418186e206041ad48d986de180c34548c98a063622463c65f1bdd21a623f848115bd1d0e1b78fbf06b11cb646d84e515f91c863a18d628b0f13842c3469783ee36ea2c3c4ed1191150e33686490a27161c70e442187b614fc799441f9f4600a20c2c18506b50e9e27084e713b9003e29c800e86ab0cd44b1430d8d2e1d5a16dc6711b8d058e24685871f3503f61d284a11d8503ce2468e76801f058c00780fd01e60b6c19f8a3885b70b940078e6f068e236a07ec0f3001e058c07e82db1efe0b7e19a833f14010b6e00782db066a3dfc54742db89ce003c7bf864b0cf21e8c19a82e50a5e1cb453f40fd866a3dfc53440f382c60b7c0078aef001e0b7c16d8a45164a19e458d864f0f3e1cd43a2830d162203cc4758f0501fa3ebc4348b04861b06147d78f0485b7003c16f8b250c9e26243a2852f16220b6c76381771fe614ec56942db85ca0db454883331cde23aa0b1c30d02c60d5420f82db0a5e3fc433483a71ece15e4326833f146611fc2108f1c874f0c3420f816306da0cfc78e416386aa107c16d852f061a3fc4334864d074e3b1c0bb851302c62c32289c5791dba0964326879d0e8e1c842f143a786da3cfc172864d074d107e16d852f061a3fc433482df161e3f9c20f82df163e15e43268513148215e43268f5308433ebc2108f908a273b1c76e842182ee09644c4879d0e8a1d1c28988c70bc5107e18682df06da107c7a98a40883f0c3416f836d15160b941998e6f11c50c361aa830d05b6107c46c833f0a5e19a42108fb10a8510867d8842091b30d5418682db083e14bc1b68421067e150e2738ac1074a0cd429d89f688430cfc797430d85b60d5420f852f0c9a0b7c7e2830d139e27ac3d18daf01e621d407e8f9c861b236416f82db0a5e3f141aa841f0c9a150c3d18daf061a10847bb88b6861b292c079832f11e203f454b43078ea61bf41c08307061a1b722a1c2df0a5e107c3348fb10a85236616f82db06aa107c1b688d91f3a273a46cc36d05be0b6c2978355083e150c4d5836d11b126ae7818a4a91b3108429d8f631435150e7a88a36883f150c20f472d88fe20422a1c4e705ca150c316872d1add107e20f8edd04b23b1c0bb82df0a5e3f14334864d11b22c5c0b1c47f0f3e1a343a2816291b319a4326879d0e8e2854390c5f30d1518863108756883f0b7c20f82e51f8e107c16f836d0666275a211c5570d11107e16f836d0a5e107c54b8a85084214ec530441f85ca193420f83331f090d5616d82df06aa108c46c86691f621c8246cc36d0e430cd47ab89f888470d5416d866908461c82463c53f1de51c861728335068e39bc446435585b614bc57082df15ea2b8c1aa8a27065e29c47d983f70a762b121aac66906aa108e1b68fb086ab29c41728e6f06a90b6e211872105be3be416d833f1efe0b7c21187211df23c7416dc2df163e2c0c52082db1efe2a2a16dc47d0af219e432682da8e43231c19f84230e42231c7bf89fb11b228d4486c4e71ba1236619f81851f5e139c7228679030a3ebc4fd8dd0918f1c84211852f05be231c7bf864d1ea211fc197853b1f85231e4e78a371496108445bc53b14352026326867910111c8616f84230e423dfc79847218c9a2b7c57a8a270cf21c840bb818514522b8a390cfaf1ea9143633a8d6d0551108e4d5842305ca0b7c286853b116e39bc7f882e50c9a3f343a08720916f2c7c58789ef08422b42390c72108fe24323a0c4eb09ba231a390c33514f9143621182e51cde0b7c57683471171108e4d582e505be14ec2868e6f05ca3f3421184e70e4205dc19a88b70e8229e44478a6f14b122de1a38890884719347e288b7084613a40ed8e35159629bc5844423916623c446784db084522de57d88d9100e2b3a286c9ab05ca19347378ae105be3f3445b872102ee0cd428648b791862b7c57181db104a38d2286ca6514c622dc5364355866a0ccc46143399ca63b0a16fc339001e0d5428682df150d14361aa8339001e14346dc833311b514361978a3886ab0ce41aa850d147a0b7c783450d86720d546dc88df05be0ccc54444218cf210821aac7eb06a9107e3968f46874f3d2417e43558a5e19e4326833905be14340bb853b0a720d541d3879d065e107a1aac52f0a1a060446983551405107e519841f142d261e27f8d8891a73ba44c3855a85b70b6c3d1450d8a720b7c330852f0af219e4326833911a60b64172853b0a1a1e1c3d1875d1f3227fc10889e913aa279c23f82da93ff3b0c54a450d946627fc5158a1f08fe143254ac32f14b90b6e16d865f0ed510861fb84209507115473e4a6f89d2108a52dc20705f928a66ba8d9e942b15e42f149fd9d2a3e7a4f1c20d10a10ce629d833893bf2d0c6c649d39aea3fe24e2c5091b1126fe2bd865d0bea262e11785ac930f36b42268ee8916f22dc6cf498587a60e72477c55707b2133a462c4470ab522de3a2898888c311846f348ad804e1252454cd750a2521ce1b78dad056e3b72434c1771b3d20267b687a28e5b081c6c8442387ee0e94759872d0e6605dc3b48e3106bd0ce6330880908460ce429c852f116d108e19c8873001e19842114807874a3f82211c7eb0cee14bc26c8423135e0d0c46a4423900e22a47c6847d118a0cf4514433985be21cc00783390845143632f86dc88471fac33085db0cee14e426c8a150846)))) (q (q (ReplayFast.packedGroup 6 0xfea77ec04302413a9620a8efc830f061c76340938126001c5f8c00b0795247e1af81c906b1243e0f085729097212c48f80f9121d23ee5f881db03aa23ea5f8c85d03b2210a222cbf1088a3a927d6c1d90f193e6e2418f9a9f5307b40ba4fa585c20d8c3f748198cfa19e440c47d1867e1f427d1c09f012a07b27d0c4550ad93e7623e84dd09392ece12e807300da01c4037807717b22ecc1fb817d1031205633d867d10292e2e036807105312e0633988888dcb097478c45e3850609742f186e48d2b1b846ae417b80da01c414b417982f205ec34a47fb8fd20cec3fd41dd9702177c5c541998332077272fc07100de397a2c4c6670b113e6603880730d853bfe1e38efe9d73099c75c8f958532031c0424f8789b236223d2c5510f493e16325804c9eff36446db80411ec13ade74d8eb70bd92ba61d28bfe93db27b45134a39867e2ba24f6c3a5143527364a98a39041a2732105cfa513da082c4da46a98d521652359c0bb0d653dde2ab8e1a95cf2b9c27688bc9edb139c27588dc9ecf139c27588e0948b0cec5224f638b0a17b27b0c26704da089a4c5c65d13153d762c28f578c0a17b27a8c1d10ab5208e15f882299ff172c67f83150c9133fe15c8cfe9e9f3d3c7a844118732147c2084f5583c600a27a9ce5d1c9d3d462e988e29e9f0d1442e4f4980760222566cacd00513d1e33485590d1911362268447016909f60e5827c985306d40d781b918510126024804b009e2daa79fc4831e6f19c409b84d29b37195c2a08d9a8cc7120433145258a4a0d7a2fcc5850bf129a631f8a68800710f40014f318c1e11343464b6f856e09da0abc14902aa055c5b74da9840609ba607c4471b512d6e10186de836706cc6074389871210d41e6434f85c20d3a0a0c1cf028111160a881d317e22d6a1eec06900ce2eca159c433087a2f820fec1fd056608ea0e3c7cf0072026c6ed40e781ce071a08cc03702310e4e222839307b93cbe75b8e990b453cae06f813e85770aec1204f1d839a05024fbc335067e27da789c66d07b6172a783c13702e53c1608883029e0715042b44efd885a117277ccac10052040417f4bdf85c62f7c5e04e9d8c9a3a74317862d1e893bce0888501095d37b608a8dc4996b111c2044a658c8e1904268482f905e21bc273886a90eb27944f784e910e920be27684eb13c120a62828a64904715e43ae87691046165a3f0c0c11bd91e0e0248782847f07fc11f47cf83ea08ea3d7c43b1bf91cc621784b71bf909ce03882b3015d0816139826f040a17aa258ccb5195e12e460e42318afe17b20f8c7cf1de620bc25881f1046119462fd85ec89633bcc3e782310fc212c419f832f1052203c3d7881b0cfa1cc433e865100a6014407880fb02da1f2c0e987fd0a8214bc41947318ca21cc2779c9c504611f3e11887cf068a27143fc41f18a02014c02881730a7207c2761c3611ff53aae2c28e369d2b1c4c6c9812a905f0cfc4174e8982fa367a73ec12102e120e602a805305c61fd633583288fc31fd43f04823942a081c12c8294900b1e3c37d8eac8feb0d1419d833110721fd47558804896312c4411882909b620e273bcdc504510da62218368886f14fc21b462b8bd218aa283c6650a0d394e0138e88967319e459c4e458c9a1ff235bc04b0d6d001e02580069c8712641d74e318c9a1d4a601c64d180522663308689057a3ba21aec35d119238c23a1c6670c1a1a2a1aec8991c86198428340ed8d160adc3a1835d01da0632721ca971c770d144b74e3588e21892300c6011c7538c61a38a969c3b07642b44acd957e2b32366c131065104be74084b90d9a1b040974e118ce2134a703c6450c7a0c9a2e3c5c70c9137be17781929bcf0fdc78c4a59891a0e72503c671140d2226444833f14b137667b08a1a9a6b3e2c51b4cdd84462f7e0fa82da97b70b8c73b428384ba0a0a57ec40d1b762bf22fcc5f90bd92f3e3368f1285030cc44eb427f80e634d213ec1d106b509ee13d8cf517be09fc66f427b84fa09ec1408bda84fb2f3c13e8cdc9803122c6004dbb815a36ea6e5c2ad04dd071e0e3813c9b8f02a46ec4dbb813a0b326dcc1f7038104ee0e380e7027534d61c68028886f10dc69a4d8d856a09da6bac399081103ae02981cd01d63cd40a14d6f8c8e0bfa6b6c329064a073409e4d6b8c9e35aa413cb4b159a209a6adc9c30676291a65dc6511df92f0609b82db1cb21b3e15c823c854b036c70386cf05492d2e1718c00962b2a1419889b2961b21a47ca8ae295fb3d7420645e38e8e178a579ca3115d30cec4d44ae1867e3cda56ec32901d61922567ca1304ba292a566c6711e252b2e19f89328bfb17c42fe826e958704140144ac185ce0ba40144abf85da0bbc0144a95857608f2547c33f1f412a2619f8345129129fe3c2830105ce00a253cc671091e0bbc3244a6f826e0c8a536c109060529a6323832494cb07942b94889911232ec7f24a5999760d14428489d913a0cc41998864913b22741a1897290a70d1c19a834510a528a64cf833b144d251e7e48947066621420f1c0e301ca19220efc1e303bd280e5a58e68940327e47e08f4e93ff2934163895c93f7099c7c849f9867e3faa4f5c4d31c221332444ccbb111127a6108820f128911a623484771cf527762bc85e0934311f44d049ab86d639ea4c4c36d1665141e283867691e3) (q (ReplayFast.packedGroup 6 0xdc7aa46b188661ac281dc96912e6139c4b144a1874a12847b845e1890205f42f05039889a156a507c67b0cfa283a7fcc17d1eed3dce326900c9c7f19347b946f388fe05f433e89d31c7e15843c640e389f604dc0b786f30046123c0718d5d1781387627384fc8e933fe43a48e1ca06f15ec4c55035877617a2818c363069d40261ed8b349cfb009400c8120803719c480440118022006c0288e7c8de704dc0b78f07006e04821a7c17d08fe1bcc1a7500989a63ffe7f282b91431375e0508abf1bad3f0e6448613194d3ec62a487aa9baf19c46eb886a9f0f0d1c43e4f7786c60d3a7afc1d90ff93c2e19f8f0a9ea72c842748af69e7f3ce45264a45948a2702443c88710c60cf44ad488786760d0c44348e1867e3d7a426c8e103b22132764cb2103b224c24aac33b130122064408955067a217a440c3430676220275dc5fb0f49395e32086470405112e2ab844a9ca7040c0878028833306bc0cc4d5d8cda3572716c43b1d7538a605f8fc28297052c7d840c3817e030a3f0c4330fc136fe280903095cf11cc5734bef885e37f218dc31b20111a5e14786968233057c08c4b3589e63cfa3d7c4b30f5d09ce02a827295bb13c472b41a983523ffa525c6691eed0f7603283dc9493008472940ed86de03b21a5c64f0695179633d85e494870bbc56e42a5836e0a9251ec853113928be0628e28918b148c4624a23808236fa0ccc0b303311b6e0e580e1034e1b6a50cc63f1d91090615c8240940b19f43cd4959874a139c7a949119fde243227cc4f91dbd22161b085f31c5913e627c8a19149628f444284550bb62922442c885144613e450c8f870bb61764524895914860b1c7c78bee910b292c51e84f91432176c5248455110a17644ac8a43058e193473448858a5628d227cc53b138a22145028a4b03d6221451e891103b23e1c27c84ff145e288c08e847d01ee2cd456d50338dc20d3a70dc6551ba1154e2a98e1aa063043c1e084ae9497408c52587c720461984525502f8c9e38fa816cf1f06b53c863358faf05d60db479048a982fa22a256dc64f15b540ae07b8796940b0ccc33b8665140940a62bb898aa04f17cc0d6502589ee133a811c6731dbd26de4db8345163d408677c810d1b8915562aa83ca9acf02bc2a9860707950a2603b8d670511407e30280b4a03b19ac6b641ef81a207ba0ffc32706520ae40ff44898c8e121c2448d7b0bd2129c18045e187ee1c842f0501b82fa0d3a413c2e3104d2f7e5ef8e169f030cec4a24dcd8aa23e0266ec1371b9a37bc55f8cdc8e2f19f417087168adf15442b750198ef21d9c4c550179b8a385c0868df4a02b1384286501389b63f82743c4c501cd3a0e1f680d69787199c2a6860b0d1121164228bc302723a1a5ccc4391d052e5e5cc8417172d31463ff8c50a023005c011811a917b0ae4704484b8226041428940f5909603d407b80fb110503d645e80f51441403e0628086a01b19f43a9500b8cce1a323d4c7a90d1940260e682b906ed401e22084089d5f01742178eaea00b070c0f6809b06ed400e12e8fdaa0031e8c31985949e6b039479a441f85c62f6c20f4e419c7a08742d1478d9c821e327b2c0e10319332601d8f649793332420c8bc89fff0314042c03b0109399e12c82969c4b0874256c4ad1cce0c026f9c493092235ea6aec4fb1be511262fd8e24884b17c414c844908491bc61b18d5d0de20e020e0c02704de070415b88fc9ffb10047064ffb804600541134ff783a22cca7f8c26705313fae22a861496c3044c5b04fe78bf61a2a7b6cac10601396617182fd1cb2086c09c80289dcf18c43168e3e8dc71b8c1544def808200e40b84bfd85c60b6a5b0c21b1f992b9e0f38e2295b703dc71f48cf93ea27bc22a89da904b209446784eb09da2b6a471cf6d15cd233e4128b03104a13a456f48c391862ff40a98b6c9187051c0a68b608e831d0447188c309b6233a462c1cb118922e61758dee8e833b9c3a088b89dcf139c77348a5914a22ac27388b29fcb18fc323832682b302a411e415782ae0562256c3b9078e12b453f4fe385d2041472d4fe188fa0e9424d4fd984ce17c27e7c21b022e0c024e9c67b0c9e274a7e3c6450c7a0c922f1c5f50af6178a563c0bd1f8d143e2878ac69d070e1c7414fcd85ca0c027e4c02f00b91b6e28d818c855b0ab416a42d1855a0b42353c6db0d4d07fe0ff823c9f8f0a8c35a4fc3885e06c40a584b71f8600240494fc3829606c47e0c4b7000d1e9e21787a68bd315fc2d145c78bd22dba2e1c5c30b8d179e34185e70c910f2e344863d0bd5001e00383ca9f7f12dc0494203840609da7ddc6c50dee0f427dbcd9502593aee25c83d085a30a2c1684ea9839a050a0a7c4b7029e04b2358c6130d61158e21885629cf30e4473c41cf839e04f25bbc36d1dd902ee0e18eba80bb02ec02e4411888e10423bdc133064d16de2db877a95cb02bc3008e1b08861892558c6791561272e17e8dc5120b010408d48e5868e2392481c4eb09da2b920acc15916ee0534613415982b23aa243ac91f032120be417887490d72afc72c48458ce2134207cc84510d6241407c890290d703d407b89ca908b21ac42280fb10cd2ac633d867d15611a7e34f84bc9d7f3afc5914fb389b628a27d8c1b1096e04b2061c42f01853a962a68e1a8e4b01141e443fb882a3a942ef87250e32) (ReplayFast.packedGroup 6 0x10f409584b71a523404324838508220f346a1870f0a1f1c645cc412b9f7604aa1e7cd3b1a9a34ac6508c29096e0f3c06e8e94869307d476586cf0be6346a11dc6650475095e025843d096e37f45638cc0838f32c41bd8d02836732140d98c66825f1bdc3d740b1866a24d2031c1c70072376c04d8e930cde033c058809d012a0c1402c80631b46365c1f88167006204941f581f500a20f942e985cf0b6a16ec08f8df504520bec193849319fe00dc6b08399070629240ca85350b7616d42d2855b061610a414b85eb1dda0d241ab8c290a1e04bc03586e304ae353c3658d388dc734bc69186cb8546013a097cd331a9204bc64e42578096105436583891a7e0a8c12b46cb8e1e1c4436587271d021f84653450f9a12341468a8d0f1a22322420a850e8daf012c6838be11a6233141518439036232fa02cc1f500b23b2c2b2c6cf152a346a08fc67109a6047c3238310829f36540a7450d85820b1c4fa44ef8c9a193c577449180d201940358bd8816f02dc05f8bca875f0e140274311940e2b32185c8250e8108b68278cb680b307d401c85cf0452381402c82e3038d016601c85cf1c0a191c0fa82290b7600c409283eb040e08b42e983f10ba239dc0fe8f631aba3bcc02c416f82de12dc59084b51a1634ec3098d4082df012c12b84b91a9a32946a9816f1a29095e69c8c951a7e34240b7c0670d610166092816f03a60b6402c86f904ae0c2c186c3af066a0cc44d4430b861612444b98a9715320b1c15486ff07010c2e3268311066a0cc44e3899f0cf215e418682a884af0c2c1d78379092225cc54b86e304ad124632b82a5068a1374286896e875f25941a28a7a854b0d144b140e9896e2fba027c04f087a378a03ec66f064100c60188ecb0cd601f205ace53095d01f605a807d03ea00c411e8a950d9e3a6c765882d07e20f941f783eb007208ec1908223045216742eb83af0aba02b405480a1060a01447ff801b064e156c55f852b0a5a0e744628297006a065424880e906f230d460682a5183a059c5fa43af83ea00c43678a950d210c8617183268477176419382e3045102d60fa8031152a1b3c05a8eca80fb07d40188a950d9e3b2c03e80b586421a2a03ec07d00623b2c01c81f5016a39dc2eb8a951d3608c42c886cf047a20b41f883e507de05141f58fff095e413411d8c3b18822fd461c8c4300660e1424c83af0e0a1c2c386873b0f4e13bc1a2899d0bea266a11dc0c104761c24393904706f2313211dc37917ee311c6258c4500660e1472140b583ea00c4367882d00fa059c0af80b501d30dec1bf8c36816b30741bc8c1e806308ec07481f50072173c114807d0b7a39dc0888167047237d42dd85b50ba617441f883e507de0fac0288031016a01b4148828f20421ffc7b186af0ac91ab632b90148acb1ab436b8c3f183a31042b289b68daf0dfc6128c27209230aa356c6ad0dae1ca41bf8c2a8e53177c62e904918b51b5e1bf8c1a8d5b30d462185df187902d60fa803900fa173c114823b00a202d422dc0730d5e408205ac23b01d207d401c85cf045216f41718327047237d42dd85d1016a0db4066807b9dda0a5a018c2e3064e1cdc0308e2303a2192429080cd04f205ec018407980da0a5a018c55d0e6e16940a28051204202bc1c186af085614cc01a80cb00f630946308c3f18ae314c60a8baf009e00c403c407b80f602dc05f8ba480f71ab422d87270e521c4436b83cd0332313c5d5807b18a908ee0fa823b1ba61d0a249c6490287124c0a147ff9aba12347924491989230dc62590491899050e248802881d307d401c85cf045237d42dd85b50ba601f42de83f107ca0fac028815f1cee36dc70281fd0f2208ec000864701d22b047b180a9015a050c52c84cd0a7e0a5c3ff853b0a3210323ffc3f51b6e081c01a852d15621be432688710f461e743ad873d0b2e18dc2888a81135e0cdc58b46f98df22a441a2896a8df30cd419889c086332a641b18abc81e703cc1988345122d03ce47c8335120101f601c81f5038e376c04a809b1d2619bc03e83190b9e16d4702904101e600da03ec0391bb6026c74985d300f91abe1cc8bda81971ffc62886f9175901f601c8ddb01363a4c2dd83e5038e00e46ed809b1d26169406780b11b46365c06583eb03ea01442e78df5045209e41718dc520860e0c0798bdb1492121c1cc81950a760fc429a86af00fa1ffc62886f98836316a03ec07d0df2317c21686ac8df3209445246af974a0dfc5d346ad8d5a1abc38886f9079a116c62c85651845410e0e380391bb6026c749866f012a07d42da8036985304940d88c29037a31ca663c37f198d2f768218128833334246578c8517ba15940cc505389ba139c4d1505195320cc44e4442d885e10cc2168d36a09f38a46864e0583ea3812826cc3f06f23122825c9c9058a2512824c6131641411e219861308bd411621e8fbaa08712dc7dd504182be037c031813ca07f129c6c1503d9d8a3bf42d14c6989ba386a60bc0ab081130260f380d696432c045908b0b09b62bda2c6c67d1c3506de2c682650bd906ce7148c88835f06bc0da81b1037631a20d7c1b3035e06dc60f41b3836630225b3cb67185606bc60b4b67836a06c463a4b5f829a051c5af498d97ee054c5b348ff931a01dc47f4bef97de389e7138dfe8f27019c3c94f558bba0f8c6c4403780a2))) (q (ReplayFast.packedGroup 6 0xb44640404b8f4e0e246934037a08a04b2005c3050b4a024404781f519fe143c02582a7054600dc1688d071a22002c643404b9946353c0058d3c806f340463f8cf9001703745ee400980c6001c14e8e930f9e07d401c85cf0452014422d400783ea001c36785d11be2002c031805903ea00e400386cf0b9e08a408481111bea16ec2da85d10ba616946e98305062a0c741f78167001214fc71183e50062049476881bd028a0fc41f5805119fe00dc28780790efa0e0c0258035082605bc09686bf0d8a1c6437b8e2d00d634c41c38d21173233e2025c1f50b9e08a408885bb0b6a17442e985a5060a14fc71181251da206f40a2849100960d2403581b5009e115c59080b6809710dc2e78df504f216940de814500960e1c1e7841101ba12e4095400b80b207d401c80070d9e173c6fa85bb0b6a17446e98315063a0ae4004853f07ca0fbc031806100a21a5c168803700f6113c4d54007806204940fa8039000e3a6c0fe85cf00fa08a2003c0090a7e001c2de85bb0d21001e03183e5006200240de83ef00b205141f8816707d607d401c8051105a3b2c11e8a95060a02840548065001610c403584b9000e04b406080bf0d8a32cc0978cac80d701ac060843880d710c40de804b06fa32640d98c6b18fa184c0348562801705141e881c700160dfc662400b887e06f425c8007025a022c05e86c50d82333437b825680130f941f7805900c605141f88167006204941f5803903ea04a4209814b001620b47658e9b047a1b3c11d806b0012071c05e83791971019603281a502120a5c111400980de02cc049800906fe3442049c37b1a31002621e84b7000f024c0048006816733346608cc5087a0e147e0406f836206ec65c406b824a3ffc05480a102ce01ac0d881bb035e0dac65e80e10a46064a035c30502ce01ac06080bf196632bc656814f0e6101ae2198167024a006c7ff80ad0152028418285f3028a00e41be836b00d60424085822304521c7c2eb840d052e06940d9861300de14a4590406f86fe31c2035c14508660c141be8125009600e4028803500ca0f740d987030d6e184c39180d908be1574035855b0cd614ac1908ec480d731cc65280c3192d01960708193024600a42958edd1cf9002e02c8063007207d402885bd0b9e16d4114810102120bec324800b00de143c24981fd1ba60d640c8400b8252104c0a585f300720fac018805902ce0fc4031814507de0f942d285bd0b6a07d42e7822902120bec01a80b3086609cc0d882b3017e37d4005830503fa1e441af807a8017012c1be80650d721adc37b800b079a324420b8bb680cb01940358bb886fb019c6f042b380b207d401c85cf04520bec2da85bd006d09ce1398bc7006f01cc3248399006d09ce20b8415178902ce20980b31982333c324822d179102ce0d880b317c20acc5f48be7096e04ac32480dd0a422eea059c1b100ca02cc1398d291a4210f47df427380ca104c20c83af1a7634c4324822d8a3e111c6ba414b8252104c1f283ef00c605141f8805902ce00c41f5803903ea052c2de85cf0b6a16ec114810905f600d41168d511a9e34f46688d2d17d6192425b81b1070a02cc20c80071a8e10ac28f8d74845b08b41398e291a5e106c5f642739a4a106c5f1422d9986106c5e6414b87ca0fbc02c806307e2059c018812507d607d44168ecb1d3608f43678a95014202a47ff814b07a104a61f283ef00b2018c1f8816700620fac0fa803900a204a4139837d045a0e1c3678a9507a334741bd8cd0870f05140fa85cf0b7608a46a78d3d19a2344c696845b096e06c405e83851a8e10d4003437d9bf2374c76585bd0d1508b6094827307ca016403183f102ce00c409283eb007207d402883491d3608f43678a95014202a47ff814b845a052c68f837d19a5052e182814506d6052c07081930a4633547148d40832722e41ac81928297030409281af070e052c2178cc68297012c35b86b501ba1b0464c814b18e90e1e034806719050dae0928e07073a19ac01b4349860a051409281f50b4a16f42e785b50b7608a408482fb0c92116c287842d16ce08b406083491a9634dc7148cca845b08b468b434980d6012c35c86b70dee03741c48c9880f717ac03d42739d320abc2e880cc82530f9402c806307e2059c01883eb007207d402883490b7a173c2e885b5045204a41b58df105f617cc0fa81b51ba61a2a0dac433021216940a283050c92116c2878273036a0f441c487a7096e349a0dac1b51922322c1c383fa8a1f01bc6b284931ec90fee21981b318fa3244645861301820fea0dac4330096019c0da80dd0d621adc21cc0bf195d0dae0fa80390b9e08a403185b50be600c4092805103fa01f422d85eb16ed09ce38987111b261c9c6ea87e1036504a602c81f500720d242e7822905f6018c08481011bea09e42da85d10b7a16942f983e507de01840a283f102ce00c409283eb00a204a403882d103fa1a5c01b830500fa116c2f583831d223bb41b58273085610441e687131b26375464f814b18dd104636b8d20879f32346438bbb197e326a094c5a50be607d47b1812900de124c43a818c82530f3c20881b50251104664f8c7f1926323425b843d0c920f44208870f0a1e326a094c04b00ce03743378cf91a42331432484111a6210e45cc871b0e3a1b0435c8129017a0c143c88d068cdf) (q (ReplayFast.packedGroup 6 0xd1c42b46cd8afe29e2365ce9b152a17b2362c13903fd1b062c1823d1f8d1afe11e8a950e3d1aee7b582968d730ab42c0838288c711bc23180ae8d6f027405581ec8d6b19ac1ba854f0d191ac607d902e8d57236c27388ba8cdf0cfc51646138cfa1ff4761879a8c03009c00c8226840b08142f745c9853e192223ac37506e6119e2338475015d16f604084288ac726442708994826704cc191455d86e602ba18ec0190639039e171832d01ce3b1a2aac1170aa9096e175825a8aaf17242674555820e00a22a1c47d15b5149e17786cc8a470db46e44521948635b228fc17d035d145e1718dc5091b0acc17e4405891a1012289c0e1023513ae275902a84a30b945b08e4903060942287c4070bd50d4612e83508a07150463642799eb60db46e182791d0e3b1a1fcc64d07f104a62fd81291fcd12de2ad87a8818317ec2248fe71bf6190431e80c106b512b62a0848118d9124e12e876e88ef05f4240847686a30fdc240817d06a2145a248cc651fee40e2244c39f01e2395223bc72105a504a609480be88d33cc434544658eae1d1c50a44618906101222fc6670816192222ec09b1b09116e04e80ab03d1115e2ab80ae80af015c5ac841508362d5a0c2c2eb06da06040c288d2831b0dcc3a140c7852a0a6406382d4823f06347b28ffb1f99021e0638086801b003408f443f801a124a0a1c00d02850c4600683108873003422d40b5801a02d221bc00d0ffd10d60068a22886700346eb4431801a1222217c00d19b910b60068e24885700347b6441f801a37ca20cc00d1c81105e0068e588823003479a440b801a144a202c00d0a851006006884a87f7003442243dd801a12b21e8c00d083d0f3e0068e78879b003443543af801a2b921d5c00d1c790e9e0068f14873300347ef4389801a3be21c3c00d0c01077e00681de84ff003413f4383801a209a1bec00d15810dee0068a7e86d7003455f4349801a1182179c00d05e50cbe0068bb4864300346f4431d801a292218ac00d1cf50c160068e8e85a300346ef42b9801a38aa159c00d0ef90ab60068d7a854f00346be40af801a02ba151c00d08c900a60068028853f00346b0429d8bf638dc13386450c7a38341af88c50d110a0e00685491c261e2c27b83710c0211dc1414291801a0b943348a4b0a92384c27b88d906e211a473d828383ce15ca13cc2e50cc23ee2139c36d04b73ebc073832684af0bac1b68e4c84a3037471b423b83b21d2c781422388fa1374408420b840e21c20f8c2c10505030e00685fb100210047fe80c303e215541308ddf1b62359a0f8c5fb08023ff404b82050c7a071e15a8fe6837b102c29340c3801a02b404e80ab018506ee16c8300836b0e9472e874b0eee3b643ba8fea833b0e944ac862f0c6206742ca41b39f1e393a0d7c5410e9106661b08fe68327190432282e71fce1b7c328417f84ee2dbc15a868a80130024154416f82fa40ca0a7c6e90eba35542cb82590aea17b20a5c69d1046185a097cecf041a0b04004c0090ec104b61708b38825700347528e331e5904a615a8205007e2d6a05fce0d017e1942091c47d1ef1042e01188ac807f18fc6ba822d1c1d00f6044803f007a17a2074c64901bb00346a240d98c0a3aaa061c4051acd030646285ea80b318cc1638059131502fe2c58cb4817b181463140b78a2a3faa059c55109a1024e33d8d76812300340898ac2811f0344156408d81be04f202bcb9716a901561c283aa80a718b431a879680a311f4817401184aa0232006c00d066a0d143e9808f00aa014c50c80570022141441c81f08023023c02980551432015c006833f0c9601447ee817301e2074c3358e65065207c417581e50fe21f1433e85290f1a1fca006c08f001a01540298051012236ac3fc832f101e286402b81f10a0a00447ee81730a7203c43fa87cb03a60bac40d85290cfa1e34419405780ae014c27d8e10812300343f383311072203a047c00d011e02441a3833d10721fe2048c00d011e1f0419f88390f650046029805102e60794008408f811e0cd41a387b4811f203c19987c0801b00346c4408d84922e1a045c24916f501f67b08edc801b140c006407b84a22e2203cc64d1e3501be2408a7a80d717ac2f882b71b51019615a8e5680c73a6c76a405984b6185a025c66b0095013e1ba8f468097003c01cc36d1fcd00de1d389e709ba278201ac4f7121d00c610589cc80171aec0bf40098dd60a0a003c03903ea01441f58031024a01641f88063028a01841f783e5000e0a7404780911d261f3c2d285bd0b9e17442da85bb060a37d4114810905f601f40058065001201b4148828f006a1df420983830d5e00dc02584b71f6e0f32025c04b1a1a0a9c679404b853e0a8c67e40378122023401b804b1a120a7c67d40378e261c446c987271baa3f0c22e400980a200e40fa805900c60f94003829d1d261f3c2de85b50b76173c114810905f600c4092807d00ca0fc40a2806107de17440058df504f20c142d28091011e059c1f58009006e013c69f8d2f17da389c025404f809e03746ea8bdd0d7e34945f186ab1bfd013e64c8c8f01d22efa01bc091011e0a9c151804f00d601bc25b803680df32141688c7c80d703746ea8bdd0d7e1b0435586d503320b445eb8dff19ed013e0278dd50d8a1b0437b86d5009606641688cfa80cb143c67f404f9912) (ReplayFast.packedGroup 6 0x18f41ce490f83ce05ca13ec27d121d249e203839c92332bb457b84551589234e7ca8294900f3ddc571817d124117f631e85fc89872bd456b8807161106f626181bc84ff17a413f806a80870bfc32286410c8e234c021806a9177193432788ba846731c46558c27046632ca479c1971c890df62bb891483830b941be81c111e524563268f448bfb17f42f547a182761e841ad4911855239d4594490b9f2e40ba466c8df0bca2332211c6690c0e108a1a7c34f15dd241633d867d156523ce32287d906f91f9633d867d155917864908ae3154e2b142f08ade8fb30ffc2f8441b88362b5a3c6cf5311e5106e57a8b2908362c92394c4e509da2b2207ec7d90fc61f9407e87da8e471ca410a821b0e450926326878c83bb09240ee49039206094c1268cd891cf239c26b490396fa09145c348e782c2133246cc7e1138d10165e784050051010e0218073071a1e4246ac0a11d251e461be879091a735bc2574233854208ca462c64f0511090e2f685ef00e6037203dc07b04862dfc1258cde80f733a403d8cda908b10a429e45df808207e432484350b02089a124c249049a177a0eec1dd04aa2112460c8c1049209345c948c19712095467448bf917e0c3c1848c4a917f30cc67648af8e3e37422cdc8bf11ce23542cd88ae9173009400c811a915b193c54148a584aa094c1268cd68bbf2e3c5ca85df171921166708b3b19c907760ee8b848087010c02283028fc3263c1fb89b28fa7258c09389908f3309744f2434f92562adc548834f162118767fa861c8c4f0bf417f80411b15128674b821d0fc20c0a216d0191fd5106e2bb84a0882b0eac1b58c0485bf189c6e842a5882a106c5f240eb866a38ec3e989f9085a0b7c1528853114613dc70985490a5203ac1538e5f0f311f4e29a82a48c6f3b943c342df8c6e0b7c4298871040e0a942168d910fa60bf2216c8a5085a19e433987d59ba20d142cac35509ba0c3216fc42d0ce63da415282df0a6627da16fcf6f05bd10b629882a5866a0a942ca84e70e390a96216833505491c761a28968885b14dc21645e58cae13846e8442d866a10b42ca8673068a40ea2cac5950cf237441a286550b9e1c72216c595066a214c4fc842d0a7236d43ea852b108a245452e89d514fa294c1fb817d04ba1792422c11109c22b7442247d5866a214c2ca89f9022219e46e88345114a13cc72a83b9078e0bfc3ea837c914b195c422c67306190dfe541837f1cd1196632c8dd08fe725a44b0819d12c516562ca86378ce61be22cac9f9066a16541a286790ce621c4103830301e240ec19a8dd10c4e258a2cac85313f219cc782820b0df114463c7872f0eb21fca27ec2d5052d02ce24586690165127e28083bf0b46190c257442b8b2a18dc24f429189ce15b209ac4dd036503fe5cf821d01fe04340808419076e211207fc21d060203fc3228fec81ff08745cf83010856191478040eb8cd2134409a8f1f0f520b944fe40db89ee152406d8471121d036e334854905221ea2019c0eb099d002e23f84fd1d663fcc1fb85110066036c0dc800b01fd10b6088842c8f9715f43e540658c822dbc032868a8f6b1ed450e84e1143d228e10e8b9f1d2e0bf41da83c306f921d616c8a5a85e30bc4131886b86be247c7b2484b973e08747f18e5b0c8a0b9c19785a28fff08741df87fe908f010475e484586fa0bf241cc57d1f3517162e284d6901f0754407483384320bf214cc2991e760a6a416ca9b08aa2a8a413c3b906f920966e981fd1db9208e6d28f42903736443d448118bea3faa2acccc90c49115e2ac84568fcf3df43f3480f83b6249a3ffc7850832168c3228fce84a3397c128419d89ce06722a5c4e11b3500d62a58034871f0e3c81f444b8cd2112a277c67909f10d4e32584ee80cb0d4c032417980ce05e23fcc67d11511fd62738910884b10942f647f38c9a40023c6c67d0f19189e3138ee685570b8c4e540ed815203b2001c2ab00051fc61718bc088633e64218442d973e10b220ccb9f08310e667e983988fcf211c48547e18086380a3e9c4f71c2615247d881cd14c91f3e1c883c980860f222e4c6670b9119b633683db090613c44f545c98816172218ac37106de0c523bdc37104fa402a275c67d0c5a18d433c8919154a13ac451472d866a1dea2c3c5870e591f2e333843e8f8b0ba419747c192a6139c4a6477b8f821dec53347c189ce138453147b589ce137451547b39c2638e43c547af82ea037c0b9479b89e239523bac2e50ee91e462aa82fe8efb0734346477b89ba29ca3bac2d10516247a3b7c21b021a3f32246c2e5091a36da3a4c33512bd1d0e33e867912fd1d061e9844e8cb318c432c865514d6297c7c98a8c8e3f195438f473b94762882355c9030d551cc617f83c187820ecc1be434b874a0d2a394c2fd0606044c1be472783a20734267472386fa024417f472185fa0bfc7fd890489270b84249471f8cae196453b471d866a25b235dc6bb052903260648f6a8e3718d424d435185c20d4238cc0411b6d1c4e1ba877a8e2308c4361870f8c0e1022375ce9b0dd5039e335836d1f223a6c073470b83c6046a384c64503fd1c1609b90248e070dcc3018d1a8dff3d9c57584ed11811bde0708d988d8318f4322864303fe037c09e80a9039a1b02375c23d055e0a52371c09b015a11e22b1d0530ac51b5e19f8f868dab))))) (q (q (q (ReplayFast.packedGroup 6 0x17d430b87770ef21db43b39003137e295a142c69d050a185c12e85f515710a163748769050a3f6c450498b93160cc44eb8a9314ae04bc54b4aff81d608ec5604afb93022be61988a568a3f147c54245e393ae29c453082c111890c662f18abd15322bdc170864f0631178e163833113ae2a4c52b85e3152d08ee11d8aeb861a2a841988ae589b62a2a11dc0f3061a241455083311e1a2a2c11d8a8495472a8c0794add960e136c5784aa3859e2a8c186833109b629c231ac6751ba21e3c33e86350df6126c4bb48ab868a22ac56d88ae86a30d444a24abf957e272256dc563137626a426d899e95b327044d48981131e267c23e867d1f252b361988a8a958303ac3a18ac112892a8e4f78a8b163a2a8c56845038aee140a483c5fb08d618946dd8dc70ab637ec1588906944317ec4d7863d0ca217ac5108dfb088e32d42ad8027015209ba00cc533135e18f400c86511d7a0c02564cab315562ad4563c5411ebd22ae4d989bb1352150445543519366271c48089a912e626041a8898e923b0cc454b48ab9366267c480897320622602434c905124a2474491891b125a245c497886907ee196c45540879572295c5598a9f157608bc1fb807719ca021c5e94ac385022512560c9c7133e25cc4c0825d0c9e1a5255fc9c7138625144c0904b0bc52ab626d8922955310c42d08ef29217242c55d4aa3845e01dc5e84aa194e20cc44cf4a819e2e2c7a331c925125e198c49148df950227ba468c5f50af610b22f0c5e115e922ae2bd8492914301dc56a447788ee27ba394c8df05521d5c3a38729114221bc45582d311a11ca639484e513ce2aa41698af891bf2bfc27288de88ef2c0c55a8b0f163e24a423b8ad0950326ec58e8ab50586178a05bc0b71f4122be457867b0cfa25ea420c0eb1139196626c86588f0b2bb41d28ad08b8b199c3c585490b89061e1b8818688c3045c230466d8f0a19b2378c92b164e27c44208b1b156e2a440ec82c50de1296e5458d9f14f50c7e2c28605063e3ca41ca849492170d744978ff9162d201e4038aa68c3718147b180bd1fd2098452d45158ace145430d489f8cf619f444f47ef89163d0a18ccabd13ea0c643f78b2a9077241448547138cd61c4a410c90506a62adc5918aef152220845928f970cba0b846bf4835920a1e8c33f8a810f3d0d3e5888b05069e150458d482b8f9a20ac40e88350de620ea403c80714e126ae48287870cfe1d7437a89aa953b23942d14a9b925a2c1c5898e8916392a066d787450dea2a0454d8921124639cc4944a9b951a2a6c379817d1eee2a2a54dcafb1ce62c3a546cadf15c63a245764a81954e2aac7398ab494ff24c455e83191532406c58c49ab94ca29fc73a892a869f26ac1a74a7f94ca39d455b8a911ff22c4253ec47f012529e62fa8fbc838f08ac0e389ea913322643074a778cf2067a539cb5106f22d3a398cb251646210478c463385460fca278c4f109061cc425742498c660922021ce21008529ae55c892d160e2c4c5498ad506a227ca4f5c5fb13d63f9a533cb0715e22b548098b1c94cb2ae44968b131ff22a4a0b7c905156e24ac5488b11135605bc3ce49ab956e0d8c548498b964a2adc5488fa513e121064c58b2490432084548483f95a62c9455b892b15222c444f88351160920865928ab7173a27c22f0caf10af617823f6c50f00511f962f885eb0c123a2a0e7c66b064e073c34647c390821f3440e87ed10422ecc41a438d8e220e34361409d8132027425b46958d2a1e72124c67b0cfa18d43f28a9d13562a820eac7cd0f86207441f883503aa0922387c2430e1e17c2211c3a500f103b633480ed084602ba411c67f205e1bd44ca41c9891e208a0dec6690aa2122c3be87a90d1a135c0e481bc94bb29744754a6394ae2a444eb8a8505a62a5a2ccc5991d0a15dc594434b8aee11f41a54a5f96562b6454c8b0b13ea24c458c8351157906b62fa81ac94bb2bbc5828f9709be40ba52dc54f06ed296633e8679157508ae6b8822b0d1529263d481c30d19290e12e86f081571ecc709854901561eaa0d3c683034d28ee2bb89aa919f06b47de88ce8dbf09bc36f86090d1528b65ad862b0d15006600c863d0d02072c1e585ed1447288434741cb8032005c304860704de10242f8414182821a320c7c18f0392072c3464a218dbe0ad41bb8027182d06961728fcd1c9206947f84a158806181c2f54a079d7200ec7f849fd91a617c42f680190e1d27de34589eb9c121a22493c8271fa123961c88ea691c7191c320806b071a14a42048c0f01561ea2340c681196a17aa355cab10d5623946e846ab91c60df435548e58c5e195448a88e48a1f050c4934071848601c406e850f0051278628c86888bfb17ec2fe89af0c4a18f46e586508bfb26bc80385fc93ab0374014839b0bd617c4304826e939b04446e248cb9ba2195432b83471195272e7908faf03120aaa2d6c5770b5919664db865884eb09d47ae477d8aa219a4059877d0f5126de33d867d066a2942094c5fb0cd23aec09449af8bf604a60948688935b3e7c7b28271815209c448f49ab874a3b6c7b8499595ea27945538b9d14e1263603b8ed6808f020402340d381a637da413c3c7104d262e55b825d13e125664ac8a9e92ff0e5c05389ac92df2d7c4c641a7834e0d6a4acca6113b62e7456b479995ea1e64553463f8c7e) (q (ReplayFast.packedGroup 6 0x161430282750b960d3c1f283e306bb1cb4460434f95b60d2e18686571ba219f43a4427f808614a4333827f045603ac167818f069e0d44079828105860cc41ae8a5706962a121a8c9f5157a24c45958b1904ba05f41608c7a8323010c2e88190838315e41068914832314ac29881c10322296402183510b9e1bc4326879d0dc229fc29b847712b20b1c7d543518a6e0d421aac5cf00850d3e1678945138e2604480904b13660d2e12e817d18f5070602181910cce16147ab86df03ee0b9c0e08300832306440754233936a17944d241918086199c0c881c70bf1064602186050cce161413a85cb0696169416783e307ca14ac7ab86df03ee008c1738191060208cc6ac807a8467044479581eb11f6268c0ab8232869703ac13fc0bd0a9e18147f48377056a3d8a11dc5790af626f20ddcaf115ee17d42f0413f88fe2682021c23b037603ac13f813f008629c453d8a571516245c38b834b0a5a147a1a5c0eb14e229ec23e871714b2175c5308f931521010e0dd823b04fe04fc0758a59069614b455082d300860d3c1aa864f12362aac26d8ac88087010c0dd823b04fe04fc1a580ff81fe12821a5c0eb0bae0d2c5558abb156e2ad45538a9f08fa136c7c6413f81d604fc299852915422c3432782fb025e175c144833114ae245c5308a8502fa188457442fb81d629644e389c312e6260448089b30af60b840be863b0dea3dda174caf515ae2c7c1118b2b150222b211dc0430a5614c411d813f037629643ff82d305d204bc144864d05f615e416c84b306aa29ec7a68a8489672ae452b8aab1566120459c42e993020ba44e04319964a2c9c58d8b2315222344569423b81d606ee11d81bb0a5209fc06185d706a60c6457d867d06962a445388a93080e29821a5c67d027e0b8437c8331138626a44cf8adb0696263a256cf5915dd09fe021822f914617720ddc23b008609fc45184ad06a624140cb834f0a0606ec56d822f155a24a2117c5030e2e0b8409f8b0d0b261d94328822f10162b72117cb1d160615dc1178c6d096616ba38bcae514f519464058b128b2704fc39f8a9b0aee1c5c53d8a851d122a2a281c13f161a2bc4576892114e22b7c2818ae2837704fc586890506a62a844d588350f463a84103859301e206ec3b54197920a246c5598aab156e2ad4553854109b620ec722819713a512b6021827f1146194425646a9869210a2328cd590df21c7c33a8f730f1d12b613f8651066e294452984ad149d19464be897b12f212b633d85e48847087481a427f863209fc299823b095a2a84144813f161a24141a986511526108c5304651920a0b8431583a50d5215dc6ee8a648c570cc44c744ad863208ec482827f06a614cc55c8ab7154e2a7c203c3a51e350c6618c867d0e3e08ec3ea43138c8a19044f582610ca109fe0218533043a15fc4fe8265043a17a45cf87c5043a0bf211dc52b06260b64021823b0a6209fc482813f05a62bec144864d06aa29ec5428a93122e120474485771b4d0d5619882e9827e25cc17489b286330d143a443138a5609fc17dcdb311390ba632689c3135224042bb84ac85a72b344dd428993820a161988a9084ff14c419a871d068a1c7c4b388f912ca076427085411e7908ee10e831305f904fe09f8a7b0cb62a4a09fc65d0cbe2c1a043c99b05a6260a021c0870a5a010c043813f0bba14dc4c9413f8a66021e021808701d604fc2958ac106a6262a0e0c111113904fe04380eb14b2010c41f835101e6193456182c1066208341448a60810f021c02181930bb9010e04380430476081c11081c101d614dc2eb813e83833e640e0423b8c8a3bda021c28504fe081c02185d701d618ac09fc319157d010e13f8207050a021c174864503263e643f282ad080e010c4558905047621b2021c0870c8a09fc17487e51f320ab4203828505f62aa402181eb027e13641f88445113a227c465427f850a021c13f877906aa0c0a3bcc0eb0c8a168c413852b0f8518ae29580eb06a21de4097427f85d20b9c32286410c8e17a41e1827e850b14a4142862b010e081c29481930a6221bc1a28595115d18ae043862b0a520a1629882848c57191447185e886273e6441385e884472c2458f84db15e9014e33e867900a62a92043c223010e0c4c17f435581d62b0452c80f1061a0cc45388a8b0c9e11f426d8822862703c41aa830d0c560cc45388a571516193c1898e728c572b6c4c0862b133d0d561868d59068a0cd41aa895f0c5719f4028422385fe044444e811110a504be075891c810f14a411182ff147a0434088835305fa3b2c3008ebd044e07ec31585330ca203ac207882106a22b0c1608869010e24740978a6a8c571774111c53304450a160758a5906a22b0c550864f10d2247414285d714bd0a1616082850f0d088e29485d705fe18ac17e82070222088c437c90510da0a04079890510da0b041988aa1118a2982436c99f131e412c4a288c51201088e31582ff02220d14325830d136e1e8c11183548c5714cc42085290afe0bfc17e80410fca14c445c870b0e221a043158a2289cb161c10684e509da138443644e590de13944f349a3934613b427088589347268c272885c9327241c57f48a1963607644954599841a22842cc42d392ee0b4c4c949bf9cda0b4a450cecf1d7d1de652f8a6b0af617d43b689d713de10b44ed476d8586) (ReplayFast.packedGroup 6 0x19a416980010a6e2a84327819b025e13ec2eb8289031e249448d892d122e11fc096418f8c9e063c57c8331150a076423f817d0de638fc45484990a7e2924638419b8c9e03ac4e189731366197423f82fa832f0b043094001806a010c0b780db0a7a025c0758035008605bc06d86690906044411f8197013e02840008fa3103a204c3e683770335065e021816f09e6044472a8483012e065c6df83c107660dec0e4802903f63d0a0cbc3dd0b3e249a0b7c035008605bc3d286030cd215443468ebb06ee05e60e6852d037905be4208097806a010c33489eb089217ec04b82b108d6189204bc669135e27ac22485fb012d052e5688ac509d222ca07fc3c90e4a0c02055ca59138625cc4c089c7133e26cc46c89450cba15ec327847f092500d601a80ab20a100d60a58413015603fc0218035013a29642998afb0a6e0d4c1ae87530cfe1bf43bb86d30dea05bc16380f306620b4c4068a9114e207640e083811c7e21c4734861706ca0d9c1d483a30412114c22c869902f206820b7c52d04fd052e07f80ab008600d404e8a5902962bec0b783530f460d743ad8197066229845488ae914e1065e33f86f51202263c4dd827f08aa1df426c8ef482df010c01a80ab01fe0274295816f0c9a1be20b7ca5909061e8c1ae816f0eb615e45ff8597073e081c779866c82971e2c29885290be618141a98ab102de1d4c33f879d0eee1bd43a3890b13ba37043f040ff8b9e00d2055c035008603ac04ec5850c0a3c4c03cc60503fa3d8a01ac07920a201e401a809d016202ac52c80ff0df219341ae8787029617d40c8c331152503fe4e189c7138217d4326814b0f0d02c63ff80fe815700d404e853300f214b421182d3120a0a24326867f13562bec36986f5040e09fc19880f3150a2e8c7d6409d80f202ac04e82c706622a4c52b8a61152219f43268e69080e11545388531151502ae03c8973131e027448089810cfa270c4e0864d0f3a101c370899f0a56091a03cc34500f10276451803480f302c432580790a6e1d2433e83350f461cbc04e4079808601e4055877d09b20cd44b6858d12bd02ae01a88a3015501e601a80430906228c3a4867d066a25b44b58079073e3bcc42940b1806a14c4294853311460d14055c64b066a25b44b1896712d6258433d8406806b010c01a80ab01d602c44fa8a99157a27247648b2b0582290a058c043006a02ac07580b100b303ac140891d06621db4549403580b2414401a80590162010c0c8852d05020b0c48282d301e60cc429b8aa103b2295c542864f08fe22a45028fbd0a7e22120c8c059006a02c41638191066229c452b8a8b14c2193c33e8faa832300d402c80b1008622741988111102613c2058c2cf137625cc4c0890120960d8c0ec8a05167a40145a440599aae0d1401a87490cfa192c3d1872f00b214dc19a809d92da40ec6034059806a02c43a4867d0c961d4c3bb8d5f066a25a422a8960806b00d482880430a6214a4550864f120a384c2a487ab039a19a40c7878b057617cc02c8fbd0501016616789731302240482589b302fa30341878c76806b010c01a809d08a2355c02c867d0c96409c3c5409d8cd2152452485290a6215cc2998658806b355c02180590cfa1e2c2f9803500df0b1c7c240358a66010c32580590cfa14c429487a30e5e15fc70985490f5607343348a490f16072c01a84f507c21c9a01ac099006a15cc6ed870b09b21114603886080b3355c294878b0be601bc33d8aaf12f60164528406f80de0cdc4e882c11f0901be3258fbd126d010e021819100de319459985ff03a20ddc04bc09b05920ad435d8297084e1892037c09d0696065c037804306aa025c13a8a5906ba0cc45388a7b0e2e2a4423e902f0af203c47318914812f0d4c2c286050bda025c12c847715f619f434a8a990cfa0b1c34a8e691516115453041978a5601be021809d069601bc0cb8b0d120a173c1a9879d04d21cf40798b15066205f452d41978b9e065a13fc973048e2402037c09d0086064413f834b069e1ffc37c864d120a19fc3ce86f50e7a14dc259835d00de249449489230a82198a037cb1502fa358c7bb806e86bb24744e3434f813a010c0c8827f0ffe241452b8aab15762acc55b865f090219342bc887110ea1b721a5c5290a62027402185330a3e173c1a9834b14b21e8c33f875b0dea201c4858ae909650d2e02185310b9e0d4c04e816e848f3fe44d9409d81d6140c1a7872d0a06010c333809d0c0a16142f681fd0b960f8c1f285cf1dd60d3c04b8d570696091c32b830c848f3a746e8867d168a2d4c596882d048e06cc4ba434b866a2a1c52a8a750cfa179204ec0eb0a060d3c39680430cce064428185850c0a17b413081fd0b9602741f183e5069e0d741a5409d813a0b52281c1910a06010a28fc5330cce161430280bd203e14a47f4822d09aa33fa281c61b01d50d3e02180eb04ff199c2c28605203e17b40fe85cb0a5614dc26a427586a629644e38973130226a44cf89c10af20b844634269937626a448082751365064602185d10322010c13f834f04d22b041408a59123a07042e786f087af097467a42758a821fe2134c27f0322010c1a786670b0a181413a85cb0b9e0f5c1f283e304d2025c23b82cf15d62302259c62b14c111de56d8ad884d316143338f570dbe09a46d4802309290d3e167866701d6))) (q (ReplayFast.packedGroup 6 0x3f62055c0ab00160004172808305fa397c30080c101b604540488d830b121772060c00f05ca060472f853b0bf603041b784670c4a36ec2ad8409079502c6084889c8017175c2e780011cbe0b9404180db0016024417e81150212087410380ab001e02c411886c3034e0e6a058c259113a03c438f8122815714d40414097931e267c4e489b3137604ac56d864f0cf61e22041c0db0002025c04180d905ca21ac05580eb0162096472f8d91040e1a5c1458841056614cc29b82e508d60ec4312842907361a0c0c840b18002036c172886b01b202c208fc101021a00a206cc5d70107000417280db10d6025c72f80830326199c08f80d905e2097c0b786971082040415983cf073610a43bd83488327020c2ee411f8106000417280db10d602c6055881f023d02ae7bf80008107173c04b80b1032a000417280db10d636440fb89ad04d6010416785331cbe22740808389076e23f41ff819306e2179c754868706920e54214808301561434079830d066212c40ec8a8a832b000406d809701620b944358d910e3e14cc29b820704b203c4091c3450245064e7638f650db61c54346842907c218fa091cadb0cea1e3c37386fb024635544ce89b11c3a26e20c8c29d06b605dc0c885f30d1e0da43124191825e063c0c88179163624ac58281af162106464978b17161206bc58f418f95ea05e4577412f844605e4256412d938e08ec48a89c0825726cc4d48541137502ae1678901135226ec82581d90961025e00082e51cbe04b409780db10d60bc412f8191012e2ccc632877b025614f204bc0db02de01041038001025a04bc178819105ca199c0c7886b04be07f406c80eb1cbe025c08082b308160e5c2e585f30c16059c3bd80ab015e1a1c573419185ca397c7e781070b91063e10e857d0ffe078c54e41679f8a0ba44388b1b095a059a0bcc4650551059e5698b27114202da097c12d00020b9406d886b0b9e211c0b7411f85ca047c7cf412d80020b9472f8097025a1dbc06d886b022204041788267005204bc29e8e4b02f221ac12f84710a0a09f47b2835b02562b9c71180af02ce0f4c1f9412b8d0a1a1c09541799f4e1f3c1c584710a0a09f47b2835b0d061a143128e23089e0c12097c09701b604b400082f10ede397c0808029025e177209fc223083504be1da8418825b025c06d81110a7a036c00082e510d604b440f89ac825b000417280db10d6025c0868101025a397c2fd826d01ba04bc01485eb1b8e36ec190839b1eca0d6c3428ae6823f09c408f412f8bf638d2096c09700020b9406d886b02220964096812f02de081c09f416f9b22000209fc50d05020cc45388d6b150904be4a2899f120226cc4c7904b0c9e19ec4c6412d85ca21ac0868101022203c41a28e5f01d609b4014825902531c7c07585dd076a17a410381290f1e165433a41298dce1bec0918d5511fe0a1a091c93d1f3a24ea06dcdb7000102f62a089d281570d6c36d868c812f00046db82e510d6025c04ec2671081025e0008d9105ca36dc43581f700823af44d6857f012e1c2c2188648812f025c29e80970ca6027444e834503d623ec4d18b411ba1027600084a91b6d025e00082e51b6e21ac6c880411d7a194c0fb89ad04d615fc0788e5f0a6222e4289868106b60dc434182a31c8e102422d857309b222741a286d5027e1e5a03cc1f91c3d01ae16789c715b625144c0904b07ad01963048607015d002e173883280030004297800a80872bb458d8b1f16061e140914035937e166200cc6670c0a02f4345844d1ea1002e00080350a76002c29c801901d61744558835300860a14032893f080e0642032c33114c1010e4828353138625cc4c0899f136627042bb865d05c211fc36e4019800228f40848019006a0c4c17f40198016000429d801901d614e41a98ab10f0e1e743b486e112b2010c1988a6280b3270c4c089c1128a23644e3864d0dc900660058001006a14ec51e810900b2064c00c400b806a000451e81090016396c10e864105ce0c4c03282950592187c4fb400b806a000429d853500b22bf451e85cd01d614e40558145032a0bd403581c700f22ac43ce86e1123a26544ac800b05022e7412e8a931bce2a12005cab308fe002a035c035000214ec29a805915fa28f42e680eb0a7202ac0848145032a0bd4320866906022c341038db900d601e63278ae3158a2bd43cc83f7168d01ae55887870f3a1ba4370899512b2247400581f10501002e558891d0f3a1cf43d18daf1572295c4ec800b0af60b0418340598252288201ac0010a7600d2021c973130225145ce89c6806b000451e804300d614d401a8079012e016437c891d041629b202cc58500b1025e1a989051392263c4cf89bb13820e9423b8771013a236203cc539000101ae2e7804280b3199c3028079203e13542e5400b8c9e2ad45598abb08fe35e42b0800a8087000429d85dd000228f4084884b1cde14d401a8539120a414402c806b0be6010a02cc059015501ae32286410c8e01ac51685ec8087233c327862914e2267c5768af1085a2b1201ac0010a7600d400080430a721be41a283350fe5010e0758001147a04242bf884b1aae26dc7378a6d0c8e19043f28a2d0bda17cc3258345066a3ef449a40358a6a00060218669006a00042a88ebb0d1a05e43d44001806a174401a804302de036c04b80eb1562) (q (ReplayFast.packedGroup 6 0xb4479182970d0e1562072c1fb0082167411340dd845e039206cc0d901b90396019800b000219ac171812900820ca43138c05090616746c340d9812a036206fc64b1f7a1bfa06cc2d502f50116022879a80170004335800b05c609ca005c033000219ac171800b0252010406c811b0e16189c07283290b6a07fa06cc0410e0619ac17181071ada073c74981f506ea14ac632831d014e14c42ad40ab815626ba039c117020e200406e84a50c91002e01980010cd60b8c00580730252010438586270b6a3e0a039c0010066002c808866b05c601cc11e86cf0152023419340738066000433582e300e6039406f81fe80e7000433582e31ad90066036809509f9002e00082e30066006418e800b0ffe045c08380730252081c10a901d0f22001c04a809f176204f40f481570f7a21c43df4073803200cc08380010cd60b8c25186490b6a407200cc00b0ffe1772005c53700020b8c01980ed063a01cc298866b01b2190c2428019001608dc290400b8016155206cc0ed00e614c40008033022e041c33582e30c92117c2c2852b00171f0c07980d909ca002a076c5dd00e7000429881eb00e600cc083866b05c614dc084831d05ae15f424284a701da04a41568521013e001c09e81570f721ec43df87ad0f762ecc3db41098066041c000866b05c60424324848702520ab446a85208253385c000410980021b0401940ed9f320ab42f44073800200cc08b81070cd60b8c26c84ab0946192407685850b121724036807301e60fb421440f3903214ac3e18dd1068a195c3ee40ed81da1772077c01f0042163a076c00105c619ac01984a30d821922075c01d0042125206dc47107e5036655885870e5213b443888cc81af06ec57a40d58c860b8c2908fff0479030e23583f28183030c48340b18106156c16680a3075d02ae2fd89e11c190276300858f0bfa1772041c0991f9501d637180d480e3170c54a40339b8a000600082e5000a39bc51e4005800a19a400082e51cbe01c4019848b0aa201d41af8189010636dc47383970919020e1728e5f027636446db84d7072e10d203ac001000a19a40198551091601c41728e5f04c601d46db88e7072e047a03ac26705ca36446db821d0f42135c1cb8d7300f100ce00082e500ea01c401980050cd200041728e5f04c6097c06d80830ede0444080811f0822117c7ea8ceb072e0e442c088e708ae3644147853d085211bc2ee408380020274038c0050cd200041728e5f00e20d7c041848b0312036c2ef8d9081070004172807500e30014334800105ca397c6c88db7008207dc2088ebd0c92177c2bf86f680670014334800105ca397c709854906e201c4041876f09ee14a4055828300660d7a055c0ef1e3e1342019c5491c261e2c334826704c600cc22583970f6617041d3403380661332041c071000a000472f853105ca189c2508d911b6e085410d84110a26046c2e28e49039101c6294800105ca01c403ac86b1b6d01c600080051c260dc41728e5f0a6215243c583571b3a3d0c0388ae701da1bba038c2a70e41002e4d188651352138c4dd4005801614bc005852d0009010e4e38679025900160008e5f01e605bc10d800b042a050c04180eb05ca36dc002845f02022272002c0f3025605bc04180010016061c1728e5f025e123400282c905963b043ba83870a361474094400581e6000472f812f091a04ac6db8071010602c40b7820701b2086c0058215028620940c382e5018217cc301838708ce01840218005015606a4733404380c203ac103810909b205a41f183e90086035c34b835f0a3a0e742ba80750df104be0418840825700046db80f100e2020c058816f040e036472f80f30436002c10a814305ca04ac22f8101108104ae0758109063221c409f412988ce1d0203ac5970eae1d7c3b0872b0e6a299c8148075122d02ae0758109025e04a403080aa825303ac09780eb031e04a40bc8b23152240dc78687648253130c59240f3801614b4038808301d6002c00082e502de081c6cc817701b20d4c29481091b6e03c407986f9123a29dc5768ad110122c7a091c8710445042656d89c7131e27044cf89a906723f8206cc001010603ac6da889c8183061c72f862508ce0dbc763851b0d1d020e038800b00020b940608e49031214b406c821b010503665038fcc81830004005807102de3fec38c8082811317ec2338624810700041728e5f1ec203741ac85f104861a0c2924071801614b42eb80b100e203ac0b7821d0442022400082e51cbe002c20f8d9903120eac15682190f96209410382cf0a560364041832f0a3a0e741f283e3118102c6294800a8107271c33c886c80e3002c2968001001605bc110821900e2020c6db8101147901c6000816f044208640058e5f0a520b9420f857f0c9214ac10e808901621f2c4128207030e0b3c06080d91b6e379444e810100e201942f38109117e03cc4b98a730bc504260b581691d05036656d850d154503060b7821d0002088410c800b1cbe14a4172841f0afe192429580b104b21f2c412818701b603c44298101071201c419780650a1e01841f18d59059e230409440b186b21a0c11840ab969e2cb41258b44810717ec038407d95a62c441fb8b248017020c00082e505fa002c055807d01d602c406d407d842a00045b082e51cbe3924128807d03061a0c01480dd0736) (ReplayFast.packedGroup 6 0x123c08483028087021c000801905c600940b1866b001614e439b803301e2044c200809108be08dc23d85cf06a601cc7898ab1081e17cc305860d0ea61ddc19483251c2a1304021882f01be01bc30b878c80870d4c558879d0e8e0b3c81780531182033c1a28042804b0004171800b0a72006401981050226117c08581290b9e089a00cc0010cd60b8c00c836d1f223a6c1924019801614ec01281290002002c39b866b05c601143818e930066041419283291ada0dd4525807d003208540bf81ab052e0b4401080790992386200cc03300160454000866b05c601f409480450e063a4c08287371ada044c07880250a6a081c6c3847b09161aac02c801900e2052a03ec5d7008901c61a98ab100e201f439840458bba0094094800100161cdc33582e30066041402280a101463a4c30783291ada1a24264859d0c91011610c821d0cd60b8c35c85df203a056402240878a6a002a022c08d01a90096094800100161cdc33580251cbe0db47d780e71fce060c35c85dc804b04a400580010cd60094381853b1fce20042fd852f06ea1a240448e8d017d009600580010252177433582e30abe087410c857f1f32011421f80250dbe14ec388404392322b8c5628fd715e900d613284248033296400c902f15c62bbc4f28ac5154e00d457a4019931e27044e38f8d133d002e000866b0016006472f836d1f5e36446db8f211f223b540c481f5021a035c74d401980321744005800117be010a038c3530f0e1d742cc89f3080e2792029c93b010e265a021c0190ba2000400c870305c6002c389866b008637140888101021a0bf410e8e93042a0c94194897f02c2057c0298071013a14b43e783f308ea188c0bd409d8016000433582e30e063a4c194815f02c2044429e80c3071e0e4403c4071800219ac17185330f9e036a029c8010bf602247468242808704a4000866b00a602ac03885290a56081c0218adb068a03ba021c353013a010a055c001003201c4094866b0e0614a474580c10155010e0218a590f0e1d744888b1b11422adc0cb89f0813b0d143a1811680e3014c00c80010cd60b8c0948ffb0c0201c407284950c9207e403c89070139039600589cd000101c63008ffb00020b8c3358533135e01e4298849480d7195c34f40538bae0066000800b05c601c400c89cd17fa04dc0b1805300d6371428b80f105fa200c40a8b9f1f46081c00383531e0e20ac26c8dd10c5e0392035c00b00e200640008bfd026e08dc0768129044e13ec6f740538f16152427b8556803301c4000800b025200640298dc5042a086c0808ba101ad014e000800b00e204a400c852b0a52081c17180ed006603c40868df51d7a3e0c7ae816102be0b3c029806b118203be09184ac80a703bc029811e80df14348254019801600040798dc5022204a410e8071042a10e408080f105c619ac00c8239000e407c2df85b50c92239423d806f01f9047e1a281179d3a08ca07ecab106a603f426c8adb16420fcc2288ef081fb2ac41a9902f022e1e744908aa70e7a2a32037c5bb1fd214146318571063605ca00cc00b000203cc6e28101022204a410d821500e219ac17183251f060dcc18f8d8d00de006408f406f801600040798dc5022203f433582e3064a04040388f83063e2ac40af816106e604a410e80f1040e1c4c2f985b10b6e16e4472847b01d60fcc1a48167022e2b6c0378b20822f2ac4817811681fb04a40798215000219ac171800b064a3714088810100e23e0c18f8d8d1562057c0b08373043a10e4078821b040e1c4c29987cf0256047c04a80eb05aa19242ba812d01fa1fa2096c1dd122a20f207ec7dd0fb6137407e411f8202102c08f83971e5104ae2db85b901d618ca08bcab11ba2195c46b40f3825201c400580010cd600cc088810d022e03cc6c1411785c6042616b8d8681e701c409485cf0c0103b62e7807081af050c1e840718002002c5ef85dd00e2000433581291b9e086454a868a812f2b6c13d8943128202dc49c40718bba000433582e300160ca4019815f02c2043429380710a5204a410c897f0432000433582e30b3a168421f83f3012a028c296847880e3002c019810d000219ac29382e3025208644bf811100e2228c19283731d16081c194815f02c21c4c0c5859d0c920fcc02280eb05460d2455882cf01da025c06b82e906a20b1c32788df119e17d4734845515a903b607680ef868a2b6a076cab11ba2195c32a8345134d01c62cf88e4808b3e644ea400b808a000472f8faf00160b8c01980e100e211844e540719f223ebc1b6866b05c63a6c1968f1f0aa23d6a022c0ed0002002c03880450252086c019866b01de16d438540ef85c616d460240ed80e2000417180ed0c4e3e0a076c00b00e204a4022821d00e60854103800105c6058c60285310aea00cc0788555100620640ea864b01cb1e7c48a86d10f92205c4188fad106d0116094800b00e203947fd804505560002072c5cf00e10116000866b05c620e42418d87022e011206ecb4b098e3d02039c5850c0a3c4a038c00b000219ac171807300e204a40fa8e931b9e028406e8721006622e420b40dd85c61ae409c832680e301cc00580010cd60b8c6028483040201c4367868a80e7002c000866b05c600cc06e804f0e06292c09483250652189c602853703f601cc13b80e5043a12a42c780ef072e)))) (q (q (ReplayFast.packedGroup 6 0xd2402f83bd07e5040670b80fe81cf37bc000822880db01b470b809d813a14dc29d80e701fb14b479040e7951e195c073409d80da001439b853901fd01b607e809d00d903fe33980971e1e067457040fd939a03d63398207151e3c3c2708e9c81e717ec74f8fe70d12074423140ef86ea04ca075c43307aa006a073c0651ba20cfc2968a0e81b70db476a406d840e3a72035c4f5015e151c1ec83fb1e46191c18840658ac60d043da4045804e3c22021c2671fe2020403f80c300da0bcc1cc891f062a01941fe85ee806f0d1c0214005806e001400786731c2e1be201cc2d1011100de002800f1e15002e00582988033195c09a40058032385c002401991c2001470b80e701d6006401b84e1151d00de3398f0e80330014073833f01d60d1400c803700722a3c2f2867b0a56254201cca2b0cae374433d80da806f006419f8a1d143e2424335865703b201ac33a80c1006e00e402240eb868a0cfc07580e7000a03bc02c80ed0f8103be00280eb0032016457080eda01200d2075c0051c2e2e02073c531000a00f470b867315c201641d280191c7e024476f80e303ce039635a866b00ca1a2468d854d0ab9037e335803881bb14ac4d7400593f219cc00240db943e14ac51940d78aee1d6c3b38f271ce901ae3258a831f4218b434d4019874a0062022c64b0f1e01ac02240d590a2220c7678866819f162c50a40c784f20002061c58b0fb102d643980008157137c2a1409791c23762035c64b0f1e01ac0ce8a17074a1442035d00d141500de51f819d144900d62418671026e2cd46df81ff00670f541b5402188e60184604400f8b9e003c29c8034801f001c00785e90bae19cc3258edf0cf201ac78787530eee0d1419f8032801f001c3398889012e003c0108007076a0f0c2eb8059002a00dc0484097800e19cc44483c3076a003c1cf8021000e175c5708059002a0dac16d8087151e201433a403786d60b6a007c39f006a001c01b806b001e030c3398ae10fea3c3a035c535006900de1cf80070ce600dc5708f0f09ce006201bc57f006a0084003867307d60f7c1f383e911122b84414803703ca14fc547809102e611f4092806a806f04dc79b84cf012e3f9200ac0150dd500d601e80350042001c05a80370cd6021405f80ab01870cfc50840bf8cd60bac1b683270a5640b2042c137077e01f42d14037816a00d40108037010902d62988034815719cc54785e51e1d01661a287d0807719ac175836d1a3611a415b8358801700ec00540379f3217a43668058806b001c01a8037012201ce04380c080c719ac1b680631f2100de0038ae1006e19cc0038021006a175c273888901563c3a01bc007006a19cc010803700e613ac05a86d680e700d401085d7015613ec05f403785d60db472688888033192c00c878f0cea18b47f74035800e00d4048800715c2001c01a80870bd20e7c325867500321e3a01ac5e900421b347cc857f006e01cc01a40198df6006205fcdcd0a7901ce366857f1f3201cc3f74035806a0cba05acdd105be195407a4037806e00f60038b80806f00f4003864b016a175c05f808701822c0401b833f09f213bc53c873a8183374433c9022817f02d40038091000e00f429480b500f6021c6e840b5807a001c01086730c9613ec09b8dcd11de10342eb80ab00f6038c3cf81d3201e1d447878ae10fea0a4427382a511c102ae3d9854908961c12043c6570caa19ba03dc33f146900f600386731112021c2bf85e91f320084003803d0cd60dcc1b685d700f20f7c1e183b507d20dac32480971e6602ac011903d013a01ec18d817080f70b3c2f4839f000e01ec31a8657151d02ae2bf8f9904de10fc1c640978d0e08b42f5403d810e00f42bf85e91f3200843358fe707860ed41b58649015602d42f98a691d360b3c1f480070ce6014c0e98345012d02d62f5822d0d2102ae7cc836b0afe1b346008deb1d361c3a04ec3450ac5021e003867311123e642f483c300420ed41b585d7059e0f9c2bf8079007a3024043866b06ea14a40328649007e17aa048cae109ba2a3a043c03d0afe01e42f483e70bae0b3c6048f9900421ad40328d1a810b14042eb83bf093e168c08781030c8a18f42c1858100fa0eac053897f02be025475a407d8c861c2203cc3eb0b4501ce176832e80e30fa42d14059878e0ee420a405387d60fa40ba87af1df901168068a0c8067252c4ad84f91022255a012c5010169008600389f880331c6c3a940159d3608d4063400b91a6021404d8276800f19cc000c00105c6002c00c8087000e397c7d78f91030600545b0826308161014335836d0e6e096a00ac36d0cd6003c302868a800f002c29d800b0a5e00642e88015174200040058019002a001c17181630e45001e00c85d1002a021c00c800100161cdc33582e3000e004c0108095014614e45cf80eb01fe376c23c850b0c9216cc1f94007802a021c00c800100161cdc33582e30252081c10e8215004a142c01980f1020a1f3c048901d0d5e0e5c003901f07e6011402980991f69014e09e8e6b02ad011612483530616166c7a7804510e22972022c0430d5a229c7ba88b480870d1442f4025800237b40054015801614bc00a801f002604a411385cf0031005600c800b00020b8c0128163002a010c63285ff00661004048823701b900560008019001619ac1718015020a) (q (ReplayFast.packedGroup 6 0x149c70685eb014e0a343218dbf00a62112003c0191e1e0114002800712ba273c160820d0cd60234025895d139e0b04106866b011a1c0c3268a13001213e42fd853901261a241028a271d7614fc1fa8a7d146d023648988711806076427c86fd03320e02003c045000e012c02287030cd602ac00c8007000a3e044f4808d1dbe17ec7f38689040a0dd422381df015e024c09b8ebb120a030c078806102d9024e38185fb0cd61a247f383750a5e02c2046c019000a0aa43ab86e10676260416e800904ba0de41a64007800a00644f4804510e23b7c06f8045003200144f488711dbe19ac38185fb011a1a2410280070a322412046c53701b90116055808d008a00640028539144e024c52085231f5e095c51b8177017a28c2049c005003227fc5268a410c9a284c33e8e6908aa22da022c005003202340498045142602fc4fd8edf1c7e03f44f64045803200140468a41122607644ff8a4d012602ac32685910cfa3dcc5028e690eee0d8422a8617143617cc33586910a7e3d7c26c8537003604dc02283db1fca134a046c0ab011a035419d853900320014787899f0a463ebc12b89b302ee02f451c40d58032023400280db0676260433e80d481b714e404640d5933e036c1d2853b131d023604980ab003200143268f0f1e96023406a89fb1f5e3b7c0bb867910e20bdc0cf40d58032001406a80e780323c3c0028f4b0c9a001c33f87a3041e0bdc3698daf133e26047398fad147215bc4d9408d80323c3c05f800500323d2c04680d58cfa2552046c0ab067600640028981011a14ac4d9408d8c9a1e7c3a2867f0da605f47d68d9f05ee28e4279808c81270064002809312ba273c1068a4d05861644112864d10e2300c27c87770c2e17cc1678b43029e1e1a049c093003200142c8822513d20b3c0378f391686001c00c8f0f0c9a39a422a853b012d001e0038a29067603ec4804093803200142c882250156193406a8a4d12ba29044e782c3041a0b3c5a180ed0bba28c42958a370a82120404988711ad20fd476f82591c01035600c80050b2208944f48f0f059e01bc79c8b430c9a39a422a8537012d02ae00c8888811b039c6c740198cca1f1c00c403185c603dc6e2808d042a385a00cc9c50031007e1d280da8033006401886651b8a385c10a82e30ba61fac0464019930e199432685db01e6221c00f80ab020236243f584d9003206d41a184d910f221ec163853b0fce184a055c987003e03cc2ed8887129a214427487eb0032253c0da894b021202ac29d88f6803f0cec08280f30cca176c44386770fd613642e980d508fa018c0da81091da6007c2bb8860821319ec33e897b0a5a25d2082c33d10ad04061a1887c81ab0cf442c4031938a00c44c385d30cca176c06a85910fd603de17180f702020c047fd80f99ada373c7498327015204f207bc2e31c2e371408981051bea35b206ac5d3110e164416782250c9a03dc1a1833b058e277c06a40f7910e1644167822501f20cf44ab80f7126503e6427886101ef0b142bb8b43122903ce0798343067621fa079c85d067a254a018c5db040e1994326859101ee385c0798031110e0cf40ed834312660b146c487eb09b20614309894881ef081c3328d890fd613fc2e983f101ee0b8c0808e5081ef07ac167859101e6221c47a80f9023a0cf4499894d129e0b1407b8b3701550406808808d811a1b3c7888d6c811b0c9c1928159011903e608e8591006223d4079820d04a6075c07c8b5c81170404045410390aa0e9442b408b914a022c5bc4101849e09141298b8281e703cc427820f10cd03fe20183b3130903d63268f1b148e036e3268d8f0f460bdc3ad8daf0855007e48a82f7205d006e5208ee1144d004e33580da800b0014009801f003616441138e1700b103ce10889e281cf122400340c38422001e3268638800b001c0028b80803319ac1758272800b006400d8591000a027680b8bfc800b001429985910036006404e8ae10ce63c3c06184e70c9a0cfc1a288f703b2095c544867d1c361ff42108086818719cc78785910036006404e8ae109ce04dc3268257151219f427d88ef1c3624343cf80870c621cd46ae83db093a3ffc79980f103be12fa002c5910036006404e822501fe14d4002409d8a6e120c2798539026e19c40028def1b0d00660038019151e024404e8657067e19d43c783451c6219ec2948950803314dc00380c30ce62a3c04b801915c1030e4e6801b0b22089429c800481830ec406183ff051e09843544087867e0d144ab406d9c9a29bc17686ea808b13ec071804508ba1adc3b98015053629bc0e182b88037001c5c08673000201b400d859100b2021c27b81371aba0f6c7f28a191ffe3ccc39382370a8e0034057805f121d021e27b80450a6a14cc002406d800e2a3c036809115c2195c00d8673036614cc04b406d8a62006e00386731112006c02c859100da03b407f805901da021a022c137008a37bc1e6836b1b9e0b6a043c4fb026e14ec02787031496038c05782d1018a018414d81711d9a3b12036c01b0ba2006c03680ff08d62b84547847d00ca021c33a878f0df6126c1cf805901821c0c3358fe70bf603cc0db88fd06ea3adc168852707fa16f4053406d8a6e14e407a80048037001c5c085910ce61774036900907b613ec09b8f3700363f9450c8727046e039c0808b8b086e) (ReplayFast.packedGroup 6 0x13ec2eb85cf026e16841ef8f37002a2862003c013000e176429c85d71e1e003c0228cbb008e00d404b80ab0a5e006a01ac53b000d005e047829a800f004c2eb8006801f2a3c57940078012004c00380170046160c10b801f0b9e176403c8071077e0eec1f38f0f1112011c090809700a605c422a8773145e04dc1498e9b001d00ce44c8f7a800f004c2e78006804b2b84514401b807634d2003c0190026001c3388137178213ec03e864705de3cdc01a83e5207a05c2003c0190026176402780471e1e002400d8cbb000e01143358063004a025c22a80330a4e012c03a86e307de32ec46080570afe40f40ba81710d6e034a02bcedf0e8606b2025c45516a60dfa019cf0f008e025c22a804f0d7e08f454a8edf0dc63bba012c0090032004c2ec801b008a018c3358047004a001c65d804f0aca03bc293803300be0eac014804b0b4500ce335852701de00cc236834903da0dcc0ba8fc7207900ce1f98393006610a481e807f1f51011678780651f662bca003c0190026176400d8f0f004a19ac031804501de149c00383f1008e025c22a800900c6136465d804f07da0f8c007821f0b3a015c54780730a961fb401d405788aa2bcc0558d350fda3b7c52c81ac801f003c4818af314521c04758895c800f13642ec8cbb009e011c004800700e23c04014804b8a5a03045588edf0bea1d4c3bb878f0c2e301c4ff8a290e022c343584045801219ac74d823d0d9e2a5404d80a9015a0abc348855b0a5a1aea012c3b5078619ac014401b8032004c2ec80471e1e0024295801b077e140401284af0a6e16040788097008a168c103866b00c603bc32480570096018408c832306e6033405786bb01fe05fa02bc07507c203241ce82970882171c2ad868880970b64335845507e60e4c1e9855b0d121a342f982bd062e3fac05781730eee1dfc06280d103a61bb43a880cb00ae012c05b82f90ad6095425a894e809f021c6ad4047810a3cfa005d03d1d8a15fc00540459d3608f4797809b0d7500a61b58044800f001c2c0807d0b3a04c40b28161008e00a2003c3b7000e0f14022401980322222019c57f075616740408298801b00cc00640218c8616040104045805204c429386cf064d0086338836b0d8a00a200fc583042e168a00dc6431dfe0a7a009c0051e16004c0028a44802700144e2888080130014004801b0026013c78540138026001400485d71e15004e0098535000a0024785801f001e006c00982cf151e195c77180210a52039403d8dd10a62024201dc33f1f11002600985350011007e29980128037007c00940098036175c00440399dbe025c3f083f7067628da004c0130d6a0b3c00f8009031a2f0c05785330a0a00e2004c013003e141c0378701008a0b3c3358533012e01dc28280090042039476f803b04562f54567825d12a9007e47888888037004c00288810a0e2912009c00500363c2c2eb801b003222240028f0b009e02140368ae11e1e2a3c27086570cea1e3c37d8ead073e0cfc2f280051e1619f42778a890afe17a400f801280db006c00c8f0f11120014785804f151e138432b86750f2a1a7404185370742025a027c4fb011210bc007401b8032001452285d70032006c4448005148a01b465d8089012e13ec09b8f0f1e7e1154059804e80db19c4804806c803f173c00f40898776173c338813709f601f421785a2803700640028a450bae006479f82cf00de3c3c0448cbb1452023404b8455014e02c4518801b015628dc2918a130cfa39a2058c4551472136c33580b1169e0fb45a640b189b611543c487870a7e1a7430c85f30d1102ae33d85410f11029e79f8f0f012e11545148cbb008a0b3c037870100ee029c00d81d91dea2cfc8078b30814f3ac451c408d8a7628a465d8f0f0e020234518801b012614b451b40938cf62b1a046c701147203ec23e84db205e19ec2968f8a811300640228f3f059e01bc78788890a72140429b8701012e002403b8455165e2cc473440098d26403c0044085867e3bea041c345159501b604284f3085d013e308806f1cd219ec69a404b969a280a022cf81139d00664e28018803f07d436540198bb200144404007876e0f141b540058032000400c80050ff6006400280ab000e19ac35a85050a52007c51b80450a623a943818533144e02bc04b847f03ce01842e88175148e03c451d40458032001c2948005003e28dc3268a4d13fe14d433d866b12261e1c34e86170be61e2c68d868914620db429f84810ff2284a00fc0050032001c0228a290a523e2c33d8533003e025a022c531000d00e60f3802100c200267a48174800f006400280450072012c509867d000e14e429d804f144d001e002801900720114003804b142619f44ae8f0f01561934489800903b23b7c43887a3040e093c50283611666346c523806d0be628c432d80d6809f27b42e880f4807300640228005009600e429c853b012e0cec51489810cfa007a025c98900c500e600c80ab008a001c0048edf0cf21c0c3358039009e292c168887101ce081c2418203052900e600c80ab008a001c0048edf0cf23c3c0028f4b147200e47c5852b01cd00e6326854109020cec3fc898080131c0c3358fe706ea00245258038801319ac7f383750e0600242a98038801319ac7f383750bf606dc34487030922020c2ad8089047a07b40678443088e))) (q (ReplayFast.packedGroup 6 0x13641a1800706622254012888f0a7614b442488910cf615044e988f300a1001e198888c800700043f584ff09b200ec0018149028e1f4c003833312c9001e0008e730df61d2c2b4853f083a0042001c4d90002001c33080270fd6010427f83e91eaa0fc4024803b00062d945b48b6b001a03c46db8445002e004c29f87a88027054426c85690e9a1ce4009896d134e266424b8da080272dc407884d90b4e16a45b9868712de0c244b28963092e12f2006c03b03b6000433087eb008200ec0ad8b630d8e1b2400b87590df61d5400a8569040e14fc40d4003804e013c229845908aa00ec0aa8153029a00640018c19185a2fcc7e4802f070a004c35086a31d5e302c38687070f4e01541d6865b09961ccc3b18dbd0b5a17dc3c94003807600043f580030eb21bec00a802d00ba1a9c0064003804e013c229845900021d2c2b4853f1dd2000c6108bf9002e02ec61c82a10026304403381b90f0600ac1958ba880071d2c2b4877708b2000c2298455005e0e147578f030a8a185c15087830fae14b43ef4019804e013c2298459007600047aa87eb185e313c5fd8c231f9200bc35086a30db200343a585690a7e3ba405d8c3b05421e4c609801381c206fc0d18036801b0bd43ac86fb002a081c0f98d9104263dcc00640118976049c25c84cb12da25ac39985770b55002e0008047004e003c1f883ed07d2001433087eb00823d54003800909b2002c29f8ee91ef617cc008804f0076004c2b68bbd02922db2009c15d0e9d004600880290176004c00c8b8719e233bc61881550036011200cc24d16da2e6c18781490972223a005c001008e009c00784ff07e20fb400286610fd601047aa8007001213640058011009e00ec461856701e21d2c3a787590df61a7400a82071b22003400c8e731ee6269200cc9631332264409380190c29005600a84cb133239d44cb40199862169c62b4015934e39d44d2400d92ee39cc4bc400b8002011c013800f07e20fb41f480050cc21fac0208f55000e002426c80290016003430e804e801b00042f98dad0176001c0098903001a00541268b6d17360c3c0a485a7112d00560248b8719e233bc6188ce30172055421e81b100461a9400c400d804e0a2c167400b808e002426c8515004e013c0008005000e19843f58041008e0fb41f8802900160034018801396ea0934654400d804e000400280070cc21fac020804707da0fc40148013001a0b3c00a828b0a5e00f42ad8039006500a65c88ce7187e093401440158002011c1f883ed000a19843f58041000e364400a808b172230fc014c14d007500560138001001a004c297803c801f1764000400980021764026805700020164025867d009a011c3f5800907e2003c00a803f0116081c02d40158002011c01384ff0fd6002402c804b0cfa013415f800d0026005401e8dad0a5a17cc1a1802880b70d0c1be88da80b3013406383431c5d00fe1a188dc807300e410d82e506be397c05a80270002198429d8e6103060364074803f1fb1015e1a18f4e809b01340028968809b0ccc01d40479b120002014c02911760134458889b11d2011c476403d8cc212da01dc053005300a429d803c805300a4294885b0cf600ea014c85510ba015c02c804f007a00a442f8d8909b206d429c8856807700a442f803d0a7200ec42b40598bb6015a01ec0570bb6013c02b803d10ba00a442f805910ae210c326801d09b206d442a87eb10b2024c296885a8077040c01d403d807a23244324059930e015e01e886480531764014404f800a25c402b804f138a272202bc33310c50076002801c80a700144a3404f800a355a025c00514a60cc44be4047a05239c405240458d420062021c343128d010678e8140807719346c7879f07f2081c39a8780806b00d4428401d9b12007201ccfcd008606945034037823a046c0208d90806b0cec002833110ed00c6407884c8053000444440278bb60002012c8931116115444d402380d2382a010c00513f1007e002801d80022802007cdf9001d006e35e870d097210ec5f88ea2803300bc02d86b3017232a200bc1c3038a3ba2009c0a90025005673f82b10027026416a400f9b5a22f47bd400d815a3602005c1ef0152034416a400784820aec6d64005801600144e28000800b001c002800d0bb201643fd400d8fee0cec3f1400b801600642e782e3000e002c7cc80a30142027c04a801d18f200043358d89203a175419484c50065002e00380050f7a0d0c3f140078026001c005800d001e3714020821900420e0a005c00d000e002c3f880270a2e0272005c00500161fac006c00d0027001c2e98000801b001c00085d9000e0034000400f9c2e001a006c007138a0014004800b806e27041a188ea80130b8c33280311b8a041c07c8e16800f001c29a8019000e141400480050a0e00342e7800b026e004c0078531003e168c071821f03c2079c075806a801f175c1df83c30776005c029400b800e0064283800f0a0a00140068009009e005433580630a52006c33d8023003e14c42eb8cbb004a31a401480e50d7e079c0308527001605d2014c047003619ec76f80390c6d008e1df83c3076a0dac01480230b06239200bca2f0b42005c46940158a66001a009c63d00f900367858a44800f001c00c81370ce2002400985cf09f601f400a801f0b462f0410f800c802b) (q (ReplayFast.packedGroup 1 0xe029833100020cec0028003006a00844e28a08800700140a28042800300044648001138a00042e98047001200140078001004e13fc00580030fd6) (ReplayFast.packedGroup 0 0x3a00040018509003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22339 : (runProg 6 (evenMask 217) (s22339,get4 s22339 0) p22339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h84 h94 h96 h100 h110 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z5321,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z7056,Z1905,Z1905⟩,(R u127 Z2859 127)⟩,⟨⟨Z292,Z4793,Z292,Z292⟩,⟨Z1088,Z5484,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7339,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3254 127)⟩,⟨⟨Z469,(R Z4919 u84 84),Z469,Z469⟩,⟨(R (R Z1339 u94 94) u122 122),Z5799,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u100 Z2283 100),Z7678,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3619⟩,⟨⟨Z628,(R Z5113 u84 84),Z628,Z628⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6806,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2541 121),Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,Z5377,Z910,Z910⟩,⟨(R (R Z1949 u46 46) u54 54),Z7194,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2914⟩,⟨⟨(R u71 Z325 71),Z4819,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5543,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),Z7389,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3351⟩,⟨⟨Z491,Z5019,Z491,Z491⟩,⟨Z1387,Z5850,Z1387,Z1387⟩,⟨Z2334,Z7798,Z2334,Z2334⟩,Z3677⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5157 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1717,Z6892,Z1717,Z1717⟩,(R u116 Z2602 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z5401,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2007 71),Z7244,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z344 7),Z4865,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1193 32),Z5713,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2219,Z7463,Z2219,Z2219⟩,Z3425⟩,⟨⟨Z544,(R Z5066 u84 84),Z544,Z544⟩,⟨(R u28 Z1409 28),Z6335,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,Z7831,Z2402,Z2402⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5181 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z6934,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2651,Z4042⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4763 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1053,Z5462,Z1053,Z1053⟩,⟨(R u100 Z2057 100),Z7286,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u65 Z418 65),Z4886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5764,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z7567,Z2248,Z2248⟩,Z3505⟩,⟨⟨Z576,(R Z5091 u84 84),Z576,Z576⟩,⟨Z1553,Z6743,Z1553,Z1553⟩,Z2461,Z3783⟩,⟨⟨Z791,Z5270,Z791,Z791⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7017,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R Z2740 u54 54),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4356,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z868,Z5325,Z868,Z868⟩,⟨Z1919,Z7173,Z1919,Z1919⟩,(R u127 Z2866 127)⟩,⟨⟨Z298,Z4797,Z298,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z5490,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z7349,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z478,Z4942,Z478,Z478⟩,⟨(R u28 Z1346 28),Z5812,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2288 100),Z7714,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3635⟩,⟨⟨Z644,(R Z5141 u84 84),Z644,Z644⟩,⟨(R u1 Z1672 1),Z6814,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),Z3841⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z914 u84 84),Z5382,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1973 u118 118),Z7199,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z330 71),Z4851,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5552,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2175 110),Z7418,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3372⟩,⟨⟨Z514,Z5040,Z514,Z514⟩,⟨(R Z1391 u92 92),Z5864,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7808,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3692⟩,⟨⟨Z689,(R Z5163 u84 84),Z689,Z689⟩,⟨Z1732,Z6909,Z1732,Z1732⟩,Z2633,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4736,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),Z5412,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),Z7260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4870,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z5718,Z1212,Z1212⟩,⟨Z2228,Z7474,Z2228,Z2228⟩,Z3439⟩,⟨⟨(R u28 Z552 28),(R Z5074 u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1447,Z6497,Z1447,Z1447⟩,⟨(R u127 Z2433 127),Z7837,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3758⟩,⟨⟨(R u71 Z745 71),(R Z5190 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6941,Z1763,Z1763⟩,Z2658,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4773,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,Z5467,Z1062,Z1062⟩,⟨Z2064,Z7298,Z2064,Z2064⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z427 65),Z4891,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5770,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z7584,Z2255,Z2255⟩,Z3531⟩,⟨⟨Z585,(R Z5095 u84 84),Z585,Z585⟩,⟨(R Z1579 u63 63),Z6756,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2477 u46 46) u64 64),Z3789⟩,⟨⟨(R Z805 u96 96),Z5285,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7028,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2761,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5336,Z882,Z882⟩,⟨Z1923,Z7180,Z1923,Z1923⟩,Z2878⟩,⟨⟨(R u7 Z316 7),Z4805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5497,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z7377,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z482,Z4948,Z482,Z482⟩,⟨(R u28 Z1351 28),Z5826,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2316 u46 46),Z7723,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3645⟩,⟨⟨Z650,(R Z5148 u84 84),Z650,Z650⟩,⟨(R u65 Z1695 65),Z6834,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2560,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4628,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5388,Z940,Z940⟩,⟨(R u7 Z1986 7),Z7222,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z334,Z4856,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5562,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z7439,Z2189,Z2189⟩,Z3382⟩,⟨⟨Z522,Z5054,Z522,Z522⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6059,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7818,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3710⟩,⟨⟨(R u7 Z710 7),(R Z5169 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),Z6919,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u116 Z2640 116),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4752 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z5423,Z982,Z982⟩,⟨Z2030,Z7266,Z2030,Z2030⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z368 71),Z4876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),Z5736,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2238,Z7482,Z2238,Z2238⟩,Z3456⟩,⟨⟨(R u28 Z558 28),(R Z5080 u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1472 u30 30),Z6587,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2439 127),Z7847,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),Z5208,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),Z6960,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 (R u100 Z2698 100) 116),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z5471,Z1072,Z1072⟩,⟨(R u100 Z2073 100),Z7303,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z440,Z4899,Z440,Z440⟩,⟨(R u121 Z1279 121),Z5781,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2270 100),Z7613,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3589⟩,⟨⟨(R Z596 u92 92),(R Z5099 u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u127 Z1595 127),Z6761,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u110 Z2484 110),Z3806⟩,⟨⟨(R Z810 u96 96),Z5301,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7038,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R (R Z2770 u118 118) u125 125),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z5369,Z899,Z899⟩,⟨Z1931,Z7189,Z1931,Z1931⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4809,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5506,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2151,Z7382,Z2151,Z2151⟩,Z3326⟩,⟨⟨Z487,Z4975,Z487,Z487⟩,⟨Z1381,Z5835,Z1381,Z1381⟩,⟨(R u110 Z2323 110),Z7777,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3663⟩,⟨⟨Z654,(R Z5152 u84 84),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2585 u54 54),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,Z5397,Z961,Z961⟩,⟨(R u7 Z1993 7),Z7240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z339 7),Z4861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z7456,Z2207,Z2207⟩,Z3390⟩,⟨⟨Z535,(R Z5062 u84 84),Z535,Z535⟩,⟨(R u28 Z1404 28),Z6133,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7823,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3719⟩,⟨⟨(R u7 Z720 7),(R Z5175 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6926,Z1746,Z1746⟩,(R u116 Z2645 116),Z4008⟩⟩,⟨⟨⟨Z141,(R Z4759 u84 84),Z141,Z141⟩,⟨Z1023,Z5455,Z1023,Z1023⟩,⟨Z2050,Z7274,Z2050,Z2050⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,Z4881,Z387,Z387⟩,⟨Z1235,Z5750,Z1235,Z1235⟩,⟨Z2242,Z7496,Z2242,Z2242⟩,Z3489⟩,⟨⟨(R u28 Z566 28),(R Z5084 u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6726,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u127 Z2446 127),Z3776⟩,⟨⟨(R u32 Z774 32),Z5233,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1796 100),Z6976,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 (R u100 Z2706 100) 116),(R Z4148 u84 84)⟩⟩,⟨⟨⟨Z269,Z4785,Z269,Z269⟩,⟨Z1076,Z5477,Z1076,Z1076⟩,⟨Z2080,Z7328,Z2080,Z2080⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z456,(R Z4906 u84 84),Z456,Z456⟩,⟨(R Z1313 u30 30),Z5789,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u100 Z2276 100),Z7668,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3613⟩,⟨⟨Z602,(R Z5106 u84 84),Z602,Z602⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6793,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2512 57),Z3828⟩,⟨⟨(R u65 Z845 65),Z5317,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z7045,Z1885,Z1885⟩,Z2852,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4340,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z7059,Z1909,Z1909⟩,(R u127 Z2860 127)⟩,⟨⟨Z294,Z4794,Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),Z5485,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z7342,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 Z3255 127)⟩,⟨⟨Z470,Z4921,Z470,Z470⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5800,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2285 100),Z7700,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3620⟩,⟨⟨Z631,(R Z5138 u84 84),Z631,Z631⟩,⟨Z1659,Z6807,Z1659,Z1659⟩,(R u121 Z2542 121),Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4554,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z911 u84 84),Z5378,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7195,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z326 71),Z4822,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5544,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z7391,Z2166,Z2166⟩,Z3352⟩,⟨⟨Z492,Z5027,Z492,Z492⟩,⟨(R Z1388 u92 92),Z5855,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2336,Z7799,Z2336,Z2336⟩,Z3689⟩,⟨⟨Z679,(R Z5158 u84 84),Z679,Z679⟩,⟨Z1720,Z6901,Z1720,Z1720⟩,(R (R Z2611 u118 118) u122 122),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4733 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5404,Z971,Z971⟩,⟨(R u71 Z2012 71),Z7247,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),Z4866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,Z5714,Z1195,Z1195⟩,⟨Z2220,Z7467,Z2220,Z2220⟩,Z3427⟩,⟨⟨Z545,(R Z5070 u84 84),Z545,Z545⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6359,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2405,Z7833,Z2405,Z2405⟩,Z3738⟩,⟨⟨(R u71 Z739 71),(R Z5185 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z6937,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2652,Z4044⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4765 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1054,Z5464,Z1054,Z1054⟩,⟨Z2059,Z7294,Z2059,Z2059⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),Z4887,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z7573,Z2249,Z2249⟩,Z3509⟩,⟨⟨Z579,(R Z5092 u84 84),Z579,Z579⟩,⟨(R u32 Z1554 32),Z6749,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2463,Z3784⟩,⟨⟨Z795,Z5273,Z795,Z795⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7021,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R Z2741 u54 54),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4360,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z5329,Z875,Z875⟩,⟨Z1920,Z7175,Z1920,Z1920⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z302 7),Z4802,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,Z5492,Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z7370,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z479,Z4945,Z479,Z479⟩,⟨(R u28 Z1347 28),Z5814,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2291,Z7715,Z2291,Z2291⟩,Z3637⟩,⟨⟨Z646,(R Z5144 u84 84),Z646,Z646⟩,⟨(R u65 Z1689 65),Z6817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2550 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z916 u84 84),Z5383,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1977,Z7201,Z1977,Z1977⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z331 71),Z4852,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5557,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z7419,Z2177,Z2177⟩,Z3373⟩,⟨⟨Z515,Z5045,Z515,Z515⟩,⟨(R Z1392 u92 92),Z5869,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7809,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3696⟩,⟨⟨(R u110 Z696 110),(R Z5165 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1734 u36 36),Z6910,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2634 u52 52),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z5413,Z976,Z976⟩,⟨(R u71 Z2022 71),Z7261,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z365 71),Z4871,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z5723,Z1224,Z1224⟩,⟨Z2233,Z7478,Z2233,Z2233⟩,Z3443⟩,⟨⟨Z553,(R Z5077 u84 84),Z553,Z553⟩,⟨Z1461,Z6513,Z1461,Z1461⟩,⟨Z2434,Z7839,Z2434,Z2434⟩,Z3759⟩,⟨⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z6942,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2665,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4774,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,Z5468,Z1064,Z1064⟩,⟨(R u100 Z2068 100),Z7300,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z428 65),Z4892,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5771,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z7587,Z2258,Z2258⟩,Z3534⟩,⟨⟨Z587,(R Z5096 u84 84),Z587,Z587⟩,⟨Z1591,Z6757,Z1591,Z1591⟩,(R (R Z2478 u46 46) u64 64),Z3801⟩,⟨⟨(R Z807 u96 96),Z5290,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7030,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R Z2766 u118 118) u125 125),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,Z5338,Z888,Z888⟩,⟨Z1924,Z7181,Z1924,Z1924⟩,Z2888⟩,⟨⟨(R u7 Z317 7),Z4806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z5501,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z7378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z483,Z4950,Z483,Z483⟩,⟨Z1358,Z5830,Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z7726,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3647⟩,⟨⟨Z651,(R Z5149 u84 84),Z651,Z651⟩,⟨(R u65 Z1698 65),Z6835,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2570,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,Z5390,Z942,Z942⟩,⟨(R u7 Z1987 7),Z7223,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z336 7),Z4857,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5564,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z7440,Z2194,Z2194⟩,Z3384⟩,⟨⟨Z525,(R Z5057 u84 84),Z525,Z525⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6065,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7819,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3712⟩,⟨⟨(R u7 Z713 7),(R Z5170 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z6920,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u116 Z2642 116),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4753 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),Z5424,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2038,Z7267,Z2038,Z2038⟩,Z3018⟩,⟨⟨(R u71 Z369 71),Z4877,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u96 96),Z5741,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2239,Z7485,Z2239,Z2239⟩,Z3458⟩,⟨⟨(R u28 Z560 28),(R Z5081 u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1484,Z6675,Z1484,Z1484⟩,⟨(R u127 Z2441 127),Z7850,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3763⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R u100 Z1792 100),Z6965,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 (R u100 Z2700 100) 116),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,Z5474,Z1073,Z1073⟩,⟨(R u100 Z2074 100),Z7304,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3071⟩,⟨⟨Z450,Z4901,Z450,Z450⟩,⟨(R u121 Z1280 121),Z5783,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,Z7636,Z2272,Z2272⟩,Z3595⟩,⟨⟨(R Z597 u92 92),(R Z5100 u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u127 Z1597 127),Z6763,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2505 u128 128),Z3823⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1866 100),Z7040,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2825,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5371,Z907,Z907⟩,⟨Z1937,Z7190,Z1937,Z1937⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4810,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5532,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2157 u46 46),Z7383,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3333⟩,⟨⟨Z488,Z4977,Z488,Z488⟩,⟨Z1384,Z5841,Z1384,Z1384⟩,⟨(R u110 Z2325 110),Z7783,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3665⟩,⟨⟨Z657,(R Z5153 u84 84),Z657,Z657⟩,⟨(R u65 Z1704 65),Z6864,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2586 u52 52) u54 54),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z5398,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z7241,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z341 7),Z4862,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5582,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z7457,Z2208,Z2208⟩,Z3415⟩,⟨⟨Z540,(R Z5063 u84 84),Z540,Z540⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6257,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7824,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5176 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z6927,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u116 Z2646 116),Z4020⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4760 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1030,Z5456,Z1030,Z1030⟩,⟨(R Z2052 u36 36),Z7278,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),Z4883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5754,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z7497,Z2243,Z2243⟩,Z3495⟩,⟨⟨Z568,(R Z5085 u84 84),Z568,Z568⟩,⟨(R (R Z1496 u94 94) u125 125),Z6731,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2449,Z3778⟩,⟨⟨(R u32 Z777 32),Z5266,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1799 100),Z6978,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 (R u100 Z2709 100) 116),(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z270,Z4788,Z270,Z270⟩,⟨Z1077,Z5479,Z1077,Z1077⟩,⟨Z2083,Z7332,Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z459,(R Z4914 u84 84),Z459,Z459⟩,⟨Z1322,Z5794,Z1322,Z1322⟩,⟨(R u100 Z2277 100),Z7669,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3614⟩,⟨⟨Z605,(R Z5107 u84 84),Z605,Z605⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6795,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2518 57),Z3829⟩,⟨⟨(R u65 Z847 65),Z5318,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z7046,Z1894,Z1894⟩,(R u127 Z2853 127),Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4342,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5323,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z7070,Z1911,Z1911⟩,(R u127 Z2862 127)⟩,⟨⟨Z295,Z4795,Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),Z5486,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z7346,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 Z3256 127)⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨Z1341,Z5805,Z1341,Z1341⟩,⟨(R u100 Z2286 100),Z7708,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3632⟩,⟨⟨Z635,(R Z5139 u84 84),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6812,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2544 121),Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4562,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z912 u84 84),Z5379,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1957,Z7197,Z1957,Z1957⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4849,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5547,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2169 110),Z7392,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3353⟩,⟨⟨Z493,Z5034,Z493,Z493⟩,⟨(R Z1389 u92 92),Z5858,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,Z7802,Z2339,Z2339⟩,Z3690⟩,⟨⟨Z683,(R Z5159 u84 84),Z683,Z683⟩,⟨Z1729,Z6902,Z1729,Z1729⟩,Z2613,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4734,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z972 28),Z5406,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2016 71),Z7257,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z362 71),Z4868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1197 32),Z5715,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2222,Z7469,Z2222,Z2222⟩,Z3430⟩,⟨⟨Z546,(R Z5071 u84 84),Z546,Z546⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6435,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2408,Z7834,Z2408,Z2408⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R Z5187 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z6938,Z1757,Z1757⟩,Z2656,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5465,Z1056,Z1056⟩,⟨(R u100 Z2061 100),Z7295,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),Z4889,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5768,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z7582,Z2252,Z2252⟩,Z3527⟩,⟨⟨Z581,(R Z5093 u84 84),Z581,Z581⟩,⟨(R u32 Z1555 32),Z6751,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2472,Z3786⟩,⟨⟨Z797,Z5275,Z797,Z797⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7023,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R Z2744 u54 54),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4361,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z5330,Z877,Z877⟩,⟨Z1921,Z7177,Z1921,Z1921⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z305 7),Z4803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z7372,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z480,Z4946,Z480,Z480⟩,⟨(R u28 Z1348 28),Z5819,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2295,Z7717,Z2295,Z2295⟩,Z3642⟩,⟨⟨Z647,(R Z5145 u84 84),Z647,Z647⟩,⟨(R u65 Z1692 65),Z6818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2551 121),Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5385,Z917,Z917⟩,⟨(R u7 Z1981 7),Z7219,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z332 71),Z4853,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5560,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2180 110),Z7436,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3375⟩,⟨⟨Z518,Z5049,Z518,Z518⟩,⟨Z1393,Z6015,Z1393,Z1393⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7811,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3707⟩,⟨⟨(R Z699 u94 94),(R Z5166 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1735 u36 36),Z6911,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2635 u52 52),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4748,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),Z5415,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2023 71),Z7264,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4872,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5727,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2236,Z7479,Z2236,Z2236⟩,Z3445⟩,⟨⟨(R u28 Z554 28),(R Z5078 u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1469 u30 30),Z6515,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2435 127),Z7843,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3760⟩,⟨⟨(R u71 Z748 71),Z5201,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),Z6945,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 Z2693 116),Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z5469,Z1067,Z1067⟩,⟨(R u100 Z2069 100),Z7301,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z430 65),Z4895,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z7601,Z2261,Z2261⟩,Z3564⟩,⟨⟨(R Z593 u92 92),(R Z5097 u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u127 Z1592 127),Z6759,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2480 u46 46) u64 64),Z3803⟩,⟨⟨(R Z808 u96 96),Z5292,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7033,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R (R Z2767 u118 118) u125 125),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5363,Z895,Z895⟩,⟨Z1925,Z7183,Z1925,Z1925⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z318 71),Z4807,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5503,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2131,Z7379,Z2131,Z2131⟩,Z3319⟩,⟨⟨Z485,Z4959,Z485,Z485⟩,⟨Z1378,Z5832,Z1378,Z1378⟩,⟨(R Z2319 u46 46),Z7727,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3649⟩,⟨⟨Z652,(R Z5150 u84 84),Z652,Z652⟩,⟨(R u65 Z1700 65),Z6838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2581 u52 52) u54 54),Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z5393,Z954,Z954⟩,⟨(R u7 Z1990 7),Z7227,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z337 7),Z4859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z7441,Z2196,Z2196⟩,Z3385⟩,⟨⟨Z526,(R Z5058 u84 84),Z526,Z526⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6111,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7820,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5172 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),Z6923,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u116 Z2643 116),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4757 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),Z5425,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z7272,Z2044,Z2044⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z370 71),Z4879,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5745,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2240,Z7487,Z2240,Z2240⟩,Z3471⟩,⟨⟨(R u28 Z563 28),(R Z5082 u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1485,Z6723,Z1485,Z1485⟩,(R u127 Z2443 127),Z3764⟩,⟨⟨(R u32 Z770 32),Z5215,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1793 100),Z6971,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 Z2703 116),(R Z4132 u84 84)⟩⟩,⟨⟨⟨Z247,Z4782,Z247,Z247⟩,⟨Z1074,Z5475,Z1074,Z1074⟩,⟨(R u100 Z2075 100),Z7306,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z452,(R Z4904 u84 84),Z452,Z452⟩,⟨Z1288,Z5784,Z1288,Z1288⟩,⟨(R u100 Z2273 100),Z7639,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3596⟩,⟨⟨(R Z598 u92 92),(R Z5104 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u127 Z1598 127),Z6788,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2507,Z3826⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z7042,Z1871,Z1871⟩,Z2826,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5373,Z908,Z908⟩,⟨(R (R Z1945 u46 46) u54 54),Z7191,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4811,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5534,Z1129,Z1129⟩,⟨(R Z2159 u46 46),Z7384,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3335⟩,⟨⟨Z489,Z5010,Z489,Z489⟩,⟨Z1385,Z5845,Z1385,Z1385⟩,⟨(R u110 Z2330 110),Z7790,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3670⟩,⟨⟨Z663,(R Z5154 u84 84),Z663,Z663⟩,⟨Z1706,Z6869,Z1706,Z1706⟩,(R u116 Z2590 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z5399,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z7242,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z342 7),Z4863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5584,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,Z7458,Z2212,Z2212⟩,Z3422⟩,⟨⟨Z541,(R Z5064 u84 84),Z541,Z541⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6305,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u110 Z2396 110),Z7826,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R Z5178 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),Z6928,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u116 Z2648 116),Z4028⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4761 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1032,Z5457,Z1032,Z1032⟩,⟨(R Z2053 u36 36),Z7279,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),Z4884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5758,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z7508,Z2245,Z2245⟩,Z3498⟩,⟨⟨Z573,(R Z5086 u84 84),Z573,Z573⟩,⟨(R (R Z1497 u94 94) u125 125),Z6733,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2454,Z3780⟩,⟨⟨Z780,Z5268,Z780,Z780⟩,⟨Z1817,Z6985,Z1817,Z1817⟩,(R u116 (R Z2714 u84 84) 116),(R Z4156 u84 84)⟩⟩,⟨⟨⟨Z271,Z4789,Z271,Z271⟩,⟨Z1079,Z5481,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z7336,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z460,(R Z4915 u84 84),Z460,Z460⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5796,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2278,Z7672,Z2278,Z2278⟩,Z3615⟩,⟨⟨Z609,(R Z5108 u84 84),Z609,Z609⟩,⟨(R u32 Z1614 32),Z6801,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2535 121),Z3830⟩,⟨⟨(R u65 Z849 65),Z5319,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z7048,Z1900,Z1900⟩,Z2855,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4344,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5324,Z864,Z864⟩,⟨Z1914,Z7073,Z1914,Z1914⟩,(R u127 Z2865 127)⟩,⟨⟨Z297,Z4796,Z297,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),Z5488,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z7348,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3257 127)⟩,⟨⟨Z476,Z4931,Z476,Z476⟩,⟨(R u28 Z1342 28),Z5809,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2287,Z7713,Z2287,Z2287⟩,Z3633⟩,⟨⟨Z641,(R Z5140 u84 84),Z641,Z641⟩,⟨(R u1 Z1666 1),Z6813,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z5380,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u110 Z1965 110),Z7198,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z329 71),Z4850,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5549,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z7394,Z2171,Z2171⟩,Z3357⟩,⟨⟨Z503,Z5039,Z503,Z503⟩,⟨(R Z1390 u92 92),Z5860,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2347 u125 125),Z7804,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3691⟩,⟨⟨(R u110 Z685 110),(R Z5160 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1730,Z6906,Z1730,Z1730⟩,Z2632,Z3878⟩⟩,⟨⟨⟨Z87,Z4735,Z87,Z87⟩,⟨Z973,Z5410,Z973,Z973⟩,⟨(R u71 Z2018 71),Z7258,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z4869,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1200 32),Z5717,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2226,Z7473,Z2226,Z2226⟩,Z3433⟩,⟨⟨(R u28 Z549 28),(R Z5073 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6469,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2432,Z7836,Z2432,Z2432⟩,Z3756⟩,⟨⟨(R u71 Z742 71),(R Z5188 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6940,Z1758,Z1758⟩,Z2657,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4768,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5466,Z1058,Z1058⟩,⟨(R u100 Z2062 100),Z7296,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z424 65),Z4890,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5769,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z7583,Z2254,Z2254⟩,Z3528⟩,⟨⟨Z583,(R Z5094 u84 84),Z583,Z583⟩,⟨(R u32 Z1556 32),Z6755,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R (R Z2475 u46 46) u64 64),Z3787⟩,⟨⟨Z802,Z5278,Z802,Z802⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7027,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2758,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,Z5332,Z879,Z879⟩,⟨Z1922,Z7179,Z1922,Z1922⟩,Z2874⟩,⟨⟨(R u7 Z314 7),Z4804,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z7376,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z481,Z4947,Z481,Z481⟩,⟨(R u28 Z1349 28),Z5821,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,Z7719,Z2310,Z2310⟩,Z3644⟩,⟨⟨Z649,(R Z5146 u84 84),Z649,Z649⟩,⟨(R u65 Z1694 65),Z6833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2556,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5386,Z926,Z926⟩,⟨(R u7 Z1984 7),Z7220,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z333 71),Z4855,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5561,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),Z7437,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3380⟩,⟨⟨Z519,Z5052,Z519,Z519⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6057,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7814,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3708⟩,⟨⟨(R u7 Z707 7),(R Z5168 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),Z6912,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2637 u52 52),(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),Z5422,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2024,Z7265,Z2024,Z2024⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z367 71),Z4874,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5730,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2237,Z7480,Z2237,Z2237⟩,Z3447⟩,⟨⟨(R u28 Z556 28),(R Z5079 u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1470 u30 30),Z6519,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2437 127),Z7845,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3761⟩,⟨⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),Z6955,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u116 (R u100 Z2695 100) 116),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4777,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5470,Z1070,Z1070⟩,⟨Z2072,Z7302,Z2072,Z2072⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z431 65),Z4898,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u36 36),Z7607,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3566⟩,⟨⟨(R Z595 u92 92),(R Z5098 u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u127 Z1594 127),Z6760,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u110 Z2482 110),Z3805⟩,⟨⟨(R Z809 u96 96),Z5296,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7037,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R Z2769 u118 118) u125 125),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4400,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5366,Z897,Z897⟩,⟨Z1928,Z7187,Z1928,Z1928⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4808,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5504,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2145,Z7380,Z2145,Z2145⟩,Z3321⟩,⟨⟨Z486,Z4964,Z486,Z486⟩,⟨Z1379,Z5833,Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z7729,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3651⟩,⟨⟨Z653,(R Z5151 u84 84),Z653,Z653⟩,⟨(R u65 Z1701 65),Z6857,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2582 u52 52) u54 54),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5395,Z958,Z958⟩,⟨(R u7 Z1992 7),Z7239,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z338 7),Z4860,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5575,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z7443,Z2198,Z2198⟩,Z3386⟩,⟨⟨Z529,(R Z5059 u84 84),Z529,Z529⟩,⟨(R u28 Z1403 28),Z6127,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7822,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R Z5174 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6925,Z1744,Z1744⟩,(R u116 Z2644 116),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z993 u52 52),Z5429,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2046,Z7273,Z2046,Z2046⟩,(R u57 Z3021 57)⟩,⟨⟨Z386,Z4880,Z386,Z386⟩,⟨(R (R Z1234 u84 84) u96 96),Z5748,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2241,Z7490,Z2241,Z2241⟩,Z3472⟩,⟨⟨(R u28 Z565 28),(R Z5083 u84 84),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1487,Z6725,Z1487,Z1487⟩,(R u127 Z2444 127),Z3775⟩,⟨⟨Z771,Z5220,Z771,Z771⟩,⟨(R u100 Z1794 100),Z6975,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u116 (R u100 Z2704 100) 116),(R Z4147 u84 84)⟩⟩,⟨⟨⟨Z267,Z4784,Z267,Z267⟩,⟨Z1075,Z5476,Z1075,Z1075⟩,⟨Z2076,Z7321,Z2076,Z2076⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z453,(R Z4905 u84 84),Z453,Z453⟩,⟨(R u28 Z1302 28),Z5786,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2275,Z7660,Z2275,Z2275⟩,Z3611⟩,⟨⟨Z599,(R Z5105 u84 84),Z599,Z599⟩,⟨(R Z1600 u96 96),Z6789,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 Z2509 57),Z3827⟩,⟨⟨(R u65 Z843 65),Z5316,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z7044,Z1879,Z1879⟩,Z2832,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z5375,Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),Z7193,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z324 71),Z4818,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5540,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),Z7388,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3341⟩,⟨⟨Z490,Z5016,Z490,Z490⟩,⟨Z1386,Z5848,Z1386,Z1386⟩,⟨Z2332,Z7793,Z2332,Z2332⟩,Z3675⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5155 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z6889,Z1712,Z1712⟩,Z2596,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z5400,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z7243,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z343 7),Z4864,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5709,Z1182,Z1182⟩,⟨Z2216,Z7462,Z2216,Z2216⟩,Z3424⟩,⟨⟨Z543,(R Z5065 u84 84),Z543,Z543⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6307,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2401,Z7829,Z2401,Z2401⟩,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5180 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z6931,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2649 116),Z4036⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4762 u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1051,Z5459,Z1051,Z1051⟩,⟨(R Z2055 u36 36),Z7283,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z415 65),Z4885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5759,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2246,Z7518,Z2246,Z2246⟩,Z3503⟩,⟨⟨Z574,(R Z5088 u84 84),Z574,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),Z6739,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2459,Z3782⟩,⟨⟨Z785,Z5269,Z785,Z785⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6988,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2735,(R Z4159 u84 84)⟩⟩,⟨⟨⟨Z289,Z4792,Z289,Z289⟩,⟨Z1082,Z5482,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7338,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z461,(R Z4918 u84 84),Z461,Z461⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5798,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2282 100),Z7674,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3616⟩,⟨⟨Z620,(R Z5111 u84 84),Z620,Z620⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6802,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2538 121),Z3831⟩,⟨⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z7055,Z1903,Z1903⟩,(R u127 Z2856 127),Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22339 ok22339)
