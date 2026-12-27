import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043618171436002656284) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1117018060370149476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3318163)) (node (node (lf 106507) (lf 12885934144) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 1130496974890811412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 738671709728833556) (lf 1761367) (lf 1761367)) (lf 3309887)) (node (node (lf 14161191059) (lf 954862084163272756) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 1130512369127571492) (lf 66524816023605) (lf 66524816023605)) (node (lf 61029942616135) (lf 909823886718533664) (lf 61029942616135) (lf 61029942616135)) (lf 10470121500)) (node (node (lf 18143888236557) (lf 1116998268758081600) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 138001997496390) (lf 55531042054213) (lf 55531042054213)) (node (lf 7583965233) (lf 1071965570348154950) (lf 7583965233) (lf 7583965233)) (lf 954868679756480523))) (node (node (node (lf 1138823) (lf 9150539909450900865052) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1130488177992351752) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 6272586616372495335436) (lf 112713499443340) (lf 112713499443340)) (lf 3260687)) (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 137998775877654) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 693636808134836246) (lf 2040023) (lf 2040023)) (lf 3244369)) (node (node (lf 117108525670533) (lf 9150449853951027707962) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078634) (lf 134701315129382) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500755045) (lf 1071965570347876384) (lf 66527500755045) (lf 66527500755045)) (lf 11543085067)) (node (node (lf 4228112411) (lf 9150666034429723279432) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 7231754255613330292744) (lf 125908377182341) (lf 125908377182341)) (lf 2007267) (lf 109958276907019))) (node (node (node (lf 1409392645) (lf 116559775957036) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1130514566271811592) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 7231952416195958210572) (lf 1958095) (lf 1958095)) (lf 3309861)) (node (node (lf 1695889) (lf 16643981418) (lf 1695889) (lf 1695889)) (node (lf 11363446580124630417428) (lf 1130494776270176282) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1794263) (lf 7305703369191469744150) (lf 1794263) (lf 1794263)) (lf 3391845)) (node (node (lf 1543675913) (lf 8855473085556978401338) (lf 1543675913) (lf 1543675913)) (node (lf 12819325087) (lf 1130534359763107882) (lf 12819325087) (lf 12819325087)) (node (lf 1630361895557480490) (lf 828753597881057318) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1106026)) (node (node (lf 11476967587) (lf 9150548947436481200212) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 7305586267904576503816) (lf 127008023060679) (lf 127008023060679)) (lf 2007221) (lf 1080983766665396314))) (node (node (node (lf 188423) (lf 105565599039546) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1103483073171226636) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 6272586620770541846548) (lf 14698602707) (lf 14698602707)) (lf 3178801)) (node (node (lf 2214731785) (lf 1035922479409578028) (lf 2214731785) (lf 2214731785)) (node (lf 16577454265) (lf 134702522892320) (lf 16577454265) (lf 16577454265)) (node (lf 15504007331) (lf 765696601867157530) (lf 15504007331) (lf 15504007331)) (lf 3342703)) (node (node (lf 85232590957989897410068490) (lf 7896161332227578953792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 134702523088952) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324303) (lf 882806689014251576) (lf 69826438324303) (lf 69826438324303)) (lf 94565113888779)) (node (node (lf 99517413499013) (lf 1026938371241181270) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 828737103596027912) (lf 44535120437257) (lf 44535120437257)) (lf 2056379) (lf 136348771008632)))) (node (node (node (node (lf 155659) (lf 8043645193033766928412) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 9150666050922397696102) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982156300426) (lf 6789068428839538032652) (lf 981897982156300426) (lf 981897982156300426)) (lf 3227913)) (node (node (lf 1155211) (lf 126457259802696) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1130507970007253012) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761479) (lf 7453277320681902964756) (lf 1761479) (lf 1761479)) (lf 3162439)) (node (node (lf 12013756563) (lf 9150548929844295155764) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 134701181108260) (lf 16711622837) (lf 16711622837)) (node (lf 131407143526599) (lf 101160438923296) (lf 131407143526599) (lf 131407143526599)) (lf 864776894657298439)) (node (node (lf 1279038238836817932) (lf 1116998269160849472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342723) (lf 134703731048522) (lf 112713432342723) (lf 112713432342723)) (lf 132507124990128) (lf 105560230330379))) (node (node (node (lf 1204363) (lf 981870487788011548) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1130493675550572552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 765688905285763084) (lf 1695823) (lf 1695823)) (lf 3277079)) (node (node (lf 7526974222789667537028) (lf 131956025983066) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550840499) (lf 1130496975025029142) (lf 12550840499) (lf 12550840499)) (node (lf 2040009) (lf 792716001010778134) (lf 2040009) (lf 2040009)) (lf 3391829)) (node (node (lf 954848892909928580) (lf 918836585679126586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1130534359494672422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755017) (lf 130849266335776) (lf 66527500755017) (lf 66527500755017)) (lf 12482723847)) (node (node (lf 1302683) (lf 954875279644983372) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 5682263782215928414216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023635) (lf 981896878281670732))) (node (node (node (lf 4630814725) (lf 11543593004) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 137997836943368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 8781478918390379118604) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260711)) (node (node (lf 1302663) (lf 16644030584) (lf 1302663) (lf 1302663)) (node (lf 101716973740181) (lf 1130507970409906202) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761439) (lf 7231952421693516349462) (lf 1761439) (lf 1761439)) (lf 3539301)) (node (node (lf 3825393673) (lf 9150666026733141884986) (lf 3825393673) (lf 3825393673)) (node (lf 35738356228129) (lf 1130514568956166192) (lf 35738356228129) (lf 35738356228129)) (node (lf 15906676941) (lf 828755795293700138) (lf 15906676941) (lf 15906676941)) (lf 16107266160)) (node (node (lf 12013854883) (lf 9150611997831264501844) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 792708304429383688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523800663) (lf 126450951569419))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1130514566540247052) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 693635711844433940) (lf 14698569875) (lf 14698569875)) (lf 3326257)) (node (node (lf 5436088337) (lf 1116987273641803820) (lf 5436088337) (lf 5436088337)) (node (lf 12013854871) (lf 138001997414432) (lf 12013854871) (lf 12013854871)) (node (lf 1603338648727339076) (lf 84667764310042) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3252619)) (node (node (lf 120407060603027) (lf 954868682575216704) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1130512370872401982) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235982) (lf 8781541992974418231352) (lf 131957436235982) (lf 131957436235982)) (lf 918833289358835764)) (node (node (lf 810742502000967812) (lf 1035947768177016922) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514274869385) (lf 7453367386077380771848) (lf 110514274869385) (lf 110514274869385)) (lf 8523735103) (lf 116558702215196)))) (node (node (node (node (lf 548883) (lf 864776898818342940) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 131949851967594) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 7453151215494289850380) (lf 44535388921925) (lf 44535388921925)) (lf 3195149)) (node (node (lf 1155085) (lf 116561923440716) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1130514567077117972) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 855765300040679444) (lf 14430036119) (lf 14430036119)) (lf 3342663)) (node (node (lf 3557007381) (lf 98964503085108) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 1103478676869480486) (lf 1531963) (lf 1531963)) (node (lf 135805726941351) (lf 104460584468512) (lf 135805726941351) (lf 135805726941351)) (lf 954848892238331932)) (node (node (lf 10537353356) (lf 981894677043822664) (lf 10537353356) (lf 10537353356)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 1116998270033264704))) (node (node (node (lf 1597587) (lf 1116978477548781596) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 1130500272620437512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 909804095509102604) (lf 5302214727) (lf 5302214727)) (lf 3277083)) (node (node (lf 253969) (lf 131956697071716) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 1130507970141470742) (lf 1466531) (lf 1466531)) (node (lf 190221619183642) (lf 891795194289324054) (lf 190221619183642) (lf 190221619183642)) (lf 3539285)) (node (node (lf 954862087519248516) (lf 9150548933142830039098) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732696719620923834398) (lf 1130504672948715562) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66528037642313) (lf 891802893152731172) (lf 66528037642313) (lf 66528037642313)) (lf 13690830859)) (node (node (lf 4362346525) (lf 981896877409255500) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 7231790284410349322248) (lf 56630687899719) (lf 56630687899719)) (lf 2056371) (lf 1080976068271767563))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130485979237498892) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1071933684510752780) (lf 1728595) (lf 1728595)) (lf 3260715)) (node (node (lf 1695903) (lf 9150449846254446313516) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319124) (lf 137999044706330) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1859683) (lf 882787995705966614) (lf 1859683) (lf 1859683)) (lf 3342697)) (node (node (lf 3825475593) (lf 8855337980866691924032) (lf 3825475593) (lf 3825475593)) (node (lf 4362477601) (lf 138000521297968) (lf 4362477601) (lf 4362477601)) (node (lf 1957999) (lf 828759095439196208) (lf 1957999) (lf 1957999)) (lf 1106046)) (node (node (lf 8338730055520019054755) (lf 1080980466318524500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 74772159660040) (lf 1646665) (lf 1646665)) (lf 2023655) (lf 131948912394251))) (node (node (node (lf 9740205138888510980100) (lf 112163071557696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 1130534357749841932) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 828743699054985236) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473717)) (node (node (lf 11879456905) (lf 1116987274044571692) (lf 11879456905) (lf 11879456905)) (node (lf 855785096216887446) (lf 16845176864) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 125909316706469) (lf 7453250302382673575962) (lf 125909316706469) (lf 125909316706469)) (lf 3473785)) (node (node (lf 120409073868947) (lf 981890278997311552) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1130534361105285182) (lf 14161600707) (lf 14161600707)) (node (lf 131407076245678) (lf 7453376426261984362564) (lf 131407076245678) (lf 131407076245678)) (lf 98965375664180)) (node (node (lf 1026919682631049348) (lf 1117012562409242714) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 891787499989942280) (lf 1663051) (lf 1663051)) (lf 1040449) (lf 10470015004)))) (node (node (node (node (lf 1138821) (lf 8855355975473992138780) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 1103463281693196296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 7231799293808627335180) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3326221)) (node (node (lf 81000834017446539126980612) (lf 13691240524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 137998642249748) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577650887) (lf 891794097059708948) (lf 16577650887) (lf 16577650887)) (lf 3490125)) (node (node (lf 99516339626131) (lf 8043645209526441345082) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414162721943142426) (lf 1130507971215212582) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846502) (lf 107759119400992) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116978477548142599)) (node (node (lf 2214846491) (lf 8855473093253559795784) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 138004682096720) (lf 125907571875973) (lf 125907571875973)) (lf 679987) (lf 954873077803057163))) (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1103489669972656136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 7453250294686092181516) (lf 1695947) (lf 1695947)) (lf 3178785)) (node (node (lf 81605370723245044590002182) (lf 131956831289446) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 134700241584150) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 6789140491931134230550) (lf 14698569883) (lf 14698569883)) (lf 3473755)) (node (node (lf 14429642899) (lf 9150566947541339553850) (lf 14429642899) (lf 14429642899)) (node (lf 106115691405471) (lf 1130514568553513002) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076604459) (lf 7231952430489609371686) (lf 61030076604459) (lf 61030076604459)) (lf 15301640203)) (node (node (lf 2617548835) (lf 1117004865827848268) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 675614713043927048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9224480056518695862450) (lf 1117009265149542484))) (node (node (node (lf 11074183301) (lf 12080463924) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1130494775330652172) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 6789077440436839301140) (lf 14430150867) (lf 14430150867)) (lf 3440941)) (node (node (lf 1140957193) (lf 9150539918246993887276) (lf 1140957193) (lf 1140957193)) (node (lf 12819308723) (lf 137999715434528) (lf 12819308723) (lf 12819308723)) (node (lf 15504023779) (lf 909809593470238742) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 50031738740763) (lf 918839884214009920) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567408) (lf 1103490772705525816) (lf 12953567408) (lf 12953567408)) (node (lf 69826572574823) (lf 1071953475720249392) (lf 69826572574823) (lf 69826572574823)) (lf 918828887084204043)) (node (node (lf 10773348923200854310916) (lf 1080980467258097748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 747672311913824264) (lf 57729796874311) (lf 57729796874311)) (lf 1693419988264484920) (lf 1117024658312331376))) (node (node (node (lf 109960357789828) (lf 125357211287616) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040583343) (lf 134700106776596) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 909808493555613716) (lf 14295916693) (lf 14295916693)) (lf 3391803)) (node (node (lf 1812127763) (lf 900818889976905780) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 1103478676735262756) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1099004218327990436) (lf 828753594659684384) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 8855464081656258527296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 134703328591940) (lf 1613893) (lf 1613893)) (node (lf 7584211025) (lf 107759119499332) (lf 7584211025) (lf 7584211025)) (lf 102263910383674)) (node (node (lf 1324114368627269638) (lf 1117012562812010586) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 58829979607107) (lf 1071931485487693832) (lf 58829979607107) (lf 58829979607107)) (lf 3187075) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 155653) (lf 837755299711893532) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1080990361923174502) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 6124985642184786214924) (lf 981897982156300482) (lf 981897982156300482)) (lf 3350935)) (node (node (lf 221195) (lf 112163608428616) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 1103478675661520916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761491) (lf 6789149498030877360148) (lf 1761491) (lf 1761491)) (lf 3350935)) (node (node (lf 10403111059) (lf 8855392017465150701620) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1130514568150859812) (lf 8120639541) (lf 8120639541)) (node (lf 61029942616103) (lf 96762392346656) (lf 61029942616103) (lf 61029942616103)) (lf 774704907143184412)) (node (node (lf 15944730714125) (lf 105561572851776) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 134703462809670) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192107185) (lf 130849266532432) (lf 132507192107185) (lf 132507192107185)) (lf 963875879145439243))) (node (node (node (lf 1204359) (lf 954848891365916700) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 134699301470216) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 7010456379322219577356) (lf 129756131049612) (lf 129756131049612)) (lf 3293455)) (node (node (lf 112711552835717) (lf 14362329174) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 1103472078725873686) (lf 3959857203) (lf 3959857203)) (node (lf 1745097) (lf 7010456384819777716246) (lf 1745097) (lf 1745097)) (lf 3293521)) (node (node (lf 117110136348821) (lf 864793391492759610) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078618) (lf 137999850012710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731273498697) (lf 111056043720736) (lf 57731273498697) (lf 57731273498697)) (lf 11543863340)) (node (node (lf 4228112407) (lf 1080973870188331080) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 7453115184498247565320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007219) (lf 1080973869248479243))) (node (node (node (lf 2483134469) (lf 119858310889516) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 134699301863432) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 7453313345080875483148) (lf 62127843418185) (lf 62127843418185)) (lf 3162407)) (node (node (lf 1302667) (lf 1032298) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 1130496975293464602) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794255) (lf 792716003158392854) (lf 1794255) (lf 1794255)) (lf 3424613)) (node (node (lf 3825393685) (lf 1035930177333149754) (lf 3825393685) (lf 3825393685)) (node (lf 864796144299262110) (lf 1130507971886301232) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175177957) (lf 8781478932684030279718) (lf 16175177957) (lf 16175177957)) (lf 1138794)) (node (node (lf 12013838499) (lf 963886876946251860) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 675614716265152520) (lf 127008023044291) (lf 127008023044291)) (lf 2023543) (lf 1035953265466703883))) (node (node (node (lf 319495) (lf 119859250413626) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1130507969470382092) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 7010456383720266088468) (lf 14430134467) (lf 14430134467)) (lf 3211569)) (node (node (lf 3288473609) (lf 8855473077860397006892) (lf 3288473609) (lf 3288473609)) (node (lf 12416508055) (lf 138001057775648) (lf 12416508055) (lf 12416508055)) (node (lf 1035953273856082082) (lf 855768595756744730) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3482023)) (node (node (lf 87421711769747) (lf 954868681233039424) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 138001057972280) (lf 5033730115) (lf 5033730115)) (node (lf 110620845065368920025317422) (lf 8781532985775163473976) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328989228)) (node (node (lf 125906229502117) (lf 1117010363385987158) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 828737105206640648) (lf 57729259970569) (lf 57729259970569)) (lf 2056429) (lf 94568469331996)))) (node (node (node (node (lf 286731) (lf 864776897476165660) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1080990362862747750) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981896882577490058) (lf 7010429357724455305228) (lf 981896882577490058) (lf 981896882577490058)) (lf 3293449)) (node (node (lf 1269899) (lf 131954818023496) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 1103489670777962516) (lf 132503030849709) (lf 132503030849709)) (node (lf 2023639) (lf 792714903646765076) (lf 2023639) (lf 2023639)) (lf 3211591)) (node (node (lf 14161240211) (lf 9150566944242804670516) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 1130534359360454692) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526567) (lf 101162049536032) (lf 131407143526567) (lf 131407143526567)) (lf 864776894657298443)) (node (node (lf 86322065875085) (lf 9150503904843137646664) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 138002265931850) (lf 125907571876035) (lf 125907571876035)) (lf 16175186096) (lf 105562445267008))) (node (node (node (lf 1335435) (lf 1035913683316555804) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458404) (lf 1130494775062216712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 792710503452639244) (lf 5436465227) (lf 5436465227)) (lf 3293463)) (node (node (lf 7527046280383705464964) (lf 136354072559706) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 1130500273559961622) (lf 12148170915) (lf 12148170915)) (node (lf 136353804878024) (lf 828744798566613014) (lf 136353804878024) (lf 136353804878024)) (lf 3424597)) (node (node (lf 954862087519248530) (lf 9150503897146556252218) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 1103478677137915946) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 130849266532384) (lf 66528037642341) (lf 66528037642341)) (lf 12886040640)) (node (node (lf 12819095703) (lf 9150548943038434689100) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 666607513789169672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023603) (lf 1035940071326973963))) (node (node (node (lf 9463472261) (lf 131952938975276) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 1130534357481406472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226540220432) (lf 7231979437793722482700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3309863)) (node (node (lf 1433735) (lf 9150395803058917769260) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 1130511268944838682) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602703) (lf 828744801788035094) (lf 14698602703) (lf 14698602703)) (lf 3178857)) (node (node (lf 2214764553) (lf 1080966173606936634) (lf 2214764553) (lf 2214764553)) (node (lf 35738356162593) (lf 134701986218032) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 828755796904312874) (lf 15906676909) (lf 15906676909)) (lf 16644104312)) (node (node (lf 15235080355) (lf 1035944469642133588) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 828737101985218568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712130791) (lf 1080990361923141643))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 134699570298892) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 747678904554356756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3375413)) (node (node (lf 5436219409) (lf 94566456573996) (lf 5436219409) (lf 5436219409)) (node (lf 12819161239) (lf 138002265882656) (lf 12819161239) (lf 12819161239)) (node (lf 1603338648727339044) (lf 6789149501329412243482) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375481)) (node (node (lf 120409073885339) (lf 8043744292016778559552) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1130514569895690302) (lf 14161584323) (lf 14161584323)) (node (lf 131957436235950) (lf 909828285167910968) (lf 131957436235950) (lf 131957436235950)) (lf 954862086377865268)) (node (node (lf 1026919682631049378) (lf 8855473103149164445786) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512009) (lf 882780299124572168) (lf 13490512009) (lf 13490512009)) (lf 1720444884563640382) (lf 117658213859356)))) (node (node (node (node (lf 548899) (lf 8486403079600620503068) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 136347898544234) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 666609716033650700) (lf 44535388921869) (lf 44535388921869)) (lf 3244301)) (node (node (lf 42334217805837) (lf 125358016593996) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 134700107169812) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650839) (lf 7453367392674450538516) (lf 16577650839) (lf 16577650839)) (lf 3195211)) (node (node (lf 5704491029) (lf 9150666023434607001652) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 1130500274633703462) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 891820483057057824) (lf 131407143297191) (lf 131407143297191)) (lf 981870490002604060)) (node (node (lf 86321998758028) (lf 981894678385999944) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840344261) (lf 16442523728) (lf 125907840344261) (lf 125907840344261)) (lf 974899) (lf 105562176995392))) (node (node (node (lf 1597603) (lf 85770363551772) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1103483072902791176) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 76971182915596) (lf 7449731147) (lf 7449731147)) (lf 3293467)) (node (node (lf 253959) (lf 136354743648356) (lf 253959) (lf 253959)) (node (lf 1466515) (lf 1130512368188047382) (lf 1466515) (lf 1466515)) (node (lf 190221619118106) (lf 82468741054486) (lf 190221619118106) (lf 190221619118106)) (lf 3359067)) (node (node (lf 1237015) (lf 8486484160886587736122) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 1130507971483648042) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13282160193960349040712) (lf 6789167522324991524902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 13691347020)) (node (node (lf 4362346513) (lf 9150611993433217990732) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859795) (lf 1035944469373550603))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1130488178260787212) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1071933684510949388) (lf 5839167571) (lf 5839167571)) (lf 3309867)) (node (node (lf 1695919) (lf 864785694911365164) (lf 1695919) (lf 1695919)) (node (lf 9002839869819446395028) (lf 137999044902938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6913040483) (lf 882787997316579350) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 1269787) (lf 9150485886046581620800) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1130534360165761072) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929895) (lf 8781478938181588418608) (lf 62129856929895) (lf 62129856929895)) (lf 1032203)) (node (node (lf 1351717) (lf 1117009263874359380) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 74773770272776) (lf 44535120453701) (lf 44535120453701)) (lf 2023639) (lf 136347495776267))) (node (node (node (lf 79174032212100) (lf 116561118134336) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 1103464382010146836) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 855765297221861396) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506485)) (node (node (lf 96766755176584) (lf 864790091615698996) (lf 96766755176584) (lf 96766755176584)) (node (lf 1107989974287270054) (lf 138004682096672) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 130307497435301) (lf 765696604417376282) (lf 130307497435301) (lf 130307497435301)) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 8855419045659984740416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 1130512371275055172) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 891820483728162884) (lf 1974385) (lf 1974385)) (lf 864793392365174842)) (node (node (lf 1368103) (lf 119855224012890) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 909801896888844296) (lf 50032947060803) (lf 50032947060803)) (lf 991345) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 1130484879457419272) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713566560397) (lf 7453160222693544607756) (lf 112713566560397) (lf 112713566560397)) (lf 3162383)) (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080961229026328720) (lf 1130534358286712852) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430036119) (lf 909808493958610964) (lf 14430036119) (lf 14430036119)) (lf 3539277)) (node (node (lf 117108525670547) (lf 8486367067296275890234) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 1130511269750145062) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108012517094375590) (lf 909835981346619424) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85770362912779)) (node (node (lf 2214846487) (lf 1035937873914544200) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 134706147213416) (lf 125908377247941) (lf 125908377247941)) (lf 1666396739890462770) (lf 981894679258415176))) (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 1130511267736879112) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 6789194529629104635916) (lf 16040714443) (lf 16040714443)) (lf 3277089)) (node (node (lf 1187979) (lf 136354877866086) (lf 1187979) (lf 1187979)) (node (lf 31339638464533) (lf 1130534358420930582) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698504347) (lf 6789149499130388987926) (lf 14698504347) (lf 14698504347)) (lf 3318163)) (node (node (lf 14429708439) (lf 981886981804605498) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 138000118448170) (lf 12953575599) (lf 12953575599)) (node (lf 1630363545429098570) (lf 7305739406784581795878) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15301959780)) (node (node (lf 2885984291) (lf 112158642618444) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 6493929528659879837704) (lf 118210990497987) (lf 118210990497987)) (lf 2040053) (lf 1035947767908483083))) (node (node (node (lf 13221666949) (lf 131953475846196) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1130496974353940492) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 675621313334919188) (lf 14698586323) (lf 14698586323)) (lf 3457325)) (node (node (lf 2214731789) (lf 9150548925446248644652) (lf 2214731789) (lf 2214731789)) (node (lf 12416606375) (lf 137999849668640) (lf 12416606375) (lf 12416606375)) (node (lf 15369789635) (lf 82470352060438) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 85231410240267290920763402) (lf 8855355995265201438784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 1130512370469748792) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826572574799) (lf 855785091249979448) (lf 69826572574799) (lf 69826572574799)) (lf 981879286095626284)) (node (node (lf 99517413499043) (lf 1117009264277127252) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 8781415865796572561416) (lf 44535120453641) (lf 44535120453641)) (lf 16712130745) (lf 131949851967499))) (node (node (node (lf 109960827576454) (lf 12885770304) (lf 109960827576454) (lf 109960827576454)) (node (lf 8781505959783715651750) (lf 137998641659924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 81369229426708) (lf 117112149942421) (lf 117112149942421)) (lf 3522875)) (node (node (lf 10134659219) (lf 7896125296833490157620) (lf 10134659219) (lf 10134659219)) (node (lf 1107989973884518550) (lf 1130500274499485732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9003074083391570215076) (lf 93463857414176) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506559)) (node (node (lf 8043618172539877081226) (lf 1035933474525855808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042021443) (lf 1130534361507938372) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856716849) (lf 1071964470836527172) (lf 62129856716849) (lf 62129856716849)) (lf 900825487650652224)) (node (node (lf 10847144907794593103878) (lf 125352782151780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195139) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 286725) (lf 9150422815860589019164) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 1117019159479009382) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 6272559594774731063308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178761)) (node (node (lf 352267) (lf 116561655005256) (lf 352267) (lf 352267)) (node (lf 91882494649641645491191824) (lf 1103483073708097556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134471) (lf 7010555462912068419604) (lf 14430134471) (lf 14430134471)) (lf 3547567)) (node (node (lf 12013723795) (lf 9150539922645040398388) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 134701180911652) (lf 8120705081) (lf 8120705081)) (node (lf 57731273252903) (lf 1071953475719790624) (lf 57731273252903) (lf 57731273252903)) (lf 810733704162213916)) (node (node (lf 18143888187405) (lf 9150666030031676768320) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 138001997692998) (lf 55531042021381) (lf 55531042021381)) (lf 16175186156) (lf 981890281211904064))) (node (node (node (lf 1335431) (lf 9150548916650155622428) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 137997836353544) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 7305604284502109274124) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3326223)) (node (node (lf 112711552966797) (lf 126458467762266) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959840787) (lf 1130493676490096662) (lf 3959840787) (lf 3959840787)) (node (lf 2040021) (lf 693636811356061718) (lf 2040021) (lf 2040021)) (lf 3342673)) (node (node (lf 117110136283269) (lf 900822187169611834) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998013082) (lf 134701315325990) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 1071967769371164704) (lf 66528037642343) (lf 66528037642343)) (lf 12080021515)) (node (node (lf 10671579287) (lf 1117002667207360584) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 630578719991365640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056439) (lf 1117002667811340360))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 137997836746760) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220488) (lf 828739302619283468) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3211559)) (node (node (lf 1433739) (lf 136355548954736) (lf 1433739) (lf 1433739)) (node (lf 1387139475112755220) (lf 1130500273828397082) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1794207) (lf 792716004769005590) (lf 1794207) (lf 1794207)) (lf 3457381)) (node (node (lf 2214780937) (lf 1080966172667363386) (lf 2214780937) (lf 2214780937)) (node (lf 1581121) (lf 1103489672657010736) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 7231952432688632627242) (lf 16175177933) (lf 16175177933)) (lf 16107044871)) (node (node (lf 15235063971) (lf 9150566961834990714964) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 675614717875765256) (lf 127008023109831) (lf 127008023109831)) (lf 8523817079) (lf 125351439925259))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1130511268005314572) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 7305604288900155785236) (lf 14430134419) (lf 14430134419)) (lf 3244337)) (node (node (lf 5435957257) (lf 1035922480751755308) (lf 5435957257) (lf 5435957257)) (node (lf 16577405079) (lf 138001460477984) (lf 16577405079) (lf 16577405079)) (node (lf 1876069) (lf 891797393312579610) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 102815008792731) (lf 8855392024062220468288) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 134702523285560) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058063) (lf 891813886658396216) (lf 132507192058063) (lf 132507192058063)) (lf 1080958476085461003)) (node (node (lf 125905692565637) (lf 1080981566769725526) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 855758702970912776) (lf 57729796874249) (lf 57729796874249)) (lf 2007277) (lf 98966515908636)))) (node (node (node (node (lf 548875) (lf 8855301932278463594524) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1117019159881777254) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982089117834) (lf 7231790286609372577804) (lf 981897982089117834) (lf 981897982089117834)) (lf 3326217)) (node (node (lf 1400971) (lf 136352864600136) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 1130511268542185492) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761431) (lf 7231979442191768993812) (lf 1761431) (lf 1761431)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 981883683269722164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 1103475378334548006) (lf 136902151184565) (lf 136902151184565)) (node (lf 127008828350631) (lf 909831583300042784) (lf 127008828350631) (lf 127008828350631)) (lf 864776899690758172)) (node (node (lf 86321998758028) (lf 9150539933640156676168) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 134703731245130) (lf 117111747289283) (lf 117111747289283)) (lf 16175169712) (lf 1116998269764829248))) (node (node (node (lf 1597579) (lf 8855473069064303984668) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458380) (lf 1130496974085505032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 855760899175350284) (lf 5436465223) (lf 5436465223)) (lf 3162395)) (node (node (lf 7527046286980976582794) (lf 14630764634) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 1103483073842315286) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 855766396733489174) (lf 1794139) (lf 1794139)) (lf 3473749)) (node (node (lf 954862087049461892) (lf 918836587021303866) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 1130500274902138922) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454227529) (lf 6789194542823244169252) (lf 62129454227529) (lf 62129454227529)) (lf 13422878792)) (node (node (lf 1302679) (lf 963882478899740748) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167501956) (lf 6493920521460625080328) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056419) (lf 112157300195339))) (node (node (node (lf 10000343173) (lf 136350985551916) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1103463281961631756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540187664) (lf 7453340366678639755276) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326247)) (node (node (lf 1695879) (lf 7084387488397454164012) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 1130512368456482842) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602655) (lf 7305793441184017317910) (lf 14698602655) (lf 14698602655)) (lf 3228009)) (node (node (lf 3825475605) (lf 1116994970625966138) (lf 3825475605) (lf 3825475605)) (node (lf 4362592305) (lf 138000521101360) (lf 4362592305) (lf 4362592305)) (node (lf 15906480301) (lf 7231952435987167510576) (lf 15906480301) (lf 15906480301)) (lf 16643981323)) (node (node (lf 12013887651) (lf 8855473099850629562452) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 882780298318970888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2040055) (lf 1117019159478976523))) (node (node (node (lf 1630343) (lf 12483280954) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 137998105182220) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647172) (lf 765693303332274196) (lf 186922681647172) (lf 186922681647172)) (lf 3391797)) (node (node (lf 9731940489) (lf 9150666019036560490540) (lf 9731940489) (lf 9731940489)) (node (lf 16577454231) (lf 16844980256) (lf 16577454231) (lf 16577454231)) (node (lf 1603336999258325028) (lf 7231889373497756303386) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249)) (node (node (lf 102815008776339) (lf 963875881829974080) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 138001460625470) (lf 15235326147) (lf 15235326147)) (node (lf 131957436039342) (lf 8781560007372927746104) (lf 131957436039342) (lf 131957436039342)) (lf 981883684142137396)) (node (node (lf 1026915284114751620) (lf 1035947769519194202) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 882780300735184904) (lf 13490495625) (lf 13490495625)) (lf 1040505) (lf 131951865233436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486421093999130017820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 1117024657439916144) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 666609717644263436) (lf 42336231399437) (lf 42336231399437)) (lf 3260685)) (node (node (lf 80999653353768227677749252) (lf 131955086458956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 137998642053140) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 882786896194338836) (lf 14430134471) (lf 14430134471)) (lf 3342667)) (node (node (lf 5704687637) (lf 1080962875072053300) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629418) (lf 1103483074916057126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805189808295) (lf 909834881834975264) (lf 135805189808295) (lf 135805189808295)) (lf 1035913685531148316)) (node (node (lf 10537304204) (lf 9150611991234194735176) (lf 10537304204) (lf 10537304204)) (node (lf 112713432342661) (lf 16845176912) (lf 112713432342661) (lf 112713432342661)) (lf 811091) (lf 918844280247222283))) (node (node (node (lf 7158066364012550996100) (lf 9150666010240467468316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1130504670667014152) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 76972793528332) (lf 7449731143) (lf 7449731143)) (lf 3440925)) (node (node (lf 385055) (lf 15301853284) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 1130514567211335702) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 82470351667222) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 981886980462428218) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575611) (lf 1130511270018580522) (lf 12953575611) (lf 12953575611)) (node (lf 13282196226605860044872) (lf 6789194543922755797030) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 14228217940)) (node (node (lf 10625612834976808796176) (lf 1026932873683042380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 666607517010395144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 116555346771979))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 137998104789004) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 675621310113693716) (lf 6107603027) (lf 6107603027)) (lf 3326251)) (node (node (lf 7600842271574581133446) (lf 9150503889449974857772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1098977826827436180) (lf 1130534358689366042) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181475939) (lf 891795194960723990) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 50029725442067) (lf 900825487046672448) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624272048) (lf 1130507972423172152) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826572574827) (lf 891809490222497840) (lf 69826572574827) (lf 69826572574827)) (lf 1138814)) (node (node (lf 55528894341157) (lf 116556689129556) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 6789140484234552836104) (lf 57729259987013) (lf 57729259987013)) (lf 2039929) (lf 9329164394))) (node (node (node (lf 900799099506311300) (lf 117660629778496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 1130485979774369812) (lf 12819226791) (lf 12819226791)) (node (lf 186922681532436) (lf 882786895388737556) (lf 186922681532436) (lf 186922681532436)) (lf 3522869)) (node (node (lf 1204243) (lf 9150449850652492824628) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 1130494776941264932) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1099008066820260036) (lf 828747000811290650) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 9150566950839874437184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 134703328395332) (lf 14161633475) (lf 14161633475)) (node (lf 62129856913489) (lf 891820485338775620) (lf 62129856913489) (lf 62129856913489)) (lf 918836587893719098)) (node (node (lf 1324083581831888902) (lf 9150666044325327929434) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979623499) (lf 74773770665992) (lf 58829979623499) (lf 58829979623499)) (lf 991297) (lf 7527082315773431414812)))) (node (node (node (node (lf 1335429) (lf 954848890023739420) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 1103464381204840456) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 675616915288408076) (lf 130305886871693) (lf 130305886871693)) (lf 3211535)) (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 1130488178931875862) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761493) (lf 81370840432660) (lf 1761493) (lf 1761493)) (lf 3178833)) (node (node (lf 117110136283283) (lf 864793390150582330) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 1130512369261789222) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 108857020432416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 11543085063)) (node (node (lf 4228128799) (lf 1080973869248757832) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 138004682096744) (lf 117111747289221) (lf 117111747289221)) (lf 2023669) (lf 1026930672914726923))) (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 1103490769484300296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 7010555458514021908492) (lf 1695943) (lf 1695943)) (lf 3293473)) (node (node (lf 1302673) (lf 15436071014) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869924) (lf 137999044313114) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 120410684874907) (lf 8781415873493153955862) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 963857191810515078) (lf 1026922978078392378) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 134701583761450) (lf 12953575583) (lf 12953575583)) (node (lf 1630363545429098538) (lf 7453313359374526644262) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15435874315)) (node (node (lf 2886000675) (lf 1080976069211586636) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 6789077433839769534472) (lf 127007083520195) (lf 127007083520195)) (lf 2007269) (lf 119853881704459))) (node (node (node (lf 13221798021) (lf 136351522422836) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1103478675124649996) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 675621314945531924) (lf 14295916739) (lf 14295916739)) (lf 3506477)) (node (node (lf 3288473613) (lf 9150566939844758159404) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 138000118136864) (lf 12819308711) (lf 12819308711)) (node (lf 15369789603) (lf 1071939182068891670) (lf 15369789603) (lf 15369789603)) (lf 3539307)) (node (node (lf 85232590831888008332066826) (lf 9150503900445091135552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953518256) (lf 1103492971728814136) (lf 12953518256) (lf 12953518256)) (node (lf 69826572574767) (lf 7453367412465659838520) (lf 69826572574767) (lf 69826572574767)) (lf 1035922479140667403)) (node (node (lf 125905692565667) (lf 9150566962934502342742) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 7231952413996934955016) (lf 57729259986953) (lf 57729259986953)) (lf 136905708437688) (lf 136348502573176))) (node (node (node (lf 109960827576452) (lf 131954281152576) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 1103472078591655956) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 81370840039444) (lf 14295802005) (lf 14295802005)) (lf 3244351)) (node (node (lf 10403094675) (lf 9150503893848021368884) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1103483074781839396) (lf 1515577) (lf 1515577)) (node (lf 1099008066820014244) (lf 1071950177184858144) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539327)) (node (node (lf 1286173) (lf 8855473088855513284672) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1130514570432561222) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161873) (lf 8781560015069509140550) (lf 7584161873) (lf 7584161873)) (lf 900825483422728203)) (node (node (lf 15503515811) (lf 9150666049822886068324) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 5682263784414951669772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227907) (lf 810733703289798684))))) (node (node (node (node (node (lf 548869) (lf 7822284264148849655836) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 126452293779558) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 6493920523659648335884) (lf 927853687049044106) (lf 927853687049044106)) (lf 3211529)) (node (node (lf 614411) (lf 125357748158536) (lf 614411) (lf 614411)) (node (lf 11216124835161333678096) (lf 1130504671472320532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134423) (lf 7231916391796985692180) (lf 14430134423) (lf 14430134423)) (lf 3195205)) (node (node (lf 14161207443) (lf 954862085505450036) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 137999715794980) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 882806686598234144) (lf 61029808136231) (lf 61029808136231)) (lf 837755301926486044)) (node (node (lf 1279039888305635348) (lf 1080969472141819968) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 1130534361642156102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507124990128) (lf 1035933474257109003))) (node (node (node (lf 1597575) (lf 8486484144393913319452) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1103472077786349576) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 7453178237092054122508) (lf 129756131000460) (lf 129756131000460)) (lf 3227927)) (node (node (lf 6346382602072256233604) (lf 14630600794) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482931) (lf 1130494776001740822) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 693636812966674454) (lf 16711852233) (lf 16711852233)) (lf 3375445)) (node (node (lf 810733704834072708) (lf 8486421110491804434490) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126002723126591642) (lf 137999850209318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454243913) (lf 6979977248) (lf 62129454243913) (lf 62129454243913)) (lf 12080734260)) (node (node (lf 12819095707) (lf 9150539935839179931724) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 5534689829625983565832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023651) (lf 109960223506504))) (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 134699302060040) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 828739304229896204) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227943)) (node (node (lf 1695883) (lf 16107159664) (lf 1695883) (lf 1695883)) (node (lf 101716973740197) (lf 1130504671874973722) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761487) (lf 8781442895090918227990) (lf 1761487) (lf 1761487)) (lf 3506533)) (node (node (lf 3825475607) (lf 102263037968442) (lf 3825475607) (lf 3825475607)) (node (lf 35738356228145) (lf 1130512369932877872) (lf 35738356228145) (lf 35738356228145)) (node (lf 16175177901) (lf 7453313361573549899818) (lf 16175177901) (lf 16175177901)) (lf 16107044875)) (node (node (lf 11476983971) (lf 981901275455766612) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 693629116385280008) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121147479) (lf 1080989262411497483))) (node (node (node (lf 1122439) (lf 12483117114) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1130512367516958732) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 7453178241490100633620) (lf 14698569923) (lf 14698569923)) (lf 3309873)) (node (node (lf 3288604689) (lf 1080958476085968940) (lf 3288604689) (lf 3288604689)) (node (lf 12819259543) (lf 138001863180320) (lf 12819259543) (lf 12819259543)) (node (lf 57731139018789) (lf 909811792090497050) (lf 57731139018789) (lf 57731139018789)) (lf 3539315)) (node (node (lf 102814874558611) (lf 9150539929242110165056) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1130534360702631992) (lf 13356277955) (lf 13356277955)) (node (lf 132507192058031) (lf 891813888269008952) (lf 132507192058031) (lf 132507192058031)) (lf 94567329153068)) (node (node (lf 125906229436549) (lf 1117010363788755030) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 7305793433487435923464) (lf 13490512069) (lf 13490512069)) (lf 16779215084) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 9150449837458353291292) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1117024657037197418) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 7305577262904345001996) (lf 1679437) (lf 1679437)) (lf 3178765)) (node (node (lf 1663115) (lf 13422805064) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1130512368053829652) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650887) (lf 855765298430066708) (lf 16577650887) (lf 16577650887)) (lf 3293511)) (node (node (lf 1220629) (lf 1116991671688314932) (lf 1220629) (lf 1220629)) (node (lf 136352328261812) (lf 1130496976098770982) (lf 136352328261812) (lf 136352328261812)) (node (lf 135805726941383) (lf 104458973855776) (lf 135805726941383) (lf 135805726941383)) (lf 918820095219302428)) (node (node (lf 10537353364) (lf 954873080621727816) (lf 10537353364) (lf 10537353364)) (node (lf 125907840311491) (lf 138002266128458) (lf 125907840311491) (lf 125907840311491)) (lf 974947) (lf 1116998268757737483))) (node (node (node (lf 1335443) (lf 1080949679992946716) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 1103478674856214536) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 891789696731185164) (lf 7449747535) (lf 7449747535)) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 126459138850916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1532083) (lf 1130504671606538262) (lf 1532083) (lf 1532083)) (node (lf 190221619183690) (lf 882787994900365334) (lf 190221619183690) (lf 190221619183690)) (lf 3490133)) (node (node (lf 7822230220957683957892) (lf 9150539925943575281722) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732417495893935505438) (lf 1103483075184492586) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66527500738633) (lf 828752498369429540) (lf 66527500738633) (lf 66527500738633)) (lf 13422911560)) (node (node (lf 1564831) (lf 9150566957436944203852) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 6789068426640514777096) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 112159515033676))) (node (node (node (lf 11074084997) (lf 11543756844) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 1130484879725854732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226405969936) (lf 855760901994168332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3195179)) (node (node (lf 1433759) (lf 8486367059599694495788) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319140) (lf 1130514567479771162) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119861130412190) (lf 7453367393773962166294) (lf 119861130412190) (lf 119861130412190)) (lf 3309929)) (node (node (lf 3825377289) (lf 7527172407557188288576) (lf 3825377289) (lf 3825377289)) (node (lf 35737953509409) (lf 134701986414640) (lf 35737953509409) (lf 35737953509409)) (node (lf 1080994217999302828) (lf 828759093828583472) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 16644137080)) (node (node (lf 15235113123) (lf 1035944470984310868) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 891787497707929608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577781975) (lf 126452293746699))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 134699570495500) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647124) (lf 792714901499150356) (lf 186922681647124) (lf 186922681647124)) (lf 3424565)) (node (node (lf 11879456909) (lf 1080958477025542188) (lf 11879456909) (lf 11879456909)) (node (lf 16577257623) (lf 16442523680) (lf 16577257623) (lf 16577257623)) (node (lf 1603338648727093284) (lf 7305676349792728727578) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3449251)) (node (node (lf 120409073901723) (lf 8486484164185122619456) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 138001460822078) (lf 13624729795) (lf 13624729795)) (node (lf 1080995317645164718) (lf 101162049732664) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 98965375500340)) (node (node (lf 1026919682161262724) (lf 1080983764853407834) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514207752328) (lf 891787498379329544) (lf 110514207752328) (lf 110514207752328)) (lf 1040497) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 918820093004709916) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1130480481410842632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (lf 3293453)) (node (node (lf 81000833945388945089052676) (lf 136353133035596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 134700107366420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 891794095449096212) (lf 118211661586583) (lf 118211661586583)) (lf 3375437)) (node (node (lf 46732801187861) (lf 1116991672091082804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 1130504672680280102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108016365720846534) (lf 107757508788256) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85771235967004)) (node (node (lf 1302559) (lf 1035937872572366920) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 134706147213392) (lf 125908377215173) (lf 125908377215173)) (lf 811059) (lf 918844284475113544))) (node (node (node (lf 1089541) (lf 1116978477951549468) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 1130507969201946632) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 6789149493632830849036) (lf 13893198023) (lf 13893198023)) (lf 3490077)) (node (node (lf 647199) (lf 15435907174) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 137998776270870) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 1071939182068498454) (lf 14698569931) (lf 14698569931)) (lf 3440987)) (node (node (lf 10671546515) (lf 8855419042361449857082) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405487) (lf 1130512369530224682) (lf 106115691405487) (lf 106115691405487)) (node (lf 13282196226605860028488) (lf 7010591501604692099110) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 14630871130)) (node (node (lf 1335331) (lf 1080976068272013388) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 666607518621007880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1728691) (lf 1080980466318344203))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1130493675819008012) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 6493929535256949604372) (lf 6107619411) (lf 6107619411)) (lf 3375405)) (node (node (lf 1187857) (lf 918828890439909420) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 134701180551200) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7181492323) (lf 891795196571336726) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 50031738724379) (lf 7896125303430559924288) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567416) (lf 1103489673193881656) (lf 12953567416) (lf 12953567416)) (node (lf 62129856929871) (lf 909823888732012592) (lf 62129856929871) (lf 62129856929871)) (lf 837764098019508268)) (node (node (lf 10773132750418740527108) (lf 9150666041026793046100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 6789149491433807593480) (lf 40136939708425) (lf 40136939708425)) (lf 8121032761) (lf 1117024657037197323))) (node (node (node (lf 900799099506311300) (lf 119859653066816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1130488178797658132) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 891794094777696276) (lf 14295916741) (lf 14295916741)) (lf 3359035)) (node (node (lf 1812111379) (lf 864790092957876276) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 1130496975964553252) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1099008066820260004) (lf 828752495148040224) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 981890280339488832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 138001863278660) (lf 15235375299) (lf 15235375299)) (node (lf 62129856913457) (lf 909834882237677636) (lf 62129856913457) (lf 62129856913457)) (lf 981886982677020730)) (node (node (lf 10847144907794593103878) (lf 1080983765792981082) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1071931485487497224) (lf 58829979639883) (lf 58829979639883)) (lf 925761) (lf 810733701947621404)))) (node (node (node (node (lf 1597573) (lf 8855392004271011168284) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 1130485978969063432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129756131049668) (lf 675616916899020812) (lf 129756131049668) (lf 129756131049668)) (lf 3244303)) (node (node (lf 112710479126669) (lf 14228111444) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564863632) (lf 134700240994326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761481) (lf 1071938082557263892) (lf 1761481) (lf 1761481)) (lf 3211601)) (node (node (lf 99516339626117) (lf 8855301948771138011194) (lf 99516339626117) (lf 99516339626117)) (node (lf 102816351084699) (lf 1130514568285077542) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454243941) (lf 108858631045152) (lf 62129454243941) (lf 62129454243941)) (lf 11543830572)) (node (node (lf 2080595991) (lf 109959619362888) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (lf 2056437) (lf 1035937872303685643))) (node (node (node (lf 4630585349) (lf 112161729380396) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 1130512367248523272) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 7453277316283856453644) (lf 16040714439) (lf 16040714439)) (lf 3178789)) (node (node (lf 1433745) (lf 16107044970) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 1130493676758532122) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1126020317460381850) (lf 7231916392896497319958) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375461)) (node (node (lf 2214780949) (lf 1035930175990972474) (lf 2214780949) (lf 2214780949)) (node (lf 12819325103) (lf 138000118644778) (lf 12819325103) (lf 12819325103)) (node (lf 1630363545428901930) (lf 828753596270444582) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 15436177510)) (node (node (lf 11208532131) (lf 1117004866230616140) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 7231799291609604079624) (lf 127007486189767) (lf 127007486189767)) (lf 2007253) (lf 119856096428122))) (node (node (node (lf 73735) (lf 12080627764) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1130500272888872972) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 6125012668180596998164) (lf 14295916691) (lf 14295916691)) (lf 3522861)) (node (node (lf 5435957261) (lf 981879285223211052) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 138000520839200) (lf 12819308695) (lf 12819308695)) (node (lf 15504007363) (lf 1071939182069088278) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 918839885556187200) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1130514569493037112) (lf 1597507) (lf 1597507)) (node (lf 69826438324327) (lf 882806687403638840) (lf 69826438324327) (lf 69826438324327)) (lf 1035922481624170540)) (node (node (lf 125906229436579) (lf 981902374967394390) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 7305739390291907379208) (lf 57729796874309) (lf 57729796874309)) (lf 2056411) (lf 136347898544139))) (node (node (node (lf 1138699) (lf 136352327729216) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 1130494775867523092) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 7010501419716539875348) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277119)) (node (node (lf 12013707411) (lf 918833288486420532) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 1130507971080994852) (lf 4362543157) (lf 4362543157)) (node (lf 1892455) (lf 882802288551657504) (lf 1892455) (lf 1892455)) (lf 102263909990407)) (node (node (lf 18143888236565) (lf 1080969471202246720) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 134703462613062) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454063665) (lf 108858631127110) (lf 62129454063665) (lf 62129454063665)) (lf 918839886428602432)) (node (node (lf 15503581351) (lf 1080989263351119972) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 666609712812425228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3252619) (lf 7527109337371195686940))))))
set_option maxRecDepth 524288 in
private def p29610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39045618b37167628b421a857b13d625040ac8e818172186c30f85f90bfe18143468e4d9c9a01c273fc0b9076a187c73ec6e90d1939ee11c821a9cf3192c35d868e9cef018c0328b1c9407021412c85e10bbe39dc217857b140627ac4a08205050619842fc861b0c8602e47398159158139de2ef8b23170239cc21a864b0c021a3c1da83b706ca12045c58e758872133a739c1bd03ed39c61b283b49cdf2d1c736c50706ca0ee2735c5df1cc139a66f382711ccf00bc10f4e6580c617840fa8e09036e2cb4731c271043d398624d84ce9cbf177c21984351c0f2d246db8b4691cf022c70348e391c6239c2af88ee90d322fc10288689ca303ac2178e509c9f393c05c4e539ca639762178a449cb701340394e59930e25fc2af897c9caf21ec440855510f9189e3138e558dd2187a729c2591c522914728c0b90af6393e31182850ccf18043334e4d800e0ed2723c5170401391629c8ab49c83020c0428ac29c5303ac0718a449c2709d42f081af1c8118c636f86309bdb178405e8dec9c1f1784102886d0abe2192423c849109e157c4234b6781420b745b382eb1c262aea050ce0f01410aee1a28e3c840f36cc14040a19c522c2c59481b900c60aec04480a1040e17847228b5304d608d45a0808504b6391c0d7834306a607d432386e91c3e187c06a84290171392e05c861f1c9317fc3238e089c8f0aec57980a101c2292c0258d9a9c8b38a45858b2903720aec04482070bc6178413e824904e2087c0178e2115aa020c7228e4301ce2bca722c5e104e20aec044821f004a028421481af01a9390e12a80631c33386405c4e29835e38a2720c34305ba0d7270ece1d0c8538fe13a82f69c532bcc71480cb1c8238fc5254e419c5209d459482bb040e08fc5a98239168206f403180e704a608840fa81450c862aec2fc82df0cc22d9c1a782809c7f0aec02a80a100e538f61408db303e938ee37986429c530aec103823f00aa02842f0834306ba38a46cd8a4a8577081c2f182bb011a030c71e824c8577081c71a8af30bc60aec1268e3d03562aec0a2813f1c7538f61038e3515e609ac2f0834306a62d9c0a681511c772a6c52580591b7138e637a862e8577081c71a826b0bc208cc10f801d005e0aec71bc1af06850aee7108b0b040e38d42d8859f06a62d9c1678a7115e62b540c881810fca0aec0938a9a9c6b178c2f0824b049e02341388e0c8143081c2f185e1017602f405f8343051e02841258e33849e38360e0821e8143081c2f080bd017e0d0c1478b53068a030405d82210bbe0284076840917322bcc1ae8a4b1722383416e805f010e2ca412a8e00973b15fc5ce4e318de61a22103c20716ce2bcc71881ab028e2aea718c20715e6387c5b3814d02a22a6c525804d1bde01ca70cce190c4537be2f08dee9c5f1784044808b03221c5c10287069c5b17842ef8e2b811605da6ffcdff030202245384e1f8b621694034806b05ed081e1038067149638a457942078bc2387c1038b5306a60d0c712c0bd052d081e70d8b41040e088c585822514e22bcc7128a4b1c530b7c713c1451575389602a8e2381da01ca710c1a71bcd387e05f8e1b1682081c1358b5304462c2c1128a7105be2aec02a8af3028a01cc52546298c521b7c3244e1d8de6181270dc5e103e302340f84e1983ea3856300864a840f213c10385f110791b56025807284131bdc36a420784122aec1038b671c27051c5794207868a21242f0883b0e46384c5a082070e3a1c84707835316a61c7e7008b98841321242f0883b0e46384c5a0820704121c7438f87210bbe210c70781ab1c0e2b540ab87e315e6064470a8e1905be0d7270cc1ab04d603bc06a82eb08522ca45cc81f501d2385e32580b90c02188a70ac1ab15e6178441e834305be09ac5b3834f16a5381e2f085df1c0d384e2f081f184e2086a0f5c1eb003a07c2708c3ed1be9383e5798e0d832e17842ef819903362b5455d8e0b8116381a059c0b5016638260de81f49c0f040c0bd4e058502380e05c86610de6186a700c5df01d60a0433085f90c3602e4215842d1bf537fe0be817f03022a6c5388dfd80a6029a6fdcb871b6e2e426fcc84d1bef17b44274df580ce01e26f9c47d025937c60358275037e08026f7c0bf01e237b61ae83429bd7007c01981e89bd323c42f788ec9bcf17842ef8de5811605ea6f1c5e104f215c46f0c0d10685375e6eb86769bbf07240e585b8830f055c0c3466d8dee19b26eec5c1054e0b426edc1c30069376602a81ec9baf1be43354dd588aa11ba6e9c6350d571bbc35545dd8b7617726e8c05903d9373e3538dcd8df21aca6e5c5e106460c9415a82188cdf1bbc3374dc986b2371e14a828d01a93716017803109c5370e04f81909b8309c410b4dbf84de08626dec01b00620e926ddc323064e02340e082710431125624d8495021936e603380f100e536de047843706de10326dac2831b67190c3798660864f17841934db18dbe18a26d7c2a9059d36b606380cd0069070e0e181c50b7136ae0368437078d36a60478da7887210326d2c5850b1a368e1368da1888203526cfc10108d53676215844a9b37019c0394d9981f604a26cbc06701e201da6cac6f30d39364e136856e9b23079c0ef80349b1f071c10b4d8d8dda1b0637b86c09b1715342f34d8987ea12d26c3c10b02e9361622e845f0069) (ReplayFast.packedGroup 6 0x178442448e78bda243a424c21d043600bc0678de6908706dc10e48418bea284a41dc1a511cd20e60a287e3828229ea03fc27d00fe2d9c7098eca8e3b2b0c29c8ace8dfb02f46f7407f8bc209e40d7834300fe09f41ae46fb81f2189a2f5c25304aa2c3a0f9c145145901fe13e81f300fe09e42f586fb034e3884473801b05ba3abc5538adb028a28aa37dc5df1086178441d818f0fc6055c37d45eb83e609f403f84410bbe210c2f0883b0d6617ac02986fb0322055c3f145eb8bbe210c2f0883b03e609f403f82790d661bec0ab87e30bd615b237dc2dd15811ace07e8e208bd709f40f9807f04f23abc714810f0e3a1c8442485df1086178441d884f0aa20bf419585730dfa20e409182df1082211c22a846f0d5e1a9c35e86f90df617ac2c986770d660c54257825307ee3a9a37ec2a3057e19d433586850df21b7437e8677062a0c5c12981591d4e0fdc2f5858f0a7517fe05e80c31bf9081e10385ff149e05fc52945ff830a060453b420794f62af40c18a5483e707cc10385ff04f2386c13e859f0b5e3abc00d804b009a01447638e21032211fc0738e411c36390c3f1884102262a02757c0670bc601cc0608ead8b1a15b2728c13f143507ce16f8e1b03e6388472085ff1c52081c7218a2d1c973b2456e4e4384f2095403181bd1c8610a42b8856d09fe15cc6da8e7283e706bc0f94af7859a07a20f9c031005217fc13c8e29040e09540f980631c36177c2f08343068a210c42487211c0a10a41fb85710ada103427f857311c62ce2103c5ff04f2095470d85e1032e02c44168343068a081c05945ff8bf217fc57b81971bce03f400d808b0bbe17840bb806711c1383e575819b15692bde16f884691c3388c0ca45ff909217e45b38e1b0bfe20b2423ceaf153a0664550482d832e2b740cc819b1586239c55445ff84aa07cc03185df0b5a169429c8847109e13fc28e85551b6e238a2fcc27d16ce01fc03182591c2616b42d28e0f01ce392c76b88e1010e02e430d85f90cc21a74416851d0bfe012c0278e351c36211c57b8ead14b517fe7078e4b16ce01fc76b88e100c6039c12c80870172186c2fc86610d3a20b430f85ff0c8e019c03980ed1c6a386c767482d80ce039c5b382590bc220b403980bd017e0d0c75c8345050d20b603f8e1316ce006c025804d1c42065472885e30b5a16942c385191d722b445ca8503105939460738b670af639441e8844c9ca3007c0338e130b5a169403d80c10a320f22470ce4b00ce2d9c03f806304b217842ef88e11b6e3b4c1f5807b00f202f405f80ed009e0d0c5348eb5068a020472848e180ce01fc7098b670bc6177c2d685a50a3a16244708eb7011e1034204801f06d2388c2134eb797163aac2bd88b891c3019c2f185df0182031c039801f0096013c0288e35084e102c75b8eb511c13b5e2178433086a2e04769c5df1cbb36dc5c54e4b9c1e2d9c03f82df1da639745b3807f05be383c76980e71dae28b40428e4a9daf17840468271043e00bc0db8e211c86020c5104ed381ce1784769808d04e2087c01780331c423b5c76a8083028a2a7276bc5df085210bc219840d17153b4e76b8ed3086610d476e8edf828a2ad276ec5df1b6e3b6e0a28ab29db3177c59c8db7166d3b5e0428ec89da7039c7258ec9828a2aa2725c06304b2392a707c07f00c62d9c12c8e130bbe16b42d28ec91c523b4c5758db70a3a2ba421a85070e7a22dc45e8ed50aaa2b747078ea69da7018c12c8087086602e430f85ff0c8e3b4c56e8ed5811a09c42f0821f036e390a769c06304b23822768c1bd0a0e07ea767c0631c1207e42838b369d9b1ba43234eb59d6a2c0a765c5ad0b4a14644234af78452089457b4ec980ce018c12c85e11d8e01cc05e80bf01da0d0c71a8a5515da0d1470d80811ca2089456e4ec78036012c027804d1c4238d452a819115b229ec55e818304521f8a761c6e90c113b062ef8a411b6e28fa03fc2df00fd39a605c861b0bf218e631c81b480ff384c03f8ec3154e3b040cd8ada80ff178403f8083010a2b0458781a71cd13b0e06b80e31456019c7614ec19c262a9c0308b671d8e096405c861f0bfe1a3456d80611d8e051409f8a2b14fe019c026807907d60fb46cd8b1d163602f40608b2706c23b0428083b89d8f177c21984351d8b2c7c6db8b1c8c4f018405c862702693b0e07180dd14561b5452c4ec18bbe3afe24084ce9d7b03ac05c4ebb8df219da75cc57b0aee2e5275bc5030a0e2e1275ac2210446386c59c4eb38bbe36dc5c04eb1930217b44c14eaf8336067c55e4ead8446295a755cb1f0a0e2df2754c6f50c213a9e70182829d4b177c5608acf0a0e36dc5664ea39cd62e02750ce6b14cd3a7e2ac855313e53a7602a80a69d3702e430f85ff0c8e07e274cc6f50c9d395672a86469d2f018c7394e6b887a39aa472c55513d9238e58f8a411ce6038c6da48e191c223942aa88e29d2b06640c08e938172025c748c61b0de6183a747c5e11286155449f482d8bc2177c4f5894102ae20b2746c06900ea3a2e025804d03253a2601c8e4d00e207dc30280130bf21a241da4e71886610d45be46019d1239cc3258e4d0c0229043478e709d1317842ef8ac1163e14e41b2893f13d20ed40ac8e878d22180e05c86030c493936321864b0bf21804302868f1c993a1630f80b89d0738a412c85e10bbe)) (q (ReplayFast.packedGroup 6 0x187437a864f02ae391c7a3817d0c361bcc34e80bd01862994552814515da29541ed8f498152103c2234aa59552294455285ff1e3f06ec78f4f4783022b7456c81bb044e082a532cf291dc63a047888ef503e606a47208197017a033c064805b00a6296c7a18a649c8f3ca41d780cf019216b42d281bf1c8d3d160d48f291dc6390477a819700be3a0478880b90c421b7c33f81f3017a033c14b8345065d3d0e02f80b90c421b7c33f861f0dd21a3430e86f50c9e0f5c1b083b509fe08040db8eff84163bfc1974f41803a080279dcf291dc606a479bc1770e3a2b52200c53908013c4612e8f109e2f187c374868d06be00cc02f83d71e0e0ed277ace81086a06b4713ce2715e53a06740842d035a3bd45764e8181a2033c2b685730ae213fc79481a91dc639040cb80c300be177c72b8f17167e2e5412e83db01723a0430f84490dd2103c3468409076a0d945c74f179e2e017c06180d1032e3ca477181a91c82033c2b884ff1cae0f74740856d0ae611345764f1780be030c06881971e523b8c0d48e41019e15c427f8e5707ba3a042b68573089a06b477ac145156d3a062ef86a10d4a1ba4341868d0c4a0ed405c835f06ca09742068b389caf395c7408ae496a32d441db4e819e520b740d58ae395c605245504e57835e3ce25aac3b516a31a24573c6f3155f1a74226486982a22aba0f9c1f310d22d0c0d58adf028a2aaa434c1f301a2033c2f188691cbe3ab45a948699e523b8c0f98b2d03522b1418980d1019e177c2f08869168e36dc5a48f1316a627ce29c85e9128d0fe612e83130022004c0b083f9041d21a60d48f291dc639040f98b2d04ba065c02f80b90c3e1ba434680d10186177c5a883dd10d20ed41af83651de921a606880cf09fe140478b471f87ba156a0f9c0d1019e07cc79d856c8ab7017c74041f383e63ca47098ae50e3e3ca47718e131e6a07cc0d48e41032e017c2f08af31e0a02e430f8abd15ba0d6437483131246247434685390ab51c7e79481f31c260d34572455b9e0a0344061805f0bbe157c5758db7081a2ba41af8369076a0f5c57345578be227ca0f9cf2901a2033c79d856d1c2607cc2ab834b16e215dc5b745579e763ca406880cf0ada384c1ac81f310d23b8c79a81a91c82065c02f871f03523ca47718e41032e017c70285570ab6260a434c0d1019e15b413f88691cae2dc2434c27f0bc2218413f80d1019e15b40d48f291dc6395c77b41f39e523cec70983591dc617845aa8869123e25fc10281f290d33b8c2f0834b10d22cca5aacf291dc603440678f3b0ada384c79a83590352065c02f8b551c8217847278987123e25fc2b08ef716e12d561a7834b1e522d5479b4e719ce22e1c2188b909e7f186c05c4f3d9e523b8c0f9c06f035a07cc5544f3b8bc6163279cc1ad1e6f051455848cd86960c4c4664b5585c62d5279acf1504ae2cca799c3e508993cc67208ac31e5f06f470b4f2d87b61132795cf2b04c6099458c4f2b965209845b84e179c2e07da794c1ad035e3c9e2d885a505f53c162ef8433086a3c12792c0d1019e15c42b684ff0ae607e46d982869e4706bc5724f21837a0c4c78fc22104153c76189832e9e3713fc2b84f1996823b845854f178ae22d4a78ac25d04a62d0a789c5130ae13c461328b409e1f3b8c2f185730b0e144c59b8b4715d22da412e80e31e1b0d2c1434f0b828a2baa784c14515e53c1e27f82009e0b2bac6db8ae89e071b7c33f4f0195ba3b8456c4eff868a088414b4e0d828a2b92329c6bb0ca52bee2f08afb165a02347064efd86b20c3a77dc26d0ae13bde77b8ad49dc307047704ef980d206b4246813c9def0c4c5a04ef5881a2d22779c1c104951a4634186909de302242f0823504353bbe35d86329d233a4405c4eed80aa08e4775c1c103d13ba630e80b89b2b02e42268d950c353b9e13685849dcb2cb41898b429dc7023437b4ee18bc20234119821c9dbb0b741ac4ed78bda27fa769c31302b5184e76186129d9f0c4c1054ecb8bc2069c13583429d8f021410547418e8202e275cc5651d6f178c2c24e9d9bce03f40ca481d84ce087a37bc5e1103919e637b86789073379c07e883b107229d40a58aa094f7019c7634a778d4a1a0c30c46178ca61aec30b490181de08fc14b48e18bde260a43dc08901de08fc74e46038c061a9240ec1c704de087a3fbc81d1202044c3fb481d8222045440e48678036012c0ca81788e831b7c31046b5817a032472d46778dee1ad2311c62301710c36564883b156105de2f08867118605dc195832d10f60d5c185867682ef17843a185df1d6e0c3455e883b0d66069c7108177154229ec00d81950e82388c0a08a24861b0c3475b874111c20bf40a681511d7220ec53b8a21009a1bf403948e1861a3adc3a087430bbe178442c8ecb021e052c16f8a9d143e069c710817700362382765c2df1d732a743598a7490b32abc41d8ac6861b230c2f8830c8d531bdc354430d9d6e21ec1868147027e2b1c3598a868cef17b4460430d8bc2219c17e8eb90cee3b2c37c88c10cd60c3442c813f1d930a8c15f4eb795922b9441d8ab11d923ada18bc2a3062d3b2e2f688c29d931d040a2813f146e2a24763c0f11cb53ae62f08867062e0a8c18388589d6f2b941ac8b4306a221ea508c5f714213ad62f98a109bfb0a8c15e4def96d610cc5b848498116) (ReplayFast.packedGroup 6 0x17ec30d86f30c7e1814041805f0bc2086c10f8221003a00bc0db81c115ea00f400a81d700e203dc15c83d714fe37cc58d4f6b86ca023402f80b90c3e1ba434681f30bbe178428383b90902133c069821f07e706dc70b4155811a020c02f80b903e617841338ee11de2086c10f8221036e05547b483f316f93da62ef8b01887a295e24484ce87e7187437a85fb0c361bcc307808300be2c04533803d07e50556041805f0172187437a85fb0c361bcc3078a57007a2c0c58f8a5906ca0552581c05f0a0e385a52bc61d0dea17ec30d86f30c1e020c02f8b0314ae0d9401c815582aa02527adc2650106068402f80b90c3e1ba434681f30bbe2ce45878f67166e39ac21e8f5b15513d9e2838f231675389e7ac81f317223d9c7388e6b1c4d3d9e5a0808d0dee0cac79581a1010607cc02f85df0172186c30f86f30dd218143468b0b170e39ac21e8abb1eb7133c07c84810c4d2c2e1b28b0b1cf70f6c5cc4b0b811a07cc02f85df0bc20ecc0388481007200f42678a711616034c73d4f198c3e1ba43238b41011a1bdc594832b1e56017c78c81b903e93d660d0808308823d6c77182771e2615b459b8f650ae63d6459f868907ba1bcc34e844d16753d6e2ef81f30882133c7ab8f5f1eb612247b2cf6116fa3d8e2158b809ec310c42168b8a9ebf095c1308b129eb707cc7ab84410342020c02f80b90c3e1ba434686471eb23d7c59b8f5b04e63c6a7afc5df0882133c24081a1010639ac7ae86fb15513d762f182731d593d6e02f85e1163a2cdc0468273043e06dc0fb4f598bbe07cc22084cf0902017c722836507720ecc27f83db0ae209cc59d4f578bbe11047aac4cf0b5a169413685710912146a7a9c5e30bc215ec2c4894b0abe25127a8c51d1e77141c49f4ef184ce3bc21f9cf3b012a0fcc0aac155002915e605c861b0de61a741ed857908993d3e060829c964f14045934f4d83e6178458c834306a63d2e56d8151162d3d261b48f4781de109a7a2cee316660bac7254f438aaa1564747815710552dc65b38b709e7b017c5c38b7b007e0f5c0384f3b8072026279cc501171d250e5c885ad0b4a178428e8eab12851c7e07184310e3d3cce1438db31c113c8e215805f06ca3c8a794c05f1e470f6c1da434d8ae60d341434f1f9b8e0d4c70f48cd844a233278bc48102793c1e02f81b7002606f41da8f07163d3c26111807e9deb03bc2c64edf8bc20234139821f0066177c21d840c9db7146c2b84e4580be17845758b391716038404686f704e6087c1ed8b1f0382098458180b9007a187c76180709c1b3c4c5c041f383e61f8e07080e515d907ce79481a901a2033c2ef87e303e62b346db8f131e7529d6189816083e729d43f181a91e523b8c720819701a2033c02f85df0bc206bc0d68a8d1db607cc7228db71e7a383431786f50c3a3b7c05c4e0d82ba057c07c8313156107ce76d81ad035e29d43f185df0bc23cf40f98e0d1b6e3b7e7238def062624ec49a85611e1138365c38e710bff10bc75941f39e7a3b6c06780d11e521f8c0d78a8d035a29d40f981a91dc639040cb80bd00be177c05c861d0dea18bc32786931da617fc6db8edf01f205841898e0c9dbf2ac455a83f9080117fe5b483130bfd3b6e06780d11e523c4c7224ed395e62dc46ff831304420584007820a9caf189405c49f3862617844f94a758fc63ca406880cf0bbe06bc0d68a8d14ea39146db8f131c8e051476f4e47957610cc55a4e45835a391a546ca8d04ba097c5b48f1316e12a367718b33166e3c4c7884a7594ea06b40d787e303523ca47718e41032e0344067805f0bbe02e430e86f50c5e193c72b8db71e263cf4546815b001e03e41078e4515752a3679e81af06262a3272bcab3166e2da407c8ed294eb06b453a8e571db63b7e7828af29db71f8c76d842f08663acc76f4edb9bf610ac5cc4ae39db210cc5a04a75835a06bc7948ee31cae29d4552cf1115c529d60d68e5702ae05f43f181f303523ca47718e41032e02f4061805f0bbe02e430e86f50c5e193c3498edb0bfe36dc53a8af31e462bac1fc853907fa08342078093044202b452a4a7582ae05f40d681f303523ca47718e4102fe06040a28a7514a221ec55245ff82fa2ba40bf8181151e299c43d85ff1e3e2c0276dcf291d033b8c7254e478fc6391a72bcf290fc603440678f131c8f3b6c5744dfb8bbe37ea5c2c56d1e2615cc5c28f3317012b8e599825f16e11f8e3f18e56951b3ce4791486995c6051443447e39dea3a040d48f291dc639040cb805f1e2202e43f18ef51d023ca40d480d1019e032406185df1e76103478b836915951f8e7948ee3151a1f8c0d48f291dc6390477a819700be3a0478880b90c3a1bd4327862f0626391c0ad4f3d9e523b8c546cf3d15b9299620784088fc706a47948ee31c823bd40cb805f1d023c4405c861d0dea193c31781f3017a033c06480c302fa1f8c53282071e8a0c4c7a18161001e03dc1058a8d0442015c0534f4595ba05fc5404a658fc606a47948ee31c823bd40cb805f1d023c4405c861d0dea193c3178a6506260584723c00f041608847a24a6582fa06a47948ee31c823bd40cb805f1d023c4405c861b0de61a7405e80c316762b741ed818114b6014c7a447e3835a299472387e31541391e0bf814514e929960d68f291dc606a47208e811e223bd40cb805f0172))) (q (q (ReplayFast.packedGroup 6 0x10f42d6851d069a2dc42f08539127e141c5934b01869a11045b8815504be10a4069808300be056405c861f0dd2191c7688f4c82ab0d340aa8b011dc6384c5994b018882178c0aa858907b60d345b88439087a10a406980c702a616b42d285e10a3a184410d822103ae056449489418a0e3d4c58949298bc23a3c4a041d7924e020c02f81d7169215ec753492784b2098c589461180be01bc5968b0f0a0e3a0a0aac34d1e8a0d342208b71087210f421480d3018e020c0f9805f0b5a169428e86111252249c0aa8ef1161e098c7b3882d1d0d05560aa819914a9249e2f180910826108c49349298bc22ce47558b6b04363a3c1a182911281249e2f08929125a157c4934611869a10a4069808303e617840ac8157160218440aa8ef116660d0c1a98add02a22cc20aac34d08822dc421c842914b6055452c4b01869a11045b8843908522ce458f815584c60552308c0390826025c30886f50d3e2bd231fc43d17010d363f1834c8c1301ac13480d4889f2e2c5cc8539089d17fe2d685a51ee5113e1d785ad0b4a17847a88b22869b07cc1a683f108723d8431f844f1e8e3acc2c0c5e3085e3d046fd444f811e177c21c840d06d236dc5b981f30812103c2ff8b01168e3acc01f805f07c201c430486e90d42160422745ff87e217fa31fcf6103e60d3421c863f0bc610d42168b9916ee09dc7a38eac96ef023c2ef8439081a0da412e805f16462ddc01f83d700e2181437986431c113d1e04785df081a0da401384090bc609a47a380d49ec30d3404785df087210341b48db703e61024207835f099e120431f825d0106068402f80b90c361bcc34e861f0dd21a347b08f719eda12345594f6180be2bd41d983d716ed0d360f985df069a10a42678f611ee212245be4f1384ee3c4a7b8c63f069a3d842148313086610ac1fb8f711e5e09dc7064f7183e610a419585b10b4a3dc45808df31ce13dc619581f30b6216946f9832b0bc22d1c57483591e1f0d2c48e4b018b5a169413685711ed2146a1a6c63f03e6177c1a68f0f13e62c045be4f0f869a18fc12e80830342017c05c861b0de61a74330832b03e6177c73d84cf09023cbc5c28f711eda2df47358ab4970b09dc2b68571170a3c3a797c5df03e639ec79784ce970b09a45c24f718bbe07cc73d84cf090218fc12e80830342017c05c861d0dea193c30d86f30d3a0c4c7b781bd041e0fd47b68f711e7215a42b98d9d1d473a8c55b4f3980be3ce27b8cb871cd62aea7b6c1a101061bea79cc4ff1c2d3cbe2448b869cf710f42208b86869b18fc12e80830342017c05c861f0dd21a340f985df069a27cc73d84cf09023c1c79c83b69e0f0f6c5c54e7b8c7e097404181a100be02e430e86f50c9e0d344f98e7b00d6154430f86e90d1a0c4c2f185e101a62e2c1ed8f07041608847978b490b1215ec2f4894a9e5f0f6c04181a100be02e430d86f30d3a0304069829b1e5b15cc2264e7b869a0ebc31f825d0106068402f89f3163e3aac797434d8bc63cb41a68e7b172211047a0c2771d5939ee31f825d0106068402f80b90c3e1ba4346861d0dea193c31781f30bbe0fe47a080d304ee133c2408e7b07650d36796863f04ba020c0d0805f0172187c37486470c361bcc3308f6d17222c7c5a484411ce613fc1a685689edb18fc12e80830342017c05c861f0dd21a3430e86f50c9e18bc30d86f30d3a19841898203065607cc2ef83f91eda391c78584cf04f612041dc84ff0ad215cc5a68f0d15d93cb631f825d0106068402f80b90c361bcc34e8f7104d23d045c884410ada15cc7968b8a9e8301ac31f825d0106068402f80b90c3e1ba4346861d0dea193c317861b0de61a7418981f30bbe17841fc8f0b07b63c8c57a83b309fe103c1fa841309023d043bc820d099e08840608441015629c27b8c3af0b5a16947b88b9108823dce1368eda9ee318fc12e80830342017c05c861f0dd21a3430e86f50c9e18bc30d86f30d3a0c4c1fc8f6d1e1609b45cc4f6d83e6017c2ef83db15ea0ecc1fa8481041e133c0de844116513c2e0f9805f0bbe391c2678481077213fc2b88b989c8f11045cc4af587b6111a31fc1a1010618fc1f88af51c4e3b7c72385ff8bfe37ea723c435085a2e62713c3f11db22c6e2168b3a95eb177c0f98439099e1204047840d06d20d7c0198db70656017c2f08e270dee3b7c10f8f2b04ce02e430d861f0de61ba4302868d1e7a2c6c57a8b1c9637017c1d983b907ae141c58d4e278bbe10e4047840d06d20d7c204840f07e23b6459a8f6d07ae1a24379869d088e2cea31fc1f31eb2389c31f8e71086639ac7858e468c7f389c13281a1010607cc02f85df0172186c30f86210de61ba436f869d0d1a19fc31f8ee316720cc45808b3686633b8c1b28f6d06622cec596857b1e593db60f9805f0bbe133c24083b307b62cea198c2691dc609940608b3b07b63c8c22685730ab20a741a283308c7f389c13281a11eb6055431f81a101063db47b7c1f30bbe2c0458e4f6d84ca017c05c832b03e616c42d28af51be739ac17d4af5811a187c37486470c361bcc330826500be17845a38af5044208740db81f495eb0994140834b15d118fe13280830342017c05c861f0dd2191c1d781d7163e3aac0fc41d78106017c05c861f0dd21a340f985df06ca3dac0eb80d3099e12041d983db1645075e046861d0dea) (ReplayFast.packedGroup 6 0x177c5b984cf0aba12045b888650bbe16b42d283af07b6156c283851d0d1227b457389e8955f15545574b7382aa020c21e844108722da45b88b6b0a0e0d947918f450d162bd637a8692800f07cc003842d085e10ac7ab8dfa800f07cc2ef8007099e3d5c795848915e92d6e046826701a92bd62ef81f3099e12047ab80830342017c05c861f0dd21a342ad8f7094cf023c204455b80be0f6c5ad400783420554041805f087a110421c8f2b0172186c30e86f30dea1a743498007163a2c7c59483651c8a2bd2003c0830342017c05c861d0dea1a4c327861b0de6183c21c843d01a6031c0aa85e10ab60f6c73d8b7d16e60ffc1fd8539000e299a2adc0830342017c05c861d0dea1a4c327861b0de618142d284410b5a10f428e8439019a05542ad8b7d16e63cb41fd455b8106068402f80b90c3e1ba4346861d0dea18bc0aa81f30bbe17842ad831302c224cc07a801101f2141c1d98f171575156e04181a100be02e478c85070ab53d5602f80b90c361bcc3028071000a385a7a9c5e1011a086c7a8c29301a93d1620083fb1666104c7788a629e43187437a864f0c5e06840418dfb1e320fe430e86f50d2618bc0d084290182031c0aa80831bf63c641fd8313081e1044209815f16f629c40be80570151299e59b8ef10436299c110809896e7098406080c70106103c208841316e6299c7788057166e3c840554f2d80be001c0384e458802104c5878ef114b12d6e1d783b3076e0d7c1b28e831d562e42573c55515cd22fe27f84039e5a15aa1a6c1a102aa020c008836502c20c4c72241558fc60d3420185df03e60554267848917010d361a681550bbe07cc2678403117e25145b8842f1dc612040418b5b05d63acc37dc489166e2acc12f86fa928b07cc2f185e104ee3c4c2b68b69068625142c648bf8806177c0f98155099e0d347a28b7116b63d3424485e30b1216b42d288bf168d3d362ef84cf0b6216942f0826b06860d4c24682f69e8b05542ae8b5b1e83178c76dc2791d592d6e20185df03e60554267834d10cb12245b4455d8bbe07cc7aa4403869a157420188651c262db2593c5e31e812196201855d075e05541a6808300be16b42d285e1164e2dc428e84351406249c34686e90c3e02e40cc815915b6141c4324625875e1892593c403075e05541a685ad0b4a2db413c8eda928f0d7c1b28e83171518962d685a51db5100e2ae85df03e605542678481069a020c02f842d07b6100c771894116e2384c5998b4304be15ec22686a10d4a1ba4341868d0c4a0edc05c81591ea5250613b8b5a88070f6c216855d0bbe07cc0aa84cf09020d34041805f0faa2dc4493894102b202e45808402928316941d785ad0a3a250459347d587b610b402f8b5b04a209e41398b33163206f43ea83b306be0d947418b6a8fab1a2434786f30d761a74325844d03ee15cc27f85688abb0d344a3855d0fa93ace0a98199108e0bac57249259dc62cea3eacb6d0af32bb416e85788abb251c13481f30bbe05547a38ee3099e12041a6808300be10b41ed8b5b16e215745b58b3904be2bac17581990df62ad22aec34d00be05542ef81f3099e12044a3826907b62d6c5b8842d010617841b283b30d121a3437986e90d3a187c226844708260fd42ae80b902b2127c492455d9dc6097c2ae8a5b0faa03bc3044b5b885a15b42b8857316a313fc5a84947875e05541a6808300be17fc5b88435128e2d6c501868d0dd2187c05c8e8f83322bb2501c435075e177c0f984cf0902017c501835f06ca3a0c7558f07076d3a0e2ef8b5f811e10325adc2631645280e21a85df03e6133c240805f0772141c5914947869a0ebc0aa85ff16e210d42ef81f3099e1204041805f07b6251c2018a030a0e2d6c12f80b903322b6a501c05f02aa177c0f984cf09020d341d785ff16e20f6c4a38403086a16942d6851d0106280c5934b5b875e177c2f08eab0a0e023c2068b0f00662072593c4351d1e2d42201c435075e177c30d861f0de61ba434e868d088e0ecc1db840f06be100c755494787b60d341d781550bfe2dc421a85a50b5a14742ef81f3099e1204041805f06ca0ecc344868d0de61ba434e861f089a111c1fa89471407056405c825104c63d324a3c5730bc2251c2ac892882ab0d342d685a50bc610f42208b7102aa2da431f8a03168e162470988bf8af6147445c88bf0abe231a501c1f301a617841a6843d02aa2da41a1894586a62ba445bc15116b505561a6844116e210f42d685a50bc605545b689450b12384c591851d0a0e22dc45c8555117925160f980d30bc20d340aa8b6d06860d4c576857982a22d8a0aac34d08822dc421c84290106017c2f185e107b6055412f85790b12280c7098b6b168614e42bd894502b23652501c4410bc615e42c4834d16e2055412f83db087210f4214808302a6017c2d685a50bc214745018539160202e40ac8929128e15644a24a0383e6017c5a48eab14052c0630f86e90d1a186c379869d07b63c8c2838b130c0315ec2264579869a10e4300857916d60b741758b5f02922ad22bcc579069a11045b88155087a178c2f08539128e2c0449f85590b0a2512580c5ad0b4a145a2bcc42901060d342208b7102aa097c02f81590af118061a6844116e2055412f83db087210f4214808302a6017c03785ad0b4a14745808b271d561802593c4410b4a)) (q (ReplayFast.packedGroup 6 0x55400385e30b1221a40eb83db0106017c2ef80b90c36187437986f50d3a1a4c3ea8b71166615ec58e87c1089229945b547d58662156c7718aa50106017c05c861d0dea18bc30d86f30d3a18140aa80070bc6162443483db0faa0c4c45447d58c022d022adc0070bc60cc42c481d7075e0554041805f0b5a1694795851d0ab602e40d08b71069a2d0a2adc1f30bbe187c374868d1d7e156a1a6c57b0df50cc60eb80070bc63b6c00381d7164e07cc2ef83310342133c24087d486630f6c003808300be0cc478a80b90c36187430f86f30dea1ba4302862f0c8e22a41898e0916310cc60038331069a3d7c12a8b18869b075c1ed808300be02e42bc8edf04e63c6c1a645798106017c05c861f0dd2191c30d86f30c0a2c3c038800503e90cc60038b43165a3b7c139833083af001c0aa85df0bc6075c77184411c261624434857903422dc459984390af6249e5b5853913dd15e60aa800703ae3b8c2208e130bc616244348aa507b6020c02f80b90c36187430f86f30dea1ba4302869d0c5e1a342bc88a9062618045b848a982aa020c02f8161000601c2434c5df0bc23b945a98935127621962aa89368af3178c2c485df165a2d042bd89f713de157c79184391671075e1ed83af000e05542d685a50bc611042c4851d0c22075c0d08b710df615ec2bc8b428df7177c4fb89ef0abe27aa2bcc05f162615e42838e4c83af001c22086110bc616240aa808300be177c05c81d70c3e1ba432386fb01423b4458987378af622a237dc007088218440eb82030106017c05c83af0b4a16b428e85e30b120f6c37d8b19165210e41898b011d5624a237dc08300be02e430e86f50c5e186c379860502aa054c7aa80710a0e000c5b88ef702c1184679589270141075e2f1800701a6031c2f0815307b61104308821b043e070412782210066020c02f80b90c36187c37986e90c0a1a7434686fb0e6e075c5858b908e6f0f6c1d785df0816103c20d84490af63cf2308c3af0b4a16b428e85e30b1218445a046fb96262bec5a981b9160518fe06980c70bc2087c10d81b7044238f22f5c5eb04b62c4a2bcc0c71cca2c4a201c31310c50cc61ed80070106017c7af84030171001e0f98007066215e431f81f31ed22e0231fc579085210c47a38b8a8af310a4216842f085637ec7898f4716f90cc600389ed0df6001c2bc83310df6001c134863f1c1a2dcc5b643318df6001c1348155010607cc2ef833110ca1cdc5b3886901f2133c492848104be189a39bc5e103e60d0c2ef856d0e6e3c7a432c331000e1bec77181550106017c2208b6708722cec5c5825f10c921a6198800705d61bec55b486581722c7457a861c86631bec00382691dc6055404181f300be21944348aa50172187430f86f50dd21a4c3468b6d14ea3d1c1988f0706ca2c74785486980be15c459d84ff16da251c5ca825d07ba39fa432c6fb000e3b8c041805f08822a9405c8b6d0c3a1bd434986fb0882001c0aa808310ca10e47238b1d17151bee00389ed10d2001c771808303e6177c4a0832b05d626444a28b67099e120437d49919282001c0f9886902aa020c02f85df07b62b9c45b8b6704be133c05c861b093e1bcc4c88aaf13252506434800704d2020c0f9805f12822a3405c861b0de6198434e8b8516e63da45b44b739dc605540f985df0bc2133c7978f4716c60c4c49a85391ed22df25b1c489166d250643480071dc6055404181f300be0f6c4a08aa50172187437a869314ea2ccc5b88b1d1e8e2daa53ac61f0dd21a3430e86f50c5e001c0aa808303e6017c2ef84cf09023d1c1d98331002229d24a0c007116f0f6c0f9805f0bbe133c240894090d3001c45b82dd05d621a258ec36508012b9e00382eb1d0122de45b8ae703422c72573c8b715ce2c7621e8b6895cf001c7718441154a020c02f80b9116e05542ef85e30bc23c845018313126a24ec2aa8585126d280e21e8b36916f001c45b89ed83423aca45bc0071dc6110455281550106017c05c861d0dea1a4c45b8b7108722dac1b28f44916f001c7718441154a020c02f80b90c421b7c33f861d0dea193c31780c104d20554432831302c2003c77f486588720cc631086df0cfe187c374868d0c361bcc34e8ee31e320cc459c44038c360d3437984ff0d3a100a1a6c61f0dd21a3430e86f50c5e3c8c794834d16d5001e0f98007116e21924b7ce6b0bfd22de2148f4c90cb219400381f31e9921964328e8f10ca001c2208b670bc209ac0f9834306a6020c5b18b2300be098c05c861f0dd2191c0a8896e90cb07cc43288b703323da457448b790ca001c2208b670b4a16c42f0826b03e60d0c1a982f7116e39ac58e48b78bc209ac0f9834306a6020c02f82630172187c374864712de3da445b496f80be07d470481b91e012196003844116ce017c1ed8865016a066456d85071c9a07e2432c441000e2d9c2f0826b03e60d0c1a98f4b0106017c13185071d35157612d8e08800f001c5b6800703e616c42d2855d1eae2194499cdf31701219621a8b988abb001c2ae81a10106017c0f98f571e5602e430f86e90d1a2e6450185df099e12047b68ea28abb05542ef85ad0b4a178406380d3087a110421c8e470c7e2c8c5c5851d0a0e27a449989ed0a720cb42aa8f5b12de27ac148821a800f001c214842d085e10ac2ae8dfa800f001c58c815503e6) (ReplayFast.packedGroup 6 0xd9477083b9157e1a3c0dc86bb0c9607da471c83b05f51a4e2ef85e10d251c760038f368663021431341d783ae034c063800702ee07cc2ef85e11c8e10e45688b8b02f614e4017821f1675075e0eb80d3018e001c0bb81f31cf63da421c83310a722df20ebc0d3019a031c1a6800702ee07cc2ef85e10e3a20ec0bd802f01fa087c78888a5040213fc21c81d703462aec55a88b78a722aa2454cabb114f050454d41d781ca10a40eb86f78dee2ad2452c83b1e4d21a65a08507161d1c76003817715aa21a4771871c90d3001c56a826507b6039421481771582141c434871d88721c72434c00700be3bc47448a5290cb1604554486384c22c3a421c50515a51f561868ac90bbe178404581f30e6f05ec07e814115110d36136800703e6177c2f08441069a2b44349c08b1c5a05ec01180fd0d2603521a6c441000e07cc2ef85e10e6e0d347898acd011638b40bd860901fa1a4a3e0c3f51b391cde3f18441075e22dc2ff46fb959a20ec0bd8ab301fa050454746f782822a42349c0ef032918fe41d8aa90bbe178404581f302f603f42c0c1411501156e7188604869b07cc7ab4331800e07cc2ef85e1159a2cdc733817a83af017c0438e871e45001e3f1800682ab2c645b885df0b5a169428e8b690a0e27a2003c0070ab5004602f8f32800f001c00881d706620d3421480b702aa020c2ef85e1169a2c9c5918e4310c60814453434d869a2d32198c1d7000e05542ef85e1066216041fc863f062624d449d856106b22bcc1a589188c7f075c2c080110bbe37bc5b88db7086a2e022c0c33103ae10a4008800703e616c42d28b6d164e24cc00381d708522c9c008843116ee2e2a198c1d70022001c0aa81f30b62169419883f90b0210d4571808d0dee24ca2c0c5df16e20d64579834b10ed156e0eb80110bbe2e6421a84331cba2e021fcce5f16a50cc60eb800706622ccc58d8ed907e23d62198c4291eb9075e003815503ae0cc41fc8b671c2618442ad805f00de177c2d685a50bc2218c45688a70abe081429c8555114a238c6db851c8ab70cc40eb80110699110e02f863e869b2cec138834c87f3001c00883f907fe2c8a1fcc1d707f2094c0f983310bc209e41a1834500be382432186f30cc20a1c2b984410ad90fe6198827903ae00441a6c1f30bc20d0c1a2805f1676023437b8e1b043e2c8c11081b704aa38f2198c01116da0cc41a68011000e055418985e10bbe24ec49a85e30b1221945cc433186623b8c0088b3a869b00441a6808300be075c00383311dc63cd405c861d0dea193c317892516da004400381550106177c2f083130eee05840af800f01ee05f41058221044a088c54a8a6d160e2c9c02c80c1014d0cc61fc8f6f00220d34041805f06623cac00381550bbe178c2c48b991d3613fc74f86fa87f30044198800702aa0fe2201c21d04423a9a1fcc5a50b5a0ebc28e85df0bc62c8c2c48b990a0e156c4f5434d834206645724331866200440aa85df0bc2100c5b64331802217845918b3b16da09840468273043e06840db886883af00440038b4c8023001c0f985b10b4a0044214842d085e10ac6fd85811e8237cc217842d085637ec0aa85df0bc22da45be8edf0806389a050c5df1c0d004600381550bbe178c008858903ae384c05087370f81075e00385e3002216240eb815503e6177c2f087c108860cc477188a9069a15ec49b831316c6133a1a6c01106623b8c552808300be05540eb80070bc616243e088a9034202e430e86f50d26193c317861b0de618140a985df0bc20fe2198c4430f82001c2f180110b12075c0aa81f30bbe1f541a681a1033e0cc21a6c0111e561f0400385e30b12075c0aa808300be17844728b71163222a42bd834d011a13fc7538e170442210a472c0111e56020c02f80b90c361bcc33087c1000e178c2c481550bbe1784472857b13ee24dc196828691cb0044795808300be02e430d86f30c0a05540eb80070bc616243e087d500da110c59488e500e20f441f08b7b06ce0f1c24084911eda2aea472c00510d1110e3e080070bc600442c481d702aa239477184431153177c5b88b69166615ec6db892688873b8c00385e3002216240eb8155087a24a21fccdfb16823bdc1fc8443115124a62ef85e1170e2cdc2bd8313126d23963e080070bc600442c481d702aa10f43ea48698106017c70c4443926e110c1fd47d58b5a16945c3851d06991f0600381d7168e10f40f985df14ad004600880070af311047a04011800e00441ffc441164d00460eb81f30bbe110400881a1033e2da4198ce61156100460eb83310882001c0aa808300be177c0088b69163236dc7ae825516d62ccc05c81bd0c3a3ce437a85710ad218bc34980c5017e15cc7538221044a088c5318aff00aa02ac053840f02fa0ffc102815e8023001c2f1858d0106017c0eb833104ae02e430e86f50d2618bc30d86f30c0a11040aa85df0bc215a42bc83131152058449b8011001e110c79c83fb1d8915e6220856d04e615e41f28b3e8663001c04185e316862d1c0d0843f1eba3c4c5968b131ebe06f479c858d0ad1075e00381550bbe16b42d285e3075e0cc42c481d71c26028428e834d0df62c4c283855b91ca27a20ebc0070bc60cc42c481d707b605540f9805f0bbe156c77188690f8206845b884cf0af60d342408b508f830cc42ad8ee3154a)))) (q (q (q (ReplayFast.packedGroup 6 0xc3479b80110bbe1234267401181660c34735801116d62e4418985e9128500462d2830d0b5a390405984031cd6147473b8429018200442f080f716322da40bd8b7106ca141c05c85390c3e055449f86e902ae1a3441583b507a23a3207bce770852030409985df0bc20c4c20680f7126a14e457980e90172187437a862f0c9e3b4c0af440d889e3a8a07bc3131cee27cc21480c100d22ca457981bd01d202e430e86f50c5e193c105820f04420fd46ff815b000603dc74a8a9b14e2014c7114403800e16b42d285e1145628dc5208a4b062614e4735851d1e7628fa186c44112dd0aee5c580e915d505ee5b680e915c902d60038a2501d22912059cb3901662d042198b0f00c6001c51680f100d200447208add016a05ec05c80db03e71b5452d417b968210cc58780630bbe187c374868d1cd6133c59b848106ca21a41dc40b595ba2ce45a08433161e018c00880b5017203a459d40b5968210cc5878063000e28b4078861f0dd21a34501836510d22cec1da83d107a62cd403ec05100f902ce0038a2d01e201a413684410bfe15c406a8019005201d41e0813c8143012c71140118022097412d8b188023218c599400783e60284201800704ea0bac00880b3108e10e434940b3800e384c05040118142001c0f985e104ea0b741a1835d0022028400381f304ea0bac77186930af211045b34011814217ac003c1f30bbe1784059808f0df602cc047830d080602c405a80a1000e07cc2ef85e115822b140088ac304e20d0c10f83450066110c2064011861a001c5628ac10bbe02cc6db8acd07e2100c05b80b1016a028402f801116ce3a947398e4d07b62b42008c403016202d405081f30bc209e421d83430ada0d142b98010816702840f985df0bc202cc045817b005e398c059883b01420aec5b385798806001c0bb882d0a72383a15dc0a1061a15e2059c30d080602c405a80a1000e07cc02f85e115822b14059808d1c3609c410f8221068606dc15d40b3800e2b3c20180b1016a02840f985e10e3a2b0c13c8343068a004405985730c9615b42b586bb087e13fc3478ad11e462b322c0c4410bfd100e38f80a10fc617ac38f8403061a177c6db80a1000e017c2d685a515822b3456282550b022d9c28e84350a0e3cc439e8ed488071c7c05084030bd70bac16e8007158e052454e4403814216c42d284030bd620ec45486259d960d4c17b45eb81c2001c55e4403814207cc2ef85b10b4a1784201825106861894045883b02f60bdc0178353043e17ac72546258bc202840f982510686001c5608255158a0d4c55e8151158d100e38f830d000e2b145678ac1080610ac5684403800e2b3c04380a100be02e476a861f1c922b0a186c0a1000e07cc2d885a50bc209ac1a1835305ee04cc41d885902a22af2050c00701421f520ebc42908623c4c5b440a183ae001c20186251dc60c3431f80a1033a246441d8abc8143177c6db808f07e2001c0f9805f0bc2190c6fd80a1159a3b64071817b010a00c4206840b0852103c05c8b810c3615ec379869d0895190e2ef808f03e6178432186fb82f600c46d346f78af61122321c00703e6017c2ef8ac51c822b5407184350172187c374868d08723a0c1af836915960f5c75f83b28c7f10ec59346258bbe100c0f986250872133c24689188c4b177c2018db7011e001c0f985e10df6075c20185b10b4a238c7af858107e2001c02f8ad5158a2b04752843501c610e4741836915960f5c7aa8e4d001607da2c0c5df1b6e001c0f9805f08763b7c741803106d2379c5658ac5159a2b04561803f07ae038c03886050de6190c4218e72880718942018ee30e3a177c2f0808b03e605ec07e883b0dee18942018ee30e3a177c2f0808b03e605ec07e883b000e05dc77185808807189479581d70c7e229400381f315aa1c745628acf159a2b0404384330806068c7358a9c8807038c046800702ee017c2f080b90c3e1ba43238e9b03ea154c0db84028c7f189431f8ee310ca1c722c0c8390b0214e44534839916e2aea31fc1d70c4a3cac31f871f83e620e231fc3af1ce2001c56a871d159e2b044728087000e2b140718f6a8c4b075c2208b2708821894452800703e6177c52b8acc8c4b11040eb8b2708821c7c41d891903ae22a42ef85e1011607cc0bd80fd0c4a09cc31f86f69233068c0ce8aa0915303840718ade8c7f10c40438f5f0bbe178404581f302f603f441d805f0172187c37486470c7e22a4553814114fd22a602f8e088e3f11040eb8007158a2b3c12b8087115209dc2b884ff15a61c7c472c19d157922a60f987378bbe16c42d28409899e0d3624682fa861b3c5479a8b2c83af001c0f985df0bc2075c564830d01161cda0ebc34d03e6177c2f181d711523b8c13486930e3a023c204840d1e921822454c1d7000e07cc2ef85e111ca22a40478db7081a2b34018817a915323941a681d703e62464349826710cb177c2f0808b03e605ec07e883b11521bdc2ef85e1011607cc0bd80fd1076001c0bb853910c922a62ef85e1011607cc0bd80fd107622a248cc00703e63da456648e5869a3cac0eb800703e6017c2ef85e1099e120447283f1011e1034019803106be379c56a8ac11d4a10d41dc868f0d76192c40e800700be3b4456148e583ae177c0f984cf09020d347958839075e39c4003805f15aa2b04567871d0a0e) (ReplayFast.packedGroup 6 0x9ec5c8417b837e07b203cc01100ea0d640bd8ee3037607cc18981d700d601cc2ef80bd0182133c24f807883e7178c2c48b2d16822b7459d834b0af617a44c341d78bbe178c2f0804d00963a2c0288207084a200440183f50ffd06ee008807507fd05ee771800714620ffc38f4075837600440bd800700ea28da0ddc1bb000e2904008817b00e906ee008817b037601d62f1858500e906ee7718007149627cc516417b802209a422080b30ada15c42b984ff03762dac0eb8b6d02f62da45b7806506ca0f645aa41bb802209a4220856d0ae602cc7718e41034206ec59c8b8b05762df45c7825d00ca10b41ec8d94837706840088269088215c427f856d0ae602cc7718e4107e603c422183f7052e08840f9825d0626102410683f915da2ba457880df06ca0f6452a83b512021a2c56c86f50376193c76743f984ba0884059844301e209a42b884ff00d603a406d85791c1a113c0258365037601dc76783d10caa1a441da420d862609741108443034202e430e86f50c5e193c1068ecf001e00140dd816107ea05541fc844f960e08fc5364409816611042f0806100ca1bfc55981ad0c110fe6189825d088606842b980b90c36187437986f50d3a18bc327820d1d9e003c3e0816083e7110c771806b15ba07cc59d43f7802202cc2218ee31c8209a4220856d0ae213fc0d083f30ae601ac1a283f7062610241fc844f0af22bb406f8a548af303a406d8a6c889f03c436a444388623d8a204c5e10e510fe612e81a10172188436f867f1e390fde07880b31dc601ac56e8b3b1eca07ce59f8b3701d20f640328365076a1a24379869d0892104c0f943f3800e28b405a8a45147e292412e842b00ca0d941a8c3d91cfd02ce21f8f1280eb100c07882691dc601ac2f1829b0daa0932008c0751582018c567808700222b247af8ac502ee178455e819d0696039c0598f3715aa023421980b90c361bcc3308e051e1a08842a983f3043902ce0738ac906962b0403185b10b4a02cc2188acd05f63c9473540b3810e0d440598ad086a3039c0ce80630172186c37986611e1902ce2bf8ad280eb01d4008835915ca02cc5b88b430b5a16942f185870a322dbc2bb83511cb103de033804f00ed02ce22085e30e6e033c756407581ee00441ac84431ebe068404180070bbe02cc5208b1f16922e4457580630696039c1fb83f9009603b403a84290af10fe65a48aeb01ce020c53481910302204440585611cd10fde5a48aeb06962e441ac85e30bc22ce4189891d124609ee2aa8589123d02ce0088359088602cc13d83f707f2001c2f58a2487f33d7c00385df06960fe4515804b01da01d459485ad0b4a178c21e85891646147420443f981ce0d2c0d080830bbe0fe4219844f009603b403a857980c602342f080d304360884702444f8342020c0738063086602e430f86e90d1a0d2c00385df089e133c2408f6d143e39ac7368a3e889f023400385e101a6086c1108e5287f30d2c0d08083000e177c525804b01da01d4031808d0bc2034c723821b044238021fbcf5f0342020c2ef81910416034c267848107ee2b6c5798f0514aa018c06e80b91eda187c55086e91cd61a347368ae887ef0684041834b01ce0fe452c81810e120fda1fcc1a10106018c1fb818114e210cc7b680b914a2187c75086e906ca141c34683b887ef177c1fb427b9ebe2c4c56f83f916a61a4c03181a10106177c52f80db0172187c374868d0416034c26784811eda2aac7358e6e841702342f185e11c66086a059c01106b2110c7af81a1010616b42d285e304f61c7438f80670416022407680d5087a162473b851d0af20c4c22785ff0c3a1bd43278643037a02ca321c5e1041e14e4579834b173a247a2bccb4115ba2cec1a584098af63962105c01108860d6438e85e30bc2092c0c886430df6004422183590e3a064432185df0b62169420481bd00c60c4c7af81a1010610f410586f50c3a15e4227c44f1701082e18980830c9e27cc105822514e1190e7af8b0f00c6190a38fc0070bc2292c5168a250a720c4c787471d965a27cc5a94443888603de2d885a501ed1bee56d88cd14b101d6267806700e91a4e00385eb1461190e0d080830bbe2cb452d8add030203741a583f7836a202c404863b07ee1d0231fc621017117fe2158ebc8bd7012c0338e2280eb127c03a4579885602e407580e915bd110e2ef85b10b4a1104204440d96da2dac2f18a63084606442098181102d100e0278db882b3012c6dc40f7835a0bea008c5a50b620bec0d68011000e100c51040118022001c2018a368023020c07b85e100220234133821b04423bc477081a10806001c0ac8a408807004404685e104ce100c10f4159800e292c2198a2b00c60562201c0f1061903de2f08011011a099c10f80070806030407b830d144103de0088403087e03042f0808d04ce087c00380f7061a28da201c5e1011a099c10f80251ea615b207bc08301ee004404682670bc2086c1108ef11dc239dc7b284030bfe03042f0808d04ce0c3410f4403800e0564520430d804a057e00e807282b3001c5158a451452285c13080430826037c0aace91013100462d685a50bc2004407b8f370342067c5b58b1916662dc45588e6b0a7214745b481550a0e056449f40f781ee2b240d1830d153903de0d0819f061a2ac2059c9f3165100462d885a505f6)) (q (ReplayFast.packedGroup 6 0x1d723e4c087010a150c3e187c9123f13542a0422d810a02041e7822d04fa16323c3c91f0f0e17c43e7491f8a8e021c04282910b12154429f87c8896b115425a491d80c61a3c73e8e151d0a002c0fb4919810e10cc3424901803607a2472c36707ce0f1a471ca6716be0da421348cd9d521a2a45fc36507ba0ed42ad8070916f061404a48a98b8216f40f748a7807e038c1f18070914b095c1a5862303e60cba434c0dd082a011404c4867882a01140aa48659862105c68a4863834a040c0b948598a9a1092423c0c1017e15b2421c26b0fda0a6a41cc109055205ca417c0df008a105c04c482d807a01c2284c5090a1e16e2415c4ad099d138e27185b890530dcc1b885b88b3738740fb43158b360c52413c3cf045520761358296902f0a9c1674815887a081a408c02f024d202e340844c9013006c6cd480386720352400c1af0e811ffe1b083b28fdb15142f347e380ba0e923eac6e907511f060fb8013076915be220856e8e8309e46d0473d887a0f1a39bc2a306291ca620b80968e3f02fc05e83428e3b070c0f647098b76179a33dc2550a0615dc6da81f68b3719ec2cd456f84f215ba37fcec300e11bee28286f986c20ed237acecd0d411bce21681548ddf0d9c1d446e986da0dac2dc4245848a179a373c04d1b350be617c813c8dcb013c6cd46e39d9a157217cc5d305e50bc617885ab05f1055604081548dc3018c70b46df80c63a6a0afc06302bd1b660428ece8dab095c7864401810e1002369c08716391b460328ed08d9f17846dd46cd885a3ca2362c05915ed1b0e05f8dec8d7b177c6d4407180be01c20adc08302b507d603181f48133020404c415d810605720b0c08302c10ed603283b4812b020404a43fd810e0ff21d9c06507650ee603283b8876f01941db41f780c607da0fcc06303f104d6030813487f7021c1fd40978102025a107c085041d1aee0348e5a8d5f1bbc36140158dd20052352c6e90d991a163798f3e8cf71a1433d46758d0a19d232fc6850cbd1a6635e86ae8d2b1af434c46378d7a18da349c6e30db11a3637186c48bfb1be42fe46898df21b4a341c6830dc11a1e34186d08d031a0c352467f8d761b3a320c6bb0c8118ee36f863a8bf71bd42fd467d8dea1a1a2cdc6e70b3517f6372859a802b17f400a45fb8bf6005232dc31303420974197455d80c6157232ac08d1b7d193e0468dc0880b023c20240af811202ba055c089015513de2de84f685a7170416942d58b820b52203c08f080d102e047840a840301ac100421f811a087a10bc08d042d086604682188437023410d464b811a363a10ec08d04390c8e2f08322897f177c25f43c980da0f2203dc06700f502a604480a8814f022405340ad811202b209ec069027913d62de84f489fb16f427e44f98b7a13e227dc5bd09f511fe2df847e80ef019c03b42d18b820b4216bc5c105ad0b3e2e082ce8653178419443258bc20c92190c5e10641191e0458d8682eb022c0ba4173811605ca0bcc08b02f10f2e03683ca879b01b41e643c780da0f1a03ac3f100e9190e0038ec08c5f17046d7462d86de36aa312c04f1b2d18860038a4a8c3f001c522461d800e290230dc007147d17fe0038a3a8b03001c51a4579800e28c22abc0071459113e0038a2a8887001c514440d800e2892204c007143d0ffe0038a1a87f3001c50b43f7800e28821f9c00714910f3e371865a857715242f3427b8a9a0922106c20d030205fc608420d9862060c63c420780da0f3a0f9c6bb0d010286130806303423c740508e0883773bbc325415f84c206841898e090666028632386e90cf901d600885b10b4a01d441d862480eb083470f807501e20284046815f03e5028603a80f1002216942d8820d05ee06ac70f85ad014206440dd8e6b0b0214745b38e5b040e1c5c0bb819101e2177c2f18e5b040e20a44198f431b4a20ba050ce1f014106ee00885a50b62083417b81ab0bbe16b42f181911cd6160428e8b671e6e14e45878add14b62cdc0c08507104e0fd4211881481731a0c34a40758bc2004413585a50b62083417b81ab0686387c0038a21144a01d40468ef11c36064450b827b05220a3c0c080d50fe21fb42aa8441149501d60038a2b00c628840088a250332178413585a50b62083417b81ab0686387c0438a2d04b606ec13d808901de01d406a8b6708523da405a8a3f01723954768427b800e289451085e30322285c0c08a450846104c40b41bb800e28b45108a25033206ec29c8089018e292c0c88a170ada06041488e2f0e050836008826b0bc20d4c71b41d78de618b20ddc007145628b412d853900ea292a039c55712e1004600880731076001c50f8a251ca203f40d48de680e708340eb806700e6388c05e81ba841b03f435a8de683f700c41d541f38bc220720ebc04d0116177c2f088668377065471640b380c2018c5534075810e018c00385e104da291405a842b0172187c374864700ea07ec0db81bd043e28b203ac26d000e13fc2b8843f1492141451f401180ea2b3c0088ee31e6e02cc5668365086209dc5648ac304ba39045688ad307b22af4032819d01d202e430d861f0de61ba434e868d117e0ed203cc3eb0a2d01d603c8b6b00223b8c599807507fe2dc429c8ae5000e28dc03580a1081901e603a835900223b8c2f185e100f22d245758b3906960c4c491891d07fe) (ReplayFast.packedGroup 6 0x1c5b7814100ce2f425b8c3530b192dbe09f8006960f001c09f8b0695b706e456d4b0796320f6c5834b6d897605d25b5c1e909f50f5e1eb8d7896c716cc28d4b3396660f841f18d7e9633001c5b5810f16322d8a5b5c00702962d8a5b4c18516d117ee04281bd0bf52da606d809696ab2d545e04b6380ce01b40348bc1000e2d5609f8bce96a716cc23f4b2d87b22cb25a8c22901312cce5998d72969b150c5554603828a334a225c603089507d60dc81f496931ac433a82c496830fcc2f34b3b837a1b8259ac25b1d2d2c9e2a385e69637019c5a08578961f009c00b85bf0b7a0ea2003cb0f000e2cd458d83d116760f4c5934b479e12155a593c067168e2fb423e8b26968f019c1f98b469687008c00b85c116852d1e0338a470bcd2d0e2df812c968303340358067004e3a0c59fc0750c392cee5878007166a2c6c0338bf4966f2fcc20a8ba496370f440338027002e0f641ea8beb0c3e2c6a59ac007161e0f440368067004e005c30d8bef166a0f7c58d8be6966b001c033806d17e1001e00383d707c201b40348cd5028a3472003c007161d2cce1f28d74964f009c00b83a90a920e9258dc47d164d001e00383d1004e005c58d847d07520e9415dc5bd05752c6e036806916660f6c58d8ccc966733440a28d16964f0ea41d28549164d2c3e587806d192e01b40338bb307ca3262587cb0f07b60f7464e4b0f80ce2c3c5da4b2d87aa2faa594c4d909ed2c9e011801714aa04b2591c66d05892c7e66481451a0d2c7658e8ce5030630ba58ec18502fe309258dc1451a252c6603680691962050463b43fb86ca0fea589cbab173e06045d44b0f80da019c5db83d917652c2e036806900ce2f141ec8bc0960f01b40338bd307b22f3a581c54309e92c06148835c95e301a40338af095ff173418585dc95ef152c2f34adf8b9a0c2456f4af1829e2bc457b8afb975e051c5d34af780d2019c0a68af3827e2ef2578c069029e019c5dc8bab02862f2a0a7c14f02a205140a58c58829f053c638814918a9053e0a0814f19552bb60fb862902692bae5e1813f17692ba60a2814b18b52b9e1ee8cda95cb045476486730d3229b2571ca631d912b7e0358069054e0bda56ec4d90a352b6e12a86e083a316cc2db81d095b306e4564c26303ed1bfe22386d98dfe1a82329c04b159118ce0288e108c2f10fc1e444b9818202fc2b8415b86d21012002c4b91bc9000e1898225000a056c001800f0c2d001631986310ca6185436c80050129185e129861695a7067c07c813495a3016c23e83aa9597062c0984ac981da01da563c2ff10b92b160c8819501fa379255fc13d05f514ee1f8853a957b01ac100802b01a92aee2f085e6956f116455ac5d30b712ace0268df485830e0423a86ad0d621a3433a84ed0b2e0b02274c4d509d129962c8859314c92ac61bf852f09d115be2b78b66955f06440c7805301552aae26c84f492e313dc27a805d12e12aa6156811d05a92a9e1c58399006907ee00d81fa815f015c0574aa5811202342a581e30499166e2cd80709543352c62382251aa12a760898a6c95372a6c60e841118312a6e209841519a12a562e585dc95231a642364a8f8a86179a546c54514e92a262758a818d1a19c252bc089011a0a4452b4a7f8cda37f253ac08f0112108a538c4d509d529460468a5114e206040c18c6c94e32944044808d180a05fc61447498be61d2252fc08f0116297a3b5ca71022604443b54a718e0a04543884a6d88a611ba532c46f057f0afc531c6750d61297e22d84be94b30224045819094af151c1254a51811202340458c2119c2061463048bf886222fa525ca51149631cc0c18c2c94a329446714a558b82179a529c08f0116118425f4a5198c606146114a4b82fe06046054a4984de071c100489b84d22902448c0570155221644d889106fe22120e6c1cd039e16e2522c5b9039e0c9a520c1bf040128fe2088417189928ee0778235015528de1338218946b17b42f98a0a9463162c4c24a2d8be617b44d14985945628b42f785f1130928b650a85f7131128ae2f989878bda17d44c3449988c612641b985b8945313542764a2580ba1f52510ca1701aa022c1934a1f8826104460646d78d561b5a30bc2250c2d286e02c812c8c2f025430b8ec6942f023413880d49407017401a49f389be27be2e885b893db10d428083b493d7034c0608201003a01da3e7c57b050d0f3621e83cc8f9b10dc4f547cb893a127c1d2429f81de02aa14cc29f017e0a623e4c335055e0c823e1c0a503291eee42d885d0a5621523d9c4d309d51e7e2e685dc826303f40b9412b8262006c095475d8b4a179a116c75d0f9a1e7c3dd8083010e129411687b28f57130c203479f8bbe1d743e685bb010e02043e787cb0bce150c3e485450f861b6c3d5869508320dfc254879e8f9f17bc3e749eb86de0f224f4c5df0bcd08b611684b49327150c2c643ad89ba077427b43a38746007c1d6499180ae106c4b8c369074908b635c87cf0bde08b43e5496f85520c9a2cac6a90d8213a42ca846c928f174c17a49458b6613dc27a805d06d60e924a1c6890cad25061cd84fa927f137401a493b8d6e1aac237493789ba136c01a493585163d42499c12305a924a632f822e924f0a441ac49258522162218cc2a306311e1e0438085123d1d762f687ce845b1a4c3e4822d0f0e))) (q (q (ReplayFast.packedGroup 6 0x10e45334e0988c616e2703c11f1c0b079c16a4e01825a063a6ffc65505ba0c825dac115176937ee21c84069be713646f64def838228da6f6c3c11599372e2e88dca9baf150c5944dcb8782146a6e0c01d00660e924f7c5bd09b227ba6c3c0c31b0d36fe15a83209b77022c0158ce49b6b2d4419a8165027a0bc26d7c32106b236ae13380ef05350c961918325011a0ad26d3c08b011a0c926d0c16719c90ad615a82b70069367604580890325365e06980c105352a3e2de8a8e9b2b0e6c1b48406957f0cd41578abe9b1f146c28c8d8d887e0f1a6c3c0cf035e372a45bc549116d27ee2e682af06420c8c32a816502ce2afa4ddc9fb070626ea5dec7c9066a2ef26bcc369081535d60a98b509ae7014c05349818a8e2aea3dbc7b713013546018801f024d344e2e884e10b71341e32a832099cb0c9c1918ce184e20862666c5bf1993151455d4cab9b1a176264cc05b074d31ce2e785b89847308c5144c718876162a1bbc54306ed31b62a18584924b150c533840b087624941bb4c638a8e2492630c4e915232a44363483d83aa20f262dc38309692ea65d487fc98b301741d445958706165262ac0c101a60a5a626c59d0b42145a508cc191421311e101891e857f0afc23a468f8cfe1a3a617c91f04061f22616cb1b0d8d30a615787c9066a1734185865505e5309647f85ed11f924fe0e983790e410e7e27e84f7073e24fa611ca8105893066773858c97e73bec2c64bc38ba20bda596c09f16592ef632a8ba6976b0afc5364bb385fa17725d4c5ed0ff50dde019801f06ed08be0ea8093045d2dae2f689d496d310ec06a4b51855e0cd41914b2d825a064a1bbc37706d22daa054c05501512c6e34c847495ab25742f889be959b173c28b4ac78bc20abc4f94ac186de10dc2034ab78b7a2aea508c43b0ae1274615789cf86820c824e6c2790b11272e1ba810b1b5a2d7a4e1c529115d26764ce85f10bda25d24cec9770bea27e24b4c9690bde17b44eb496993b217cc4ed46ff92d217c437f496992d217d44ed48419d6217c4420499993321b462fa86d09333245c2f888f4932f099c10f4963805e00c410f80d316bd238606780d111c12586018801f0259250e00f81ee9253118c01a4915861e2bf2473c6990d8d239621d827311c3087c0198b5e916f0e4c55547db834a040c0ba46d78dae11ba3ebc06502a91f4e4e8855913951f462aa855f13311f3e2aa855f13991f1e23285b8896b11543de84b48f8b2d2423947bd9b9e11b23dbc30111811ed62ce85e68f6310ec2c447ad8632375c6fe47a38f4625a42f789648f4717c42fb89d88f43154c4e7479992c217c44e1478793aa17c44b147618ec217c45084765932e26723b0c8e112fd1d661cf874183ca13ea39cc7390bde17b450747399d6a284a398c5ed0be62452394c6d50bde17cc48b472591ce2442390cb4908e91bfe2f689668db7071c137821e8dab24542f68912825f03f409746d384e615b2368c5ed11ed1b0e07286fe8007095c001469b81d61f3a34bc0890e81010e0218b508bf7018c2fd469587ba2cb232fc305158d19762df8ab68caf037c394464b808222da29fc5450b19135e07386d489a710c4369422d84be1b420bcc04116d1032e07786c28193020c2ef8087159e36dc566808515863b8c5608edf15aa16b42d2822c80d3177c2f08179006238ac0688b5f034e0042013c5e1004a032c10f80230192379c720806900ce10241fb80f900da186c01385df019a2d7c30e8431163601ac2278255099e12040cf8e290c4d13461548320800b06a400244a784de192a20cc7310e4a134c04180870102021426887d10ec2150c3e281d5045e196432b865d0cde373434a84b308321ef41bc838306fe1ed43d0845b08fe129c08787590fa5134639284d30e621b6c26885430102021439c87210f621ce40ea8720845b141c28e822c89a3134c36d840f0eca153c0438081010a1e1c3eb87990d2e1a6c344865f0a7e1504117855109a2135c0e9822d0b9613e428b879d887a122447247998f0e1f5c0438081083212943db837d09521e8a3c3c5ed0fb51b6e04380810a96151c3e387870db61a5420c838306fe1edc25187a28ec31f442a387608f130754117475986060b12398c5ef0ea51b7625484a50f3a0e0c3cc44d389a6152439844d38e72020404284d30f121d642a287d10eca1e1c0ea89290db91d663c48081010a1d640ea87ad0f6308bc4a187868f13151c2a687b089a7134c390854d0e61134e040808503aa08bc32c86570cde1a243c387890b2e134c15e822d0be60bf454a87d28f13021404081d5045e195c34487870cb21abc275852b0fa617dc57f8788974f0abc1794a6d822a29b25d2c02f003607ba5cec5b705ed2e661548322972b0e0c51445318a5a14c25c8c5d30ba20f2a5c7c3db1665266e4cb899b0aa6267a4cbc5590aaa265a5c5c5d109b2145a5c3c88d0a4a22225c2c0f105392e0644385318a6222ca5bec3830702220a002c10b00091d0603380ed0e812dee0e081ec826306a40984b7789c200d232ac1c70ca9012602483df09ce0e1a2b5c2970a8e0a722b4c56901a615aa5b9c26904012dbe12b80eb0afe365258cc057014d2c2e03d8df501822b9e00f83c69593141c564400780d2019c0038ae716162f0a573cb19000e01a41ed8ae6960f11542364007960e) (ReplayFast.packedGroup 6 0x17b448888f909aa14bc65588fe883b178403985bf08d6179c664849d083a1f245a8833502ca0d6413389f70535107622d841c8673178403985bf08d6179c46e83390a9e0abc3e48b51066a30a4276820302ca0d641ab827d051a0bf410c801d093a1ef423c884d0cb30754337865904550ce62df8cc9055e2d4419a833902ca36bc468819491bb01cc36784a510b911ae46f80730b7e2374664846b0baa128c24e85ed0bea21044b6895f12aa135418185c70a5e32ac55848df88d6175436789988b8b17142e389e48f57080c46f44ed88b605ac67280330f0d11ae36780730b7e128c25288dd19921eac4cc84ed031e05ac420815308d51eae3678073094a16fc46e8cc90f5605ac420899909da054c251846b919226742f8846a8f5711e415785bf199212741918ce5068200cc3c389f7155d1e1e3d584be89db1e1c0ea84ec91bf0fc42a048dd80e612944c248d1893a11f40c58e750841209e1b383ca8fbb2f5465c814519ed1e1e41e88f48d9f2e9c03985bf0f0e3324154812305aa1b3c0b58165093a1f72235c95d08d6254a3eec19500aa1ef60ca89f701551e96297852b11151e1e03982a91a0e26123b0c0070f4901ce157876100e62e9c3c347998dda17623b0c073055e2e9c3b047879b4229643e4833506b20a3414a8219003a0094096819512fa02aa3b0cda10f920cd41ac8267043236bc36bc01d025a0652039c0730d7317d435bc5ed11011ab62e8851880e70abc03944cd8706262a25ac9a30be2254220ec16b083a12fa039c073094212d43568840896b01cc26684a10d6e1ab426086b9133a12d42f8895c8d6f01cc26684a11b42269c4e984c1138a0fd424484c7093e3be453383a3131a0dfc6b88d15199e35dc1ed813f17d22acc64944cd80e6128426686ad9b42122c77c87c9066a390a353c9a50bde2682266c841099a2344276c5f111e1133626686ff130a15142f08a55133a26640ea849f019a0e044d284b38be2254a066ce2d160d01ce066807309661ab435b84ed13c626e44f88453070611b43538dcd1aea12c2276cba709da054c36b84b5070623744ee895712151b5e4d789ab11fa27043de46b993f212d44df46b7819a01cc25986b182d62d42356c0cd00e612cc4e989a716a2054c0b589c513820fd46c486b90d2630ba259c6ff0966267442084b515a912ce42089850d5a12cc37f46ad82d613b67008ce4896705ac191832719ca007436785c1059e0b84522845102d61b5c2a881911476162a039cc2900e511ae1bf84b280e711ac0a9816b0ec238c4039878709da115425886b70d562c1c1c185f112b113b64dd88eb12222c1c0ea86ad0d621a3433a84ed0b2e0454161476188d605ac71887610fba1e6425a882713591f76235815308ae1f7446f84b509621adc3558b07070217c4254894e91bf17c443947dd913e12d444c47618ec21f744ef47618ec226c446f89c7121a0e0c4abc45303aa2a42413c5f112ad1f762f8896a8ec317c443b446b8d9e33947008309059d03366dd846b0ec20ce43ee8545104e133c0668439084625f62a28827013e3692413c1651b0d1f763b083390fba25f44e085ef11da2e9c39481d50f922d4419a820302a60d64258827d104e1ae24bec3390bde27d23eec9e713b627e42298ba716a2245c0a987bd8f4629b23b0cdbb0f7a26142a2876112fa027c2f8878d13f636ec19181af1b491d860b58761004a33923dec5e111e21f744c2854514aa245c0ea876112fa027c3ee85450bc229546648dbb0f7a27ee0b28da492fb15144bbc4230872238a3dec91713b636843678ce5003a04b408a8a7c8ec305ac19183271b86130c2628a1688d730a42f08e1f08d61d823d1cdcf096111ae4bb85e11c3e1e8c22a846b0b9612a44fd87bd0be22544724897c8f7b268c7248a0a88d71e8c22a84ad0bc2387c2dd846b02a612a44fd88c70be225441c087bd096127ee2fb85ef12aa0e042968c608f47178470f87a292ef30a44bb49f78182133a19cc16b06460cdc19c8e4a92ef178470f89fb067e0d0472589770be217dc4fb497792ee17bc4b94e4b9b7605ac6728dc3004a130c06a498b8702262a724c3810a4631824e0c45508ae27023bdc0070ef537660e08dd8899b17840b58461099a339419385d30b820732540ca81057923fe47c8ab111fd391e6e3835c9c8b15fc7534e278b9e16e45bbc4df16ed2cb66898034871b0e3423f4a2180ba0e9c357c03303d913366d0816b08c20c8c67284bf099a132c19f801d004a00cc2038b2d144119be357866f058a0af408785971c4e11fa259ca2907ea1afc6e684b29c87195417d4c2d8a8a109a5d3c2a91b422e9a5cac383185a2e526dac46313e52e9e3e48335060e19545d385d31b691b5e15486cf064e0b54101810f0dad390653184729c7b075442748e791ce2e52540ca81145138b64738a2895232a445ca4d07861238b2160c11505812e9e1578d07174d36860178da09c670adc67249a9870226a2718c5cd1c5f0c242ee4e2d82460b4236bc6d7188d389e1bc84ec9c4702440c84e1f8a8a1c22623c4d50a7929162f08a4519c9107620e8190896b0fd41c18b07096a1ab40a98693188e0c9a235c5e119ca0c9c017846a9c33163420183ee88d700cc23581cc9c0300740178e009c2f063c0c88e1180a604b215fc115057d383e2318d909c1b)) (q (ReplayFast.packedGroup 6 0x33261b48dfa997310ac2244cab83fa07a246bc8d711a9324e26f83c30a3531c60918ddc91af17b446b49c78b82271a630c3071bb92ebe18388168d1b13543468693175e13aa62bc5df14a930be02e83768def03ac37b4c29831605d25f9c5830bcd2f7e075828308921a043344049882201225eac14b028a315a5e5c0e300e12eee0a0813f17a517f615185fc975f311c0e9820304912e9e1cb8aaa96e3299c2a288e29283144c47b469b84b21a6a42cc0a510b11d662a687588d2f15244a0464b835e1a5a021c0dd0085036e06d864a875b152c1d6496d8bc225b25a3cdb7002122960ce88a495e70a3c14480d495ab016c6de8128830f06c40c34acd82223b22258c45702ae12c255bc05b0749061e22a811308de374c0c34ab597e61612558c13905ed2aa639687c695230f142b28acc94db16a42d5810c948b03b40554a3b89b60e4427a400381ba000a505c14b027e2eea288c5110b7127ee2e8851a93f3116c22f8de493ef1b6c28c89f18ace087a4f3c195032203f450d49e580b604b24f1c2b31bc9277e2d684f493b7174c704495383ce254a4d0c195032204644d049c7854e27ca115c205045527060a78bcb15e62eba05ac0b5137726c446485f5110126c62f685f110fd01fe2bc807f07f126be1878d2c935b0e4422e847e9343022c01a4377811e0dda4cec1af064526662ef872d12f926462bc80110cc6110a4c5c0bb018a0a5a4c4c5291179260e133821a92fb118455a49258bce3a740c8490180a237d240ec1a50279200e0678e248d8b1c7c40e44fb8a8613da05ac0b50a8616f42f38191032a13ec359892680ff386c03f82250aad195e022865689f716f42f385ad1576009c36284fa843b070410e46c5832206544b686b30d8a0d5a35ec5ed050918f60d38de48c2308143d6444b805e2402013c02703220654045896d01fa1acc02d801106ef0da401a42858606217a0eec40b09b60da427d41638522093a05ac5430b7a02240b180b503ba179c01384ab0992131c1838e4683bb150c2de81230bce16bc2d8847f1c0e0b541cd81e31dea02aa05ac1dd02c6194c2a185bd050a179c2d685df016a13ec4a08057124a00441bb844306a615e4331861112da11f40c743779602032c05540b582c616f42a185e70ca60ddc22580cb0169112e0b18353132502d67768557010a01542ef8573081a2c041ae81e9015600cc0df896d081e113c59f83f700c6096c5af81990c3e02d4214844a86ef16f42a185e70bbe004449280a506ee1af2142c543050a200a2fdc5ad09ed0a1602a828505fa058c32985430b7a179c2ef8b0106ba07a401981bf1b522cfa142c1630bf60a12249c0ef09251846148824906b217fe138821e850b150c59483450ca602242b9817d0b7a179c2d680270b02110c27d899100220d4c2bc840d1c5217fc1fb8199036a18f4333866304420274124828510022924308466383e22d1a2ffc991002238844b68dbd014a08745a345fb82c60d1432985430ae616f402a8eed0bce17fc20685810aae2d342fd808503160fdc0cc8a1b005e03ec0f4840904420a44030857906b2094c71485f90676393c21485708bff26442a185bd0bce16045b880108bf73bb402a83450a8615cc2de85e70bbe17fc2c0855707fe011c4be81e90442029414889250af2004430e825305ba0d8c227818f1c52388414280f50bf6198a4bec18f12db00cc01785df1bca3884068896b9d060042202c375080925760df895985ee0bcc0d5813c929f16f43db83018b7a1f1c707416382c6194c2a185bd0602179c2d684fb129e0464166840d0b023be40a38408929f0ffc206818f107604fc20447bd817a27da180c1630a8616f418087bd09f50c0618081630a8601540f484dd09e923e613a820091eb09e42b848df887a0f223dbc2a715690be617c82f08603058c5a685430b7a029418085e70b5a177c27d840b11bd1e1e23481690f0d0c060528163169a194c2a185bd09b613ec0f18239047e179c2ef8557061e160418087b111f2187431085390bda1eda3d8c7b114cd07762a18ab682c7015c04485430b7a23d4594894f013a077411f824512b2161c0138eb90722159c01a80d50236058a4acc9910b7a02940f182451b7a00447108e1692a73644156895292af174439685b8929f253c2c6495382320b42487c923040a260a3dbc7b7121d254608385b891eb150c47a8993129f03bc60c8296921b0f641f28bde8f8f174c3e348ff823200d2156c2ab055a00d2396c2b10e5923e62c885e6892712e42c444878926121c2dc465f860217b432f48f5911608fc47a899118e23652396c2b30069001e003872c91ef09dc10048f58b7a150c44588df847e179c2c385919bc60042236c59108d9237615382d482c7058c0c748d195520b5415580349117150c401c5bd09ee1ef62d685e68f4f174c23282b30b711d86052842286031d8418088c88ec3262418188f686030c0442f46cf80b60e9409682a70dd1197e32f887e8cdf06b417846598ec2001c2f687a681ff03fc08085b889db0acc179446b970e222a20ec0d5013a2b1219bc33710050ce62e7851880e701cc2358339093a0abc3e48b51066a3684101865502ca0d641ab8abf04fa0bf42d4841d0cb237da20ec41d08d601cc3678339093a1f2419a82af09460d5c6d08b5102ca195455f85c305fa) (ReplayFast.packedGroup 6 0x1cae2088cb88e471c0c14885bb0b821c8c0a889148e4716fc2e0814b14361c3238bc5bb0b820c3c32f8ae08e2b052c386471384c63d52382c5bd0b820a4c2a3893516b602243ec824c8e0716ec2e08291061e17042dd82910cbe1c1438180fb155a1c460a28ae08e071c1414885c10b761c0a387c2910b8216ec32f830f02962b82386c5bb0b820c3c32f8a848e0b006c14982910c2f366c383406d85260f4430b870d00da2e4c5ba8b7f07ba01f4521406d8e1e0084382870d0c2e0f44149828b0a8e16145218b751ca61bbc036824c8e1f185c5c9470d8b761704148830f0e1a0f8c14885bb0b82197c5b2470d85221c14383c5bb0b820c3c32f8a328e0b0f44149807a8c2f0f4430b83df07c21494523461787a2185c32987050dde2de41f28a388ddf015c37747059cca0f641f28a3c8c2f151c2c283d10b7a168c2df829305161c1c1d1870508460934587836908762d6c1d4801d1236087a036c5a10b3a168c036843f06ce1bbc06a8617003a246c4fb470787a22de41f2807b14711c162de85bf07460174211836907511c0e187865f15c2052c5424701822a044c3fe44af88aa24ec2574173821205ca0a7c20105f50536428883d10f1050e0a789c1029a2eac0a18bb88d970f6c1e98bec8a5303c403e452581e201ea1a8c45918e508362b68b8a804300843a4417788aa044c237402194b2008429283510bda1dc2010c35102ee00842fa8c610e1a29444b787730d961c8c102878a82ef0d445468177041a25bc2fa86cb0e461c04294870c8e03006401581ed175d14a63c587850efe14a43b946cb94ae1caa294c2050d9508365468525005200641064177951a1494014801902ee0836093820c82ef150c5468aa50a5205dc387871707ea02340478aa50e061c5c4b78707040a2ce42a18a5482ef25bc047808b02ee20fc3b1875707ea055c5678a5482ef25bc04780890e021c1404981770ef20fd45348a5482ef055c102817714a91c163ba82050f5d1c064b7808d01161b2c3ba815715862952365c08f011202340458093187230841fa81570ef114a64b78089011a1c4c3d4875b01261ddc52d8a54841b1db438287690ede0fd410645258e92149400c8029057214a40be8127041a031c05d8089005a022c0888a8d093a128c1e3807711721d0c36583dd16251b2e3cd83f50f2d08360478089011608343888ce7030a309a294c089011614a40c687008a530ae404480290032022c0c881268a4b0ae404480290032022c096818d0e0214943a482b9003200a40968089011606343b58711005a2a3470f8529143e1cca294c089011631ec63481811825149600c874906a21754016852507a214a42558a8d0f962d3439f45258d9613fc15c808901160064014812d031a1dac06380c5005a00ac380872f0402149428288b9093e081a388c08f0112022c1068c668d9713943a4857306a214cc3658e3b0bae0ae4044808b003200a4096818d0ed61c445288b350a4a1cd4062802b0fc20802388c7150e221f865a6893f1bad1e6e52f84a30f351f6600c802b03dd1d263a483508043297c0108089005a00a400c802b0252268409647918a8a16122e5c5cb17651a1e3c887d88c1b150c55a45378b5616d428b4039807214dc62f86870c191efe1ee8b328f23295c3c847778eee08143df40df88620d9406f47d98fb217bc3f048b9963a22e23c8ce730f2139de60084e7181939ce2f887e09ce3031406385708eab11f41d443518eaa1d3a06fc06501be0d42737ce7d07691d5657f87550be21caa4b7c08d011625ba1cfc549073d39b62a484f48d2f0e6c5a986969cd739ac1098dbe9cd700d40b883248e83152c1d087409cbb16f42e08e5c9cd30e0c2744e65948e39945c94e6788060d72731ce631209394e1f183e507ba2dd47298b7e9cab0f6c1f08e55170539961ed8b829cc70e0c47e40e381ca038c5a54e618c12146272fc5ed113d397611f81ea8b2f165c15e4e5b861e2d9272acb791ca701743774e518372393612a81f68837106c1d546ef8b7a16fc3774e4b81a217946d24821904204543fd4d9d821e16fc2e08d9c9c93159c2c34d9d9b3a1daa6cac0eb1b29390e2e882fa9c5b16fc2f34e29891218b225bc375096e2d7a25fc0ff006904c609884be9553152c0f18b28933b152c27b497b955200d248dc1a91339233e467897b040a246a712c8dd061d387e1d584a3074d383e2f387091c131704187405f80be38224c8c5e304922642704c06100ca2f02703c5bf13d129160258a449c0725ac1b480109c0311046e94c6b8a9213f2632c227082a20fa62fc0d900e122e645c8c0e8a4b149460148b998ee0604632452598be0604635451f8a4a22cc462851f117522be459885d03aa2132292c8b91162149445748b98a4214ac45c4df7859a0d726e9c2790ad9373e01683a6842f073410b4c5d828a31726e6c4ad02e9193e0e6864e994706746514dc380d20fda6ddc2610d0936be1b28431076936261ff85e697ab171c4514bad8036362257dcb5b0f9105360a68afa94172f545058bac95f7053c57d4da1810a020c6104d9584b2380c34d4d8980620e9a6c3c13f028e30226bbc05107da01da6bac04f03de07a42a584f49ae302fc6cd481d82062072696c04d0259345621b836f040d341e0f5817b19ef0a9c183805905a1004e00680130dc1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc15a434984ba301215acc1702062ff40d0832b03e6300c0318083020a094407a8031005e097460281bd06260ad410785391822038431f863102c212b46d442b58106094407a86511d3218c47748161086a10cc2568c0f1b6e304212ec323043d07ce0818bfd0106041c0828251149e293417582e3181630240d082b5181e019412d84b7182e097436d8435180a0bbc31181f30cb60d245ff42ef8ffe304a15ac105020e293c52682ef0b7200bc286820084c7143428a85b884b700bc100425184b6094460b826518161de45ff42518882094212ec2b302060bac191425184b60944014802f0002098c10f8c0504a609746038c0b0efe0e1a131c02904a2008c12d8031003600bc5278a4d056a098c288c201096f142c2884263800211a423284ce84b709440118029005e0004601826304aa096c60b8c07180a12dc10c89350ad912de601826307fb110460b4363800204f2145c42f18220a2c25b853906c60ff23b7c77f0f5119f60cd8bfe8b370184031876f17f50d866068c0f06c210b4032808f07a21ffc00084390b36305c5ff83ef00ce03c43bf860916b609ac6018c051816141c0ce8e6f0ee9166e21c800104da1dfc1f7453381d6305225bc7ff18220a2c130c42b088d071e21f800104da166c3bf400f84aa06e40fb86450cfa10fc2448e290f3a0f1c6088c0d06be003a0cbc00104a209643bf8c0681ef385459a4001896e2e7c00083d10a65000600084b7173d00066098001085630441308c0f07d638a2000c7af038e2e7c41e8c130ffe098460780011806065c05e83eb01ee14946008adb180d20f604181a917f9071e5ff81c701062ff40d2883c838f304c3ff87af0002300c0cb81c71ea91ffe0748bfe8f5f13fc0008c0301a2033c60a85030ae2305a3cdc3d30ffd098613081ad17f50986609842d0002300c031819717fe03a40d781a918162ff413080831d0a39f40a28b9f0a661bee1e883ed182a1bec6064533817a01ea0e3c261038e302a0e6c1cd043d12de0d68048838f06ac024c83d17fd000605e80cf000201245cf813b1b36007410084ff017a366c0288c0d00f60f4402781c71826303c60a842d06c239dc2be853280930124000c0010f36305c05e8c15096e303c28087ae896f30545ff879b182e2fec03080cf0392080418685d10a1a301c2bb8d87182e09645ff80e7032e03445278a4d05ba0b6c60585b909ae198448c84b7182100063cd8c1700022e7a3cdcbfb017a033c3cd8201128213fc60787a90f5f30546cd830d00f6013c0288c0707a2303473b8361182615fc21685328f3702f400e8d9b17fe20f45cf41c781a202f41f58ae700ed01265ff81510091000660a8bff02a23024070800118061e6c1718bfa81c310bc609400184c6065c5ff80e100020f946094025838e3014015802504be305c3d78800907f10fc10347af84a61ebc6034387973e0bac16e8bfb02923022186c0f11b36305400f8037009e014473b8c0d182a304c1ef80f100f60fac607842d06c20c34345867d070e103c6fd828a8e2703c4134871280930b8c604400f80923052005c577182900260d1806100123a143138ecd001e07da004c00900162bb2314c1f70c522b4a3fec19b0ff920f60a28bfa901704144a847fd97f606743f0c2eb18151f2e70e80708f5f03c43d4cb9f0f3705145ff479784fa1e2e1f580f28f0b140c60a477f80ce03c406a477985ba0bac6c38bfa8eef067412b86848eeb021412e8e848ee738740fc47718dd2280a186c3b513da13fc2828c1718060c3447b476f85d6300a3a4c1ad027919ee1e98c0d00a219ea0e5c505182907265268a4f003a00cc0e581c907d6123c1e380c100ed1c4e186820081cb039403845338a660ed2075c0eb0afe1132347c223050514ce34785328dc310e425b407d86ca0d8c6078c0d07d201f2341c085167519ee1e88df48b37008460a456381ce2ffa176c5450b0d09c61388c05166a193434185630a72304425d8db684e310f40d78067149e29341388a17063a00145ff819b17f6218c1768749042d086e2bb85030b360214041800b180a2ff433d831d04e2088410d459b84aa018c3708ea7036e06f41108ce11809000628187130002002c2cd46a5982a1a6e3b7869b0af603ac1ec842d0d4a1a8422646a58af614041ec86a50bea14d23b7c3d90af603ac216880b0cd11db62168c128ed72ff43b4c19917fd1d6e2ba8c128e9302740ca47158a8a2aba382c2cf1bba1c0e02c8128891f123c24285b88db31cb44a34617963e05440a48cae85170a2c64d841518250a2e20b84111821036607286d90e5501b61b089ec809701b4148870701b21d2414887150e0601ac036859d0b460a4c145854705ea185c00e804b040209342c2856513e20d043824749809e1c5e2de85c1037e07ba06cc0d90e071c0c77c47158b76382206cc5bb0b820a4418780d88e1f007c1e440d98b3a168c17b406d8b761704148830f00da1c0c2dd85bf0b820a4432f8e110e2a2b82036c06d0e2e00f42df85c10522088439f80d918be181c754809502fa04ac387870c8e8701741d547358b76170439a473f8b761704187865f14c11cd6187865f16ad1cce2dd85c1061e197c5ae472f8b761704187865f15f9106e02b85bd0b7e106a391c4110e5614e41fec69f15ea0ff220dc36908351c5e14887230e2d) (ReplayFast.packedGroup 6 0x97c010800101420f441f48c0d089a0a2c35184370cce18243478c06814301dc4f5870e80fb304c03e8c0f182a1a6c603852500fa303c60a869b180e0f642ba87ff07da30340248e7d0d420d843958c1080fb10f460a8021000201f460180a1180e03c430440a180fa300c5ff80a1181606741a58c13085e30542bb827d0aa2304c2c587470e8a3652050cc150aee09f42a88bff1826162c3fe82dd0b3610bc6048747069e365203ecc150042065c5ff807d016e06740cc8c0b17fa1d6c138407d982a00840cb8bff00fa301c2b185770142135c60580e1043502860318c150042019c00486650cc23b3448c81f715b230440db8c0106de013c01a407d982a00840cb8067000203c45ad877f180a09ac6058b350c923c0c3228af501e2002400080a10212057c03e833282132cd43228e99037a2ffc196820f0ac206cc34140a180120004050832f00fb2ff41888de5095a12ec608843300fa100207bc255085a0f6428280eb0d4239f476687c081eb10ec136877e817300241b140b1809e37d2024c42d07a61be2009c42d0cf614ca005cc0f0d4a0ff2004c049181e1db45ff80090026305c0dd82ef0172300c0248c0f00162fec03082510036066c0a28e85173e39f40f940138092303c05c8c030a0e0bbc084800b17f6094433e80128013042405c8c030092303c0058bfb04a202c40b08c170a0e0024605826b180e1a9460940b1821202e46018049181e002c5fd80f50162158c603826d04ce04d460b8c050c56141c07b41618212002c5fd825101ea09e41398c0b180a068c198410985de002c5fd867d0092303c24080b9180604240b08c170376072c12880b90dbe300a0b0c1090172300c0248c0f04a2141c36f816117fa008c0148001010e304421c84bb0f7a0352084c16117fa00040698109010e304425d84ce821302e4601800b17f601841288e851d9a042460b82730aba3012084c049181e094428381f8817304241378c0504ee305c042825104d2301c2b1800b17f6018413a8c0b0346395c05c82b501a603d40008ebf0c4d0ad60b08bfd0092303c25684bb09a63042084cc1300162fec0848c17056a1ea2084c16117fa042c084802f149e293428842b58092303c60a830d0d36301a0ddc16117fa00c40178085010e30140dd8c1083e71bec6fa41bb8876087c0b88b5e8027247400983b882c30124607876d01060584601800b17f6067c0f98c070ac606ec27f82510dbd07ce0f98c1700162fec014800104da1dbc0f983fc837707cc60b8441000207cc60b8c07037600a401184b901a9096e25687bc8377158c0f98c170092303c13c8273181630143b681ba83e70124607843502c2300c283800b17f6067c041825105de1b7a0b0c02f02c207cc2b18b73180d07ce0a981f304b609bc13a8269180a302c0dd8c0684b7058412d41f38092303c0058023005200042148435182e09dc06a82b3021a11a423287bc8377002c5fd808300c20c4c4528bfe82c30124607876d001601240a9816105de142c5fd819f0106018412880310036008c0148001149e293431f8db115a6120422084cf08d2255a0b0ca6d0a6e145c2d9810c820b042408582628093006c0248b9f02070fac6fa40498092002e018800b182e04140818515181d040e0f9800b182e09dc601810304e630140de8251039607da081c1f30016305c13b8c0300c6040c5fe8279181609cc602831304da301c2b182b501a6020c12880f5006219147668e390eea3a12082c1f30016305c13b8c0304e630140de826d180e158c13c8c0b01a6040c5fe8107020a09445278a4d09fe14246078779037607da005c1f30016301c1338269180a300c0b08645065213fc59a432982c219140f9800b180e09a46018267180a06f41948ac9181d0ca60f98103020a034c0188495040d05860818bfd03e6002c603826b1816099c602831304d2300c0de82b501a6094407a80311d3238e410781610a72196a005c10317fa07cc0058c0304ea302c1378c0506260414194827d05c630241a3835b10c1002e07080630ac60ad40818bfd0106094431186670692302c5ff800b09ad0d262b1821b18290ad6081876a83e72ffc15a8c1701c2040c5fe819903e6300c15a8c170f0a07cc601810317fa020c1288029004600041a480d501ae1b7a15ac029004600041a480d501ae0ad460581f31806041c08282510062293c52688f50ada13fc2848573181e30541c38c11080e103c609842d07b2112437a81f8870f00a401180010692035406b81f31806040c5fe825108621da404186de86930d2421e8c0e8693304c0f98c0305de0e1c60283fd037a006c56485070c9a1a441a48365087230421c3c10317fa1da421481f31806018c0818bfd010609445278a4d0c7e18c41c380f5006200bc10f8219062205842568d8b08150d2621480c1076a1b341a4438782062ff40418251085207cc60180630882305c7428e7d0182006c608843d181e304c28383651e460ed41a4cb9f07a201da15ac2b508820e1c31882b505de040c5fe832b03e6300c0838105005e293c526865109fe142460783490ef3068412880f500620c4c341877582c210c432dc4ad16be3042328c5710569145624d883e870f0ad4177810317fa06840f98c0300c6020c083810504a2293c526863f182610b42158c0f1822126c2848d14856b)) (q (ReplayFast.packedGroup 6 0x1fa352c545083d173e2e78c928d3b10ec36941638a8e058a34dc0811b411a3e0d28e0a8d0716942d685690a3610fc2ef8db71ba60042180c2a7060119f66de86ce8cf717043db46698bbe25f2331c5e10cc519861588d128cb714bc4e144bd897a272a32cc36706e211fa328c62d0845193602c8dda87ab12ec6d4406d87aa01b2324c5a9173919062b283bf171509be2d385b50b5a09ba31fc393083d18c62a38e2c8c57080444d84dd09ed189e14a8992873b151c148839d02c5188e04e80f28c131534716459b8a9a2aea2cbc725122217c457f88f28b07160c504855f141d160e2aa85591409158e5068a150aa6284a2b0c1e311b90d1e23e83468abb016c3aa453389b231ca292c2a30585145617a82f704ea0022288ccf9197605145eb45078612205a26bc2a7129d134e0778842877310b422443b583aa1b04336859709d50e760f581ef0a8e3bca1c3c48d1039001e22081af0322022c003819501fa0e741c383b50b8216fc7008dc71a5a03ca1dac39d070e06bc0c88007032a03f4359808b08820cd400283b50bce17441dc85b905b2391c7004495918a10de2f688c6880317cc1fec5ef11910e760c88007032a2bfc359827908822d0c1ce835d17e615b21cec01701fa196418384a30259001e13c81af032211041a1816b099e0e7424f8006876b110447a439d888223d41c38441035e09e40c8834302d6133c2e9819502ce1784157808b073a17941dc83b50b710ee65bb8847009a160c07943b584f206bc0c8834302d6110424184ce873b09e40d78191068605ac2f087090882133c0ca831d02ce374c2f3849f16e217042df85bd0846286c1d1824d0e5e197c707873f0e661cd46328b2e870f296440043658b6a0acc1588aa716050d8e0888115100d0d861c98c6a86932fac2098be8865b2a6c667431186220cb4449434780b625841d4433390520f1a198c01d005e04a2197c0fd03210cb6442831106fa221a194c11f02322dda18cc05b0fa90c4e1668a1a86232df44424117822e1c82029c19100a6063a186c05900aa064a177c10112510ad615389c716590a2e2a38e06850f078c468427781fa05d2139cd23082a30ca138c3091bb909be41483ca84cf11a42338d9084bf1704156896b0b71094603684351d0d088e2a3871484370c74002420f805e006c0f641f98a8e0a442c641f7855a0b520fac5b71c0907ce1ce847e83b333dc5d741cb823e0b520e4c2db03fa0b7470187c70ee1071e6ad8d4b062633d20ddc2a709b2253c6eb41b9975e18bc38f41b38caa390a0cbc197022604543fc4197903e0444481406b811e01ac13b8b6882c320d4088891282bf0abc4f141358b5216dc17a41098b7a2bda081c0cf040103de7008b66809301ac02440f5822e2b8c23a40e582a60c62070c1e1024a0b5206cc5e11c5902e62a68760816f16d42d382f2814303f4614407d84d206fc44d82970536341c5a6805d18c207a201fc2a905a9000601f8000809306fc3b8403f891a02e2012c367078d004e01f83e101c9003e01f83e101b100360dc803d01ca0764320860a801700f43e5400197f600043d440099bbe0802000c0a109fe002400080e1180d00066098009014213fc0078c0f00fa305c60a802100ce000421683d90afe002c13b80d50876004c60886a106ca39ba004c0b7180630540788c07182615fc0078c0f07b210b45ff800917f603ac351866709ae1f82004c0b7180630540788c07182615fc0078c0f07b210b406b80a109fe01945ff80670012066c07586a10d461a7473e8667076a012426b800d06ca30346058685182201440128376816f003c60780f5182902860078c0f182a028460180b701eb03c460380f7182502de60a80a100fa305c0108067000202dc0058da3180d002e601800f182a0084033800101ea03540058c1281eb30540078c0f0a0a01f460b8bff04e609e46028c0b166a36cc26b40b7801e303c60a80a11806141407080b7180d03860078c0f00fa305c60a8021000203d46098c110ffe10b41ec8365076a39f435084471aee287a050c07d182e2ffc13b8a4911ee29043fe8c05003a30046cd8085001e303c0328c1501ae03c46038c1304a6088c2168e44801f01f460b800f0142300c0e488f6814301f460b81c7180e038460080a10d423b3412a81f48143003c60a807d182e071c6038c130afe158c21f80a107d60f22007cc1500fa305c0e38c07182615fc2b1802100ce002427f85131806095400786650cd23b3434081f7036e06e4600804f006a02861b3836f181a30441ef872a801f040c602807d182e071c6038c150a26300c12a850f09fe0284609857f0ac600845ff8009149e29341438283069e08843cb8c090212003c600410980ce013c0e08eeb006a0b1c414410380fa305c0e38c07182a144c601825509fe304c2bf8563166a3b34332868f180203860278102814301f460b843f182a008403380010142035205bc57f182502865ff807d182e09e46058273180a071c6038c1504ee300c609857f09ae1b8c332407d982a0084033800900fa13fc28185011806303c5248c0518261ffc2178575016e300402781bf148200d405f835f06ce0dbc0508c0d18220f4439140b7982a01f42808c0f0a06300c27f80b7017e072410040b7982a01f427f8501181e304c2ba842f0ffe140c6018a49180a) (ReplayFast.packedGroup 6 0x61c6b140eb9a5234140758d2a830f354c4348c4882ef34940a38d6c81bf02ec3b78b4d108d000e0df804f00061de2033c5770af6349a001c3ed037e01e46308421037e0fb403c8403058e0b74027871700ce000c2f08da706460c246cd85eb017a037c518410587ea316a06fc5d10a1612dc12e81950c8d000e02785d1084206fc1f6807908060fac25e8717058e095c2dc845100ce366c05d825d0bd60c240d1819504ce000c4b3892112ea203c0bb81570f45000e02785d108420b740df83ed00f2100c1f584bd0e2e0b1c12b85b900ce366c05d825d017a030419685eb0612068c0ca80d704ce000c3668b4d0bee275c4a489f5030e20d2001c42105ba01b4099876907da100c00184ff07a208840828155080a037a12bc421037e0fb403c83090806142c51841a3837e0fb40278067034504162a684030bd61b6c12540df888e000408280df190e322404cc0450131037e040834b04ae31dc63e80df18f104160c68a4b19220414642857f1031111e0c681330ed2111c2578a4b189e30f4625857f147e2062257c061095e021c215813f18562dbc61a44af98620d2c61f444780c2010409f8099095e343204cc42b0826111c53b8098895f340468d886504ae1bca253c0850102021c61c432d84ba0cb2133c5f5084206fc1f68079058e013c03384a307d6100c6cd85eb0ba202ec0ca84bd094e1b3445b8b4d13de099c2f9896512fe25cc4ad880d02260fd425744a78806055451542519556178c4f741a39b0a11fa0aac5470b19000e0278d9b01ae02f405d8421037e0fb403c85d10bd6100c16382dd00da019c1f584bd18c2174409980610e2e06fc0ca81a30a1612dc12e864717321da41288d1718f630cc6878d1d1a0633a402381830006095c67d88e5094e09cc691822108620552128c13f1916323c6348001069606043f341a380c20f440d1819b027e322c64e8c95191e325c64f800104ae020412841a380c2349c68b8c331a52343c68e8d03010209640d1825088d3276c4bd432d865a3792233ca010bde27f2210c3ed037e377403c43758bda17cc4de425d8bbe16e40d8c46908ce00d2082c001191e105c646406d80da0ba4171804f1b3602fc52085d10176100c1f68717037e019c03c82d101f61dd401a83c1097a36d2036c04f1b3602fc52085d107da06fc0368e2f00f3013c03c406d809e366c05f8a4107da06fc036807983de13646ba406d87da17ac0278d9b00ce100c05d80bf0182290403682dd05b601e42e881bf0e2e041425e81b105de108418388970bea21c20d8c1bf0e2e17440d8825d080e22dc0bd854d049506c61ba89c6820b0ef44b583bd020a00d203cc06d05b6013c6cd80bf148202ec2018717037e019c03c8eaf096e12fc01a8db5036112fe0278d9b017e290403c80bb00ce1c5c2018eaf00da0b6c16684bf0ec21e9c3de407980ce013c6cd80bb017e290403682db059a12fc2e88078897f16cc37d432d8062042c12f42ef95360cb429b8c1a80db01b41f681bf05de16d41538d7485df013c6cd80bf1482174405d806705ea0bbc26c8b7701fa1e12177c04f1b361bf405f8a410ba202ec1f68717037e019c6ba85b905a212fc17781b188ce1ef2036c04f1b3602fc52085d1017617ac20183ed0e2e06fc033806d1d5e142c6ba82a7096e361416880ff032204a2036c6f700da013c6cd80bf148217441f68b8b02f608840d884df0a2d14de20b8cd88363013c6cd80d7018217ac2018cd319b6331460f8cb5194e337c66b8797008a066421782590fad01b60278d9b017e29042e880d7018202ec2f5840307da0f440df80670dee2e2c29b8517036205ec0f7878509be2ddc1108797023201b23cbc40f1536101c667841718351bde0278d9b017e29042e880bb08060fb438b81bf00ce14341de8d750e5a0bd470984bf05a101b60278d9b017e29042e880d7018217ac20183ed07a22e2c28b817b09be06c4733879b080e01b20d8cc1d01021ea2036c58b0dee1e5c22386a11cfa01b42bf887d03622062036ccc7198201b465f47a9996633746618cd5194a334412c8065033209423cdc54d084d1bde37b8ca9196232dc216825917bd12f66cd80bf0b5a3abc28b425d8caa097425e81cd1cd62d7a3cbc42d085e10ac6be4785837e0b440f7427f918a213413f887e8c0310bc30047799ae208023bac0fb0d6a04f23b7c5d11716136441484be81ef03dc008476d88f6367a3b5c47d02551da63b4819f0336068c67147698ed206640d08cac8ed3328c65041f1894e07c4179476188d204323adc6d3119a20ba18dc1a7063605ca25fc067009a12fa3aace3d10bd160e0d583571005158e2c185628e8f163421180ef0e691d160d484391bce00c4741473588462c6420f415b8876056a399c0191b9d1c961a1826b13991c0613c83428c931c044118111120d09d609a82750c911c8e062872d0ba638fc36c47218e021c565718dd48e1f2084089811112091bee0868b768df331f45dd8cb48def1bdc68185771a511bde2bf85751a091bd62da851485ff0bfc43c447588ea298c29242ff85fe2152365c3d90d950d462df83508dc717844c846df885e1bda013c5e1004d01ce27280728007068400143fb88620fea137c5a104dd1b4e216879a83eb04940fa46cf8a9a315a11ac2351b5508e611c8dd88d9b013c0bd407f9c6a))) (q (q (ReplayFast.packedGroup 6 0x1c02406cbaf18c2047426f480b804213f427b83a10de51ede058890109f91e1e17b82f500f223e2392c5ed0cb72624447453b8a86178474187251326108c11f88028a5f04f417a44558f22151422a8746897f178425f45218f221514508874688ab154429d444d9b8a1e9a218c30510f10ac6019801f03d9032e00d80aa80a7014c06582238bda22d20d9c4390f51032e2f685211179015e32d84310cb6221a029c7b70d72015c0298b5101fa1f2419a82af0ba207e432a8ef905f5014e40587b70ba21ae402b810f03f2203406580bd067a06a4262880f06ae0644029896105fa02ac6d486a50bda0de444f886d115a115442f40cb8d721edc02b880b03f2175440c80cb12c206cc29781f90196258440c880d0042127c1118523099e162c3c38e11000d088e01080c1087a142c22680fd044506ce01083590e9629ec263843d0ffa12aa065c5d1060e2ebc0ec81b30162341c0f680cb0561206601087910a7e1594291480f854e0c1c5d78d0705e520360958331175e07640f647c7854e0c1c17a47a988b604c2390c565078a145a065c5d1004217041538307175e07641078d070ec20be417b851913f60cec3e385650a12035429180cb00fd175e3eb82f6889b279469683ee836717440108307175e07641078d0703da1d846e582b081e700842918e4901a9015e3db80570a8a1ae401081f9183216342c282950aca03540d484c512ee063c2a2844d0e8d015e35c87b703f2015c157833516a21f2432a83871c85015e02b849f0a5d015e2eb85d5101612ac0d980570d72318439083ef077e133c0d4818f01e51c862f5819501e506ce26086b9101631842f6889f114621b43d4885e80af1edc35c880b0746127c0fc8c610c66015c3de8891032a06cc2eb80f38bda227c456886d0e42217a02bc5d10042177c26284c30a46162c3f0835906ba14dc16c80f30dd2015c70f41b3855e0cd40d9480b894614be2f6852e8fb714dc2c541b396a21f243ed81b2900f16fc2ef845b0b71200659f807e8fff16fc26686f68ffb2b441f747f9867e0d0406a47e18bca16323ebc2a705be04f407d82d08f4704943d144bd855e12f4191468984921a24125452f8a5e223a3e5c04b100514be29788b48f8f16cc24b89fa8f83193423f42b1805e0ac43bcc2f30ef20bda3dbc7930a5610da3d4c2a30f511ebe3c9852b130d1ea61818bb48f4b0c1c63847a3823a00d23ccc33506ad1e5e2f985f512f11e4e2f98ed68f1b08fc5624785903a0bea3bdc1fd13f51de619e813c8eeb03ec17b4771867a03523b7c0fd0251115622a8e411d911da62fa89548d7f02940c846a7945a1a9a344c05503dd104e35f8689188d0cb622c875083e704340f98034858f0b1c39642ef85de0cb40a487690ede104c2088c408edf357420b8c42865b0cb459b8411082e2e8a3b4cc451ad610546af425d81de0a720bac33105a900fe0ba8277041e00fa056c0ef0159005e00b825c8363005c0d84469802e11a2326c0170c991c8e00b8722850f005c1434365802e0d920ddc017037507de00b81f68393005c0e44761802e2dda3a8c0171c4d0ca600b832884bf005c12f42b5802e0ad23a5c0171b911cb600b87708df7005c61746d9802e1b6237bc01712ad1bce00b89368d9b005c72546cb802e2bea356c0171b7d1a8e00b8af286ef005c1bb4301802e0c02348c0171331191e00b895289af005c26b4337802e0cda156c017055918fe00b872c883b005c20e4617802e391a192c01706490e7e00b839e8c03005c5534595802e24d229bc0171001148e00b8dc68a17005c6d244df802e364206ac01701a900d600b8034899b005c6c244bf964e01ca25ec81d05e912de2a68a54895f166c03944518b2a1e62226c0a7003e36a218ac2050629111e2a680a5049910c62908888856f26342668994824f0adc15481268843005c08f88fe880b07f435643eb91660c0c42a43d781f604f21a4c80b02790cb61a48ba0863f2f140a88cb4850705240a38bd284e7152452a42678a8a38b212bc10f18c105762a28a548267152431f4023828a04fc50c4017802e1d2c2f68750802f12940998adf0046005c0968af082670c2c09940f981f212b40ae41338ea217c409942178a961c220d1c47f0b6e0b420c3c61717b905de30b8bbf028e2f320aac54714a904ce3c9813309521dea099c5ed0f1903ae2dc831f042d037e44688b30a4622ea04cc09917ea0f5c6bf4099971e1b2c5f8407989ba06fc27b406d80da1e945c088b080db2314298888c80cf0ea41d285491651000e00180b080c3030c4b783428007000c1f6804f0e2e06fc1f584031b3602fc52080790ba20b2c25e80df02f6055402781bf0e2e0fb40018d9b017e290403c82cb059a0fac20185d1097a01b406f817b044213fc06b80c10bd60f443cd80eb0aa2145c26f840700c2019c04c81330c32051c6a6882f187504ce21786910d0211342ba8d551b5e355a04ccd011856026467f406784b215ec30086a30cce0a0a030c061026609640338d091ad6357c622819b0866219a033c1471a2e019c13988948267340c0a38d4e81d701b40998003037e0fb40278d9b017e290403c82cd0ba21c5c16583eb080612f417a80df02f617ac3cd822101820f446e984ff0a2e137c203817701d634840a38d6881d710c46d7868b1cfa3aa435080eb028e) (ReplayFast.packedGroup 6 0x31845d785c10e0a13dc3e3802905ee226c26c883b098e1a8a10ec5e10b620b3c10e85570c820fe46e1840d03020fcc02988310fe60814402483d8bbe178c0088e03107d20ee15382aa8f830a9c2e084f70f8e1f0240cc9ad09bd20360cc819b07ee20ec20447a580da0fca3bcc83d1bd11b0e23e8ad485df1b0c17746f98992131c29146af80ba1aba361c6f902963172177c2ef176d180e29b85888baf00c41d445839a32180c5f6403995fe00e2281c4f30bcd02de26c80b6807300e43d284aa85df2eec5e2425184ce0e9a01cc307103e00e20d9c81d05e100e601c8bae81e721945eb4039901a318423e880d18c20474153803901e62a3c5a685a510d21de2079c80d0072140c6308641185a04740ec8d0705622dec2eb87c9079606cc205809906ba03cc2c1813c8073203401c847d18c1068e1778896807320340d18479094a140c32082cb1032139412883cd0ad20264282803908d636046bd8c5317f210b402284170d8500e65fb8d8318a2014c5c3803890d337c444d835490331294158806d1a0e0fcc2eb8a55079615a42a78099081e14146c18d811af6314c5fc842d008a1b0a3b2c26b0535190643d835c8a072ebc406850303c61704252805707e6179c120835c8a0b19043b242ad855a2062281c35d03c617041488241152a01b45a045018a02140c2828d688a0334ec2808d4290cf0a1c1fec3fd1189219669d83db1a7d1d863b0889690c7016c27b485980b60ea242ac059038616e432684db03d9210e44785ed11190c7e183881e85070a0c18f46af8d5e0ea241fc42714cd04a6018801f025120f62f985ed11dd08ce1198dee8baf0a9c2e882f3067a0a9c2e885d6906b20a46d683328fa31bec1b481df075119064cd87d08133190404c482380b6017416b4821887a00921f1c3e310420f941ef8bdc90432f8c1f08d60903f2acc05882d68c2f185c5f18d6f07b6359a40cc7a305a1203e29388ba901b2bfc25547d18fa2268a405c20511b11f1e16782d100b236623e0c50d05ed1c8630b872087c735bc5f083e31abd1d963b2899e8f7f177c08447ab8de618fc32e47618bda226237bc9f30ec21bda3d4c08d011209323c3c1db03ed0e7e1c784df073d164e25d81a91ce90af615e85930bb10d4626c83508eef09344cb824e8243194c55981948237048408d86f28edb177c0aa43018bda257a0e8c21303a105b62d7830081bf00a40b6405780ae037a3a8c3d10ea10e7e1c7839e880b138420246cd86d61db222ec0c10d990e3e26d838e871b11741c642b58b820ad2382c2a70e090c062d983008c5709a4315475d81ce1dda3a8c3e51ca9193e70d864e8d9b031c36646478c8e1a423a3c4470f562162392c23b15751c866b08d6707a635ba203c0a300b6109a0d9c7a90366101a356c05b075511862dc86e908f62ada030c0c500c10cbe2ef8a5308c21d42192c32f03290a7e11f829e82db00c400d86ad064a08440b680d48e071804581470182e238ca34ac90f11a51a4616782d7023e0ab232dc421055a0b42155c2cf05a2083c3814175855605d221bc4d9086d0cb62df832c8c831efc34a8be707be2fba30bc90d17c20f746b245cf82a6388a2c8c12b0001159e07d87488acb16f4278870082bf057c17d438f871e39b227bc0ff0251137602a80590329116e26c8add06ce363a21bc39b1cd90e862ea89688527135c255405380a60a1e2f984368393033c05e829a816f169c2da85ad0b6616f428a80fb027a033c0d580b681e70bbc441405380a607e435c40798baa197a029c6b900f2014c2a181c900420d942de81d9175e077c26e80f30eba1e1a079cc610a8607645d781df09ba03ec31385d10c8203cc19e87c680f3014c2a181c90b0a30642c68287052e12e42a18aab0ba2375c1cc81e900f20f9c56e428780a607242a1858509ee189c2a185bd15561904079838b067a25ac2f341c980a6150c2ea8021039228ec1d0845b075a0a1c0fc858d052601dc32f830f0b0238b2143c7a3050d116e02985431832163401081c914760e8431f8565101a116a2b2c0530aca072222dc297093a1ef42ef845b0bda27bc32d45658a8616142b284f7888218321d0c01b074213dc40545658a8628ec2e88b4d1bae136402e849d03d201e46c744f7947616f401084f50b6616b42d387c08393014c0e4853b0e4a014c2a184d909ee25c44c98053169a0d9c5c58021052614dc00881088a77150c2de87910a7e14ec50882910b221fb229dc53f05221e442de8b4d1bae15941c787ed0a7625aa0e4c5d500a602d40e487250b7a00842e88b4d1bae01742b38031071e0dac1b383691bd602bc5638add17160ad40018565002201fc16e86c5067a185a2b3cb4d1bae017426c85d10a8616f40108d8f09ee18fc0fe87910a7e1d1c00b856510f62dc2174c8010021072602985d5016a159c39281390ba616f40108b4d1bae1364390869100ba173c6f5812903920ba416845678baa014c05a87250ba6150c2de8021169a375c26c87210ace163434885cf08c62b1c6f581c909920a9c4a385231c6d1a466eb85430b1a21ec5a6805d0ba6136439085bd004213dc34888e30e8d137601086010de613d205bc4dd040202da2b3c5d10ace07fc28c43e987d2000c56e4787860e318407d87868fc720fc2c244f78a862c0c3f184f68e0311dc2dc41a7834e)) (q (ReplayFast.packedGroup 6 0x205c34381ec819b032c15385c109ca0bf40a485d1019a055c6ee8119023e0ca4197817b07f2118c1e18ac7099207840ff82f304f214720f0c4c7083905ee6ee8329023e205c2e882a70b8205ec5e182f302760c5c24385e1068609e419c4157819a032c17e8157093a06c640b81e11bba0a9c3e3849f007204a4391876f0e0a17043e98725064d055e06680cb054e139417e849d055503360a485d10196196403c84e505fa055c63888171bba046408f877503a6076c08780350362230444e88ab019a2e541c088970f9e223215acddd102e12f422841478812051c2064157856a052406582a70cb201e427282fd175e076401c8c611cce0a3468384a3097a11542ef8dc30fde22ac0ab886a88ab04a42e884b70f821d0c1f742478b820a9c2dc81d9048e31820a4c0cb02920ad418bc49f007105260a482b58cb201e40d54283854e0bf416841ab856a21fa0a4c0cb054e170432c84e505fa2ebc01c8c611cce21a41ab833503560bdc2d28703029211442f382b1102a0fbc24182830a8a147a0a4c2fd01960a9c5d783570356399c32c807909ca0aac0fc851f0ad2158c5fc814919bd049608e812484cf15a4133428d8ba2224a133c5631ab108be2f48c468197196403c885d1186196432f807905fa2c0442681d50196227408a83171602220c460822f10d5032e580884d110623044358205045e0d743d8828d052a260c251855100f6155c13380ca845f213410284d503aa1fbc08885250ce20f3c349822f08aa225a18bc35d06ae09f43cc886b06560c5a461c65900f2231432c8400897b0abc25e87c9066a174452481b290fb231c2f8887c8fef1fdc1ff42d3854e0b4c6ee810303b6205a42dc5ef0bee2202425c873070221ba198c84b03aa216a169c2a70eea0cc4169820f117b25646f88a4105ea033c09e4775854e205c6ee811f023205ec4ac46598b9a2eca198c3310207040c47c877512b1040e17a82f302060f5a18bc3170a4905de17e81768b9f354432c43178ce219ac1e78ebb0462173c18b4883977a174c44148b1929a17bc4a448a585662ac23d8c33d06ad1e1647387b089a71e144d44079860a01e427286bd03b22ebc5bd87c91a0e083c01c82a70b820bf445288b105560d741ab849f067a256456285a509a60152458c3050e061af2452cbaf03b207b40e282fd1cce0a9c2e080530cd20d5c0d5828291272f0c07d895880f301e417e881700a6224c2a6830514aa399c1f94893912601e417e83051bba2c0440b81d3021e17541ba8969172a1ce244cc7ed0a7e18941f9489380f2128c3d0c039060906c62ef81b080f30bf403c8b010f41215e18188568d671c8c71b445186ba0d5c449845114aa08fc35981908a5f0a9c01480c300c214ba1cac0a3072a1e6a44ac30310b512f619a84bc8fa704e43e94135868604d2449c5c10bbe27a412282411bee0652445c0a50a9a12dc01384268c9b222c32647b58b4a1ed2445c0331285222612289e681972abc0658de4910f07ac15e484f84fa14fa422c54d09d70a4427547d787022c1a182c5ed06091ec61c184728f0f17d43c386b68f430c0c3984787857a2ebc35e438d803a1e1a0d5c1ab0fad07ce1c681f2807f00fc71540eb909203aa346ce5d0bcd163e2f6864888a3090c1fac191032a03f431e42bd80a617b415e8451050e230c44c85470522058c716828b0bd60fd44564451908a17b444c889f11861144734455194b2130c3d040d981b208de19a82370f9113ae63185510d1907de018811903ed0fd63d883f50c390af62f68845110e38f4029884f076a1bb415e805309d6163c2ec48878bda2ebc42f446d80a629c42cb42bd8d9219d415e44518d8e1a641c1846d08a1211642c82228a572114295884a8f0b0e0c1bf898e8bfb0e0c27741978be6065a28ac1390a290c8e15787850645115e22b85fc910b034c6f0411b8b66046c23f468f81aa2abc261888482bf1a3c0af46f58b6616b437a48858c7a032e0658ac491070abc19a87c90caa06ca438c49d0f7907760ee801085e313b43a482f090cb1304255485991160a1a2fdc54b0bf6042242ac26b053920fe01c8984860b0c14440483b946e0d4c1904703894600e215ac5f11191070e37481c2836306c415a46ad8b821c72271c5eb0806092a11bc23706b1104e2098a70853f0aa419389cf007d070e0e184e280ab015414f44838d5a1d0c16a42ad81c20b3c0ed82ac865b077c3798702824b049419642b789060ada230cae915d50b2616484609063282c6378bc9028232a2405c13f177d06ce0d983228fa738dc4a3449991be12641e64219819e08644e747cf814a0e243cd47a1898a03523b4c47d09ed1a461bf85828c832f94688814b192113de09488588967274c405892e8917122c3e787d2891727643d089d4863f0c7c2f684b28907120c4e4837d070226ca241c37f0702269a18fc76913490b2e2b1856e848f133427b421d85062f8c6858145199500e618f8038839b0734123403980721704183821d14b20d741ab833d06760b2c2f1892501de131c06a42cb86ba2ebc2e085e70482170452c835d0df20d5c135829b01de0654192848309162ebc165885487f31a440ed81e10cb50876183803909420fe42d882cf0c820c1c1fc803909420872320c1e316021e921fcc30706ba0c1c01c8357067a12742e982a703b2) (ReplayFast.packedGroup 6 0x14dc0448006845b15d4224421d83d622bc584420d8d4e2bfc25a41f18dda074c53f41e58ba238ba0f0c195032203f469641d18bc219840fe81d083671f8c1f741b1872602d20d5c5f110dd068e1e983b8819f033c05e829c82bb10f419941578eee09240778854828f034c7a741358fda0e8a092c01b0bad047642588788207170416440cd8bd6065205bcc7b17a2050465940ad8b820b1a03cc5cf0795005e00d82b30fa900060008017004202ec00c8d9b07e5005e00080c7018a0bf400b8079015a2a944c580b70ba214bc0668df3132615b2066c001015a040c061801700f202dc06682a705fa174429789ef12de04d424b80c7018a02d410641038002005c03c80ad016e0a9c17e85d10a5e0d440148704819b172c05bc2a70002031c06280c3017600a417e8abd00c20be2056c0ad00f3000401482fd00f200e452c84a30e0901e60008aff0e4e0c0c3a7401780f21cec000c2fd00020a9c00b85d3019a040c2f085ad05a202dc16985dd093e00e424e811d169a2a4405a8ad51c061b1429f411d8002005c08185d305fa0a9c16880b7102e016424f80390bba0b4c00182990af209fc02983f28207033400b800105fa040c26c84d7102d040e03c8103023a0792081c0cd002e174c0008baf03b200e41e081030d5a341c5b141038002033400b82a718c2049417e85c11b6a0fe40d840cd85fa000400b80b71bba0b4c2e982a7020617842d681f1102e01640ef81470006055c066826f1605033605b82fd00020b4c00b8ddd02060a9c2e985e103e2051c40b80590006055c3cf80cd016a127438241578532055a001cd9b00061bf417941578ad2155c2bc862102ae0d3c20641578bc21a5446785591cb1051e40b81df054e174c16985e103e216b4240803910d2399c1e8826f02f60bcc22785571606137c2b7835f0776186c21a83b31cf208b2081c2fd000202dc00b88171bba0164081411d8942005a081c1df04ea135a05bc0b7002e174c03c82fd0bba079205bc017062e000200bc00105fa040c05b8147023a0b4c5a680170bc23ae470186c51325005e08185d1023a136400082a70b82051c6eb8b4d00ba077c00b82fd13de1b341684147816e0bf408185d10bba261208cc81d032102de08182fd00020a9c630828d03fa2ebc0018039016e046421083bd023a18041f740b782060bf400082a718c20a340fe8baf000600e42e8811d016e091c2f18ba70f8e051a08ec2fd02062a5403c82848207000415382fd0206205c6ee8059023222f42e6815702ba06cc08e415d82ae0bf40008103102e0a9c6ee8119117a16943d8835706760cd40ae8b0105fa068a0abc28705fa00040818817054e377408c88bd0b9a01640ab811d035606ce19680b48357000408182fd102e0a9c6ee8119117a17344c2815785fa000408182b505fa040c0008817054e377408c88bd0072169402c85c102ae0cb443487b116f60be43e4833b0fda068e1ae82950d1d055e000810305fa377440b82a7023222f42d285cd02ae077c13981b30072180473387b107ae0bf41ae8055158a064425d81a282af0bf440b82a71bba046445e85cd02ad040e0d583050356014c081828300020bac0f081e705fa099c19680fb1cce0872133c287035719640d5826703c20bf42a1862706ae0cf428542678cb20ff20d9c2a7066a0c840d941038cb212ac00081e105d60a0c32c87a105fa077c15381030b4a00e416982670a8638b2133c29904fe2314133880f08d50bae00082fd102d0a0e141800085a7078c40b4285916a17b445941e18002078408ec07905fa04740f2c4311165047615385cd05a6377408e88bd102d07860008039054e01e417e84a903c20aac5808793116507863818001815a00040f084a905fa2c0435e83fc83c3000403c82fd050a078425083eb0cbe16f42a589e9165207941ae87b115761e320f2c07903c212841f580010a961edc24e812b094201e41f5854b0b7a179c19783fe83c30a14000807905fa1e7c1f5865f0b7a152c59484bd13d207841ae87b10f19078603c82fd0f3e0fac14285d10002152c26c84f508b612ac2a58b2903ca136427a85bd13d20eb42f38a3b086e07846bc85b100d200d400882eb0d860432142c00105fe152c2de82fd0f6e1e7c32f8b010bce0a142b4862085ff01e417f8aff07d509be1cc838b04de180208dc397023613d2190ca4911f20c82142c563112a215c2ac828484eb16f42d985ad09b609d2197c58f0e1d09d62e9863f0a2a00d2137c13902f61c8c10041e18b661d04266413584ea04d20bdc5d31149000635e800082930bf42ee865e80030004056c2fd0f3e197a000c2fd00020d741ab87b10f320cec0a484c1098e2b1407780d48003052424f814904de2bfc0bd849d0e1e04ac0008dd7169a37ac02e832f074900060bd8149093a04ac57f870f109a078419c80ad00010ce66cb8549065e13f46f5887b084a13045af432f8a9216f44808d88829309bc2e8817b05fa0cbc6eb8149169a112c1b2895d0c010cbe57f83fc800300043f78093112d09be57f82fd02f60ff42a1835d052a161431585370cde142a0f0c2fd06b905ee0bd807905fd05ee03c8aff1165055e03c8466829317445a68dd708b60174655411f84de209c27a40cd803600c409c86b30db1032e4b68e1680f3032c27280cd0056006417e80790cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x2142f085df0192025452d81af14d10256064896d0bbe17840528277012a087c00880d314cd09de0648087010a09da139c087010a09cc064884904ef1d1459c42739c6209920d7c963035d099e57f874c84cb106438442618f920cd4141425b86761dc205bc461016d0966351835c838f015c05883f282f700c42ae801b1bea119409c82b30062174c00085bd038e1c8c0bd8581030200220e3c76b0612012441f408b80420224046808b038e2a843ab42519dba0d72116ca85150e179a115c12b044b17ac0f0421580c636ea106cba50625082e0f182ce83ef11841f283df10162ec20f3ccaf179a050463a418780ba1c720bbc177030d075e0f18506836b177c16e8b468367082c08981150fc906c62fb80ba835f177c15a41ab86d609ca0c1c5a70305068e01481f681e716fc07941a189c21dea0cec02b0719066e2f18d9b0b1a211a0c1c5a10de904be0f3832c81e7177c24c40dd80ba1f4205dc0bb10f9036635883350f9203641ac8a37042a21c414d40bb95fe125205ac88f03562bfc421404783aa135415182051bfa1eb454086710cd6011c1e786931d761e24115853d0a821cdc06e8183082a099421981a11d25029e17782df0c8101de4b785e1175a02b2032c8cb022a2362024c5bd0a8627a4024405185ba0042024c04900ca0144706854300ee06bc0088a8e80ef1ef4285406580923834028807700ca131c3064065969a375c26480490a86142c2c680ef00ca127c24e805d09b20e944a2867b1bd501de26384c90b2a264a028c0491c1a150c2de8019011202ec028849f00ee0bac2f34051818e030c2674049951a150c2de80a7094212a46368051071e306418484410bb60f1c2b88add16522aac16e82db0496112c7018048814f029c05a81b105f2127c0798360814f066c1b08dd70a860674249853b014e04bc6b9801f08721a5c4328b5e833b066c1b08c2d0736150c43289768337150c2de89e912ee21ec2c64185830a22e20c6c02f0e01061645d88a1076222320c0c5bd0a6505e63aa88b482e722bc57e412f8a8a108c2498734824f0c3c17940f98e1e1642079c9930806150c5818e1906e606ca032cb4d1bae13642d282eb07d20192072c0a501ca111a075c25118b1035e06b85f301ae1e5c187865f01d60cc40f58d2e81d71ebc06bc29904fe07ac457865f135d02fe42688c110d622bc308885c81430d743b28356812f02fc1368e60812b0c742ff406f964e2912032c9930c4a13ea028c54318da110454a8ab4800f001c67c40458fb21932003c007008a2f5c0288cbb027e1b9c6414051808a2f5c00388091df10116037820c8083022c56580a109961fe2007c613105d001e075804119f2003c05e80ed186e001c0c0818519d6320c0b9804d024d001e0038d391a7e03b461b8041001e011467c819b0cae183c0eb805105ce0c6c3de8cbb01f233aa028c00f008a16ac1784041800e34e40078cf9033603cc69f80d702fa03ac07880ed1a6a30dc20b86570c2a186431d86810dbe350c1338d37069606d2003c00f19f2066c0798d3f01ae05e45eb80f101da014469a8c3701021e741f68d3b00ca10b4097819d0346320c0c68041012e0254307822d0d0a34dc12c80071a85068e1f68ab2833b33e40bc8bd700a203b461b812f07da1e7400785b50b5603cc6a0851b102612e4280412f801e02f40be8181030a33ac641883908fa04ba0cdc19d033634dc1738cba82f301bc075c045001e16d42d580bd162a2c5c1a48510812f003c2da85ab0b6e02fc58a8221044a03aa022c179008a122469d4045834634e40768c37008a34fc20b84810da61a2c57a8ea9012d03ae0758d32834718cc0bccbd704c233e204bc0ed186e33e40bc8c8301ae02f404b82ff02fa0604256827719d5003e69f80d7001e34ec13e8c37041a03c469a8cf9060634e420b80451a8215fc0d186a10d3e39f457a8ea90da60bfc240825a860718cc10642ff81ae02f40bc809707f60c1213ec0ed041909862468145197508b6195834b0eba0d6c3be420d99f20c0c5eb400f81e634fc3ce84891a7235041068c3701da03bc5eb8d35114e15fc305800f0cfe34f468a84ff00a614d2106c0c11a821e7469c848901e634fc06b8417041a34d40788bd704fa08b46a182611a2a34f439585731b2508b6217822c84c334e469f841701e6035c58a8b170a121b841308d3c84fb33e434f8ea906420bfa106cd3f01222c5c58a80c11a821224079827d0afe1e2c1e68333041a143c2c5432180de02f4288849107ad0c1664183051a7903ce69f80f31a820f7c3ce8d3881e70f4469f80f31a760f4c4808d38860b05f40c08ceb01fa2db2181c511029612342b38c8285ff05e4641419395322a5c2f340e58326080c07242f9916e02d2125c0270575082e3f4811110a5009e2d68759004e152c1c7899d09ea0e4c105887b0ca6264c2bc861f07e615fc10683d90f3a186a105c2f900ee14a405f820b04950be62ef85ad0b4a0fcc17583f11b6e2d7c321861f08760f642c285170a0a1882175c01110020b74164c0010b010b1e406840c804f152c2de80a51b1616b401384f4856b17844708de68237046c05a429d860e2c02141c307175e08cc1ad416382c613741ce40cb974a137414180cb03dd0a0e44481ea84eb11f44f2427388ee0ea2137c01d1021099e3258006848f) (ReplayFast.packedGroup 6 0x13c402e82a7072200b417d8a41018a034c266825e805b077c1668309054e170403082dd1032133408685b900d2046c042402b8b82009c0128309038e017401581ab0e3900ae2e082a7038e289402e86e9023d009e02e80250612240415380390b82009c015812507520e8c35787d501ba00b41b58ac70a9a004417587a50e3e08fc301402b804e00941668009054e00ac01f81db01c200cc37d836907aa043201fc05d034207b2019c025004e00ac1668901054e00e42e081db006601dc5d6872d00220bac710871f031e02a2019c2a701c2002401c81f300660b7430485e10b5a069c28e403380221822015c05d007200ac04780610e6607b400884b6804f009400482a709e227ec28b82dd004e201c21b815b00221592013c4f1001227ec0ff8517004e031c024856c804f0094278800913f60b7428b81df054e1704013872d01ba0042013c02509e200244fd82dd0062009c008843b12d5009e2798a54804b240400480010c2d005e02981f51175002601f80270012240400b836717220a9c01c85c10082016401280610e5a00d402d82d4804b00241b38039054e2e4400b8027007e009403a83c9120201040c5402580b20d9c00b890100822e4415380390b82009441a888500ba016c01982f480b30d9c00b890100822e4415380390b8200a400d8059004a209c6c680c1110a0bec17a850d061203fc3ff83a900ce2aa403e8a3080b3005c1b38b91054e00e402c807581a622141e2814e80b30d9c00b8901008217043d383c909b21274092404197220a9c01c80010b0206d417d888507920f1c2408074807f002400b836717220a9c01c85c1007e010409c8107004a18b42dc8885002100fe2d685b30012005c1b38b91054e00e42e08491004a209c6c6803f110a098c26c84ed175a0c243c88984804f00241b3802709c2237a013c901004d0106248803f804a034409e4027805e00ac00e801706ce2e4415380390b8200fc6e083a909be205c18484ab0cd2123c6db81b500222cfc2bc80270cc6110a01fc02f06ce1704403847708fa36dc2dc82d1033a06d400882e91c421c7c0c78b18802f17841b38b91054e00e42e08017008201ec10c8ce5031a042c07e81670b7209c41688e2509e200fa020c017008210fc017801d12de17841b382a7080a0f2c02c80f30cba1eac0e281cf12660a7a02cc02f003a37041cf83a8808300744b785e106ce0a9c2e083c9078e19840fe8459092e2f0c1d48309037620fa00bc3671722170402080c107920f1c00b81db03a1005e24e85e1054e00e42e0807b0372060400b404186ce2e4401c804101a20d044e880df042601ea020c367022625bc2f08b91054e00e402c804105a238942b0819d00ba02b4092811f8c120e9a020c2a7064e13441b3811312de170441f805b01fa151c01a81db03a2093402083ca822725bc153830904e2075c1fc82ad09ed01661b3896f0bc22e4415380390b82084c10880d500f6006c0dc85b900b20c24138865b055a1f1c3e0818280b30d9c5c882a712de084c01c807b0372044c3d1883f084213dc0bd8547041601646eb811e8227006c2f08367007217041688e250ac208e408981c3074e0f1432841b992de178415385c101c204042b0801680f725bc2f082a70b8200d4396882300b600ce2838e24801300240198031054e00b41b8801f0b820dbc03d80110dee0dcc23483cc80f7002400f80011bea0f8c1b78033054e170417082dd05be20a42f08409167e17fc37182cd07fe04fc2064009801203040dc4009801200e403081bd0ff210fc19f807b0612178401c85c1107e162c2b585e683eb149c04a8056837b002401c8885037312241e3400980120f1c068862d002201ec1848b910b8212ac0dc834907ae2d4a0dcc07b0612002425583c7018e18b40088b0b079636345c882a70072170417d826303fa133423c80e103ea31542c5806d05dd00265c882a70922121417d8009078a25ac0c540098b821f341e4801101a600220cfc0b1156638920c5c2a70b821244247850d1c8501d627f83af0bc2190c0da896b00ea113c16f8579081209540c583f7033e18a42fc81b7037a09e42b689f10aad062e2f081a7058e17e203dcb910466194c03d80c107920f1c11d818b016206e20c5c2a70b82251c0c582f28477030437e883c846700041f141dd8a96009c0ee421f86aa18bc11984d0842f17c445641e99216277449c8ae51389038607084cc835f385c095418b892e098a0b2c0530e1d044e11d8b7a81cb05945a840c9832206a45624093821e0392043c8fd0ff6024c4654059810e0b34137805903d2152c4ef8108810f0b3409585bf1aa2012425180b10736140c2ef808508160142042c5a50b5a0fcc34180530a32158c3104081810217b43a9408385b637fa040c0870192099c04084a50f0102060648267010a020c0408113031218d43558087153a12843c140c98be21d4a04ac0490175021613380850e1617c438d408784ce021a042c267010a021e3c785f10fbd02162dd8083010e021413980950e120324122823d035e33c40c5809504ca0c2416b41af812a16ec6c58e0d0b7602546c58ac10e1208f410b8083010a12ec6648cef010a020c67684a90106021467983d30dba1e52064c5bb012a362c064869b094e12ec70684a681930254384823b0a0e099204ac0870102)) (q (ReplayFast.packedGroup 6 0x78407c839515162a4c20b806a80cf16ec2e085bf0bca2bbc0468ab9034a04dc70b812b0e1e064a017c5bb00c216f42e08067115e012c01780d5015a147c034406780ce01ec017c5bb0b8209a4144830f005d01ee033804b0b76018401085bd0b3e16fc2f285c101aa02bc3468ba50dca286c4f3813d00f61c3c04040af8b7a16ec584851f015b0efc2208c4c80cf01842e085bd03d6025c397845d0a4501862dd85c1000200842de80bd018203c4030828f00ce02b404488af15ae289c045814b07ae29f2056c5c10b7a00fc0298b0880c303c405e8001004216ec2e0830f15c21c1c0a5806107ae1c32054c5bb10d5025e2de85a10b3a16ec0e48d97053601dc04b851e80d716ec44b402180020082033c5bd0b821f6435181ea804301ac2ce80670042168424d851a80cf01ac03380210b3a168c17b83531c85022e2de85bf0b82052c0a28a73041a2a8a030c061155901ae03582e301162bbc047cab9011b17940a2813f148e29ec0c9408b80d60b8c2de85bb0b82014c045804b03d622bc56b8aa3028a04fc5138a7b14f9022e2dd85bd093e01b2035c02100ce16f42d085bb0b7e17942e08b6500a60224025828f0f7601b444e83c11bda0454116812b12c21ec403580b904561ff2044c5bd0b7617040f58172810328640a28a7880cf019c03ec7cb019d01ee2dd85bf0b822ae40b28a7280cf16742d185bb0b82019c1358269024d019e000807b009631544c5877f0b8216ec033407b800200842de85bb0b82035c12e8b85044201ec00084ff090216ec2df85c107a20f0418787070e7e2b845b08b59085a1d6c0a283b716ae2ab434581391d52279406d870c80f701b472d402f8b3a168c13582f2804300842de85bb0a3e00bc010806880ef16f42dd85c1043901a62dd85690ac62e6a030c711146500be01080530ad22e6c51a802f0aa602ea017c5bb0e7100862de85c1009600bc046808900421f645848b3d14de089c73887630ece1d7c2af8b9a805f0184017859d0b4601a403b845d0efe09ac17d40778b7e018407886bb009616f42dd85e50b8207ac31985eb183230b414b8041115e0654584816514f901d64578a7c80d301842dd85bf0bca170403486b50bd6000411681e102ca2d92034c04b0276200c017859d0b460d4c17d406180c216ec00085c100cf1c1c1878ae1028a123455640618b76170400085bd009607ac017859d0b4601844578afd06a60d32030c04b0b8216f40f580531612012c2de85c1007d016e01f88ae805f1c4c44d82690b7e17041008001003a00bc096805b14660b8c50e80231445016e030805300b50186000804b0b7a16ec2e088af15fa29f40a5814105c62a7a02dc00116ca0b8c177405584961efc084835900aa077202cc48d0691014652c86a2804b0954012404795ca21ca01fc5ed02f100ce19a8dff064500b62fa85ed110200b42f98053000200fc18b802d0be61cc402980010bda1764019849d13b100fe2e285d8805b07e4024803f005a014c00085ed093a127c004888702f207ac54680470982131c26486f9158a1d2c176809f048d011e0958649190101060008886807f000402985ed17aa1762016c5f50d6e17cc02980010baa0cd401685d90b8a12744b480330e620c1c10f4033822a2992016c053000217642e182af16a21f2419a802d070e0bea016c9270ca900ae0408214804f0204023401581020052012c0811c9d005e4dc88d5040a24aa004c009007238c418f4009804a005c0048098804b00941848039033d009600b80010012207c3904017802e002401c8901004e1744012802b05c62b72015c4d90ba20a9c000858113de377415385c10dd20b4c000847b10c6191c4b780611316022a012c0270ba2240415385c1000200942c086e900590096019802703ca00240d085d1002e0a9c17189fb0b5a0db401f8025005500fe0138009002e0b8c4fd836d0aba16b42d985d1054e17040c382d48067009c0f2883e805b15741684027804e38c441f4027804e24042e08e310092015c1f9802d024604d2016c0490ed1009e0248e311202005c15385c100ae0fcc6ee82e50dd2009c62c82d4804f005c6ee82e51c620024153849d1202015c1f985c10dd220740138933061a03aa013c81d1202015c1f985c10dd2055401285210f0e02bc0c287ee804b01740754017804e240415385c1002e174401283f30dd20b5402d847d00cd00ae2e086e900722aa4712831919321e8c2a687a8804b002400b8027004a0c2401c802100562aa47128769061200e4712805b155206842e882a70b8224cc0d183290faa0ddc016402b8042005c2e88027004a0c2400482a700721704015893303963894033832906d21ba4016c05113f500ae02980170ba2009c0128309120200e4015802d00da0a6413f8b2909b215e42a48102805b005c0138dd70ed1005e01382a7002e11f416a4017804e00941848901054e005c1f982d5061212ac2e982a70b820c6415d867c80572374013c025061200e401385a50ba61744015898500ae170425588990c622882015c4f30f6a009e012830912020a9c01c85c1004e00ac27884f303c600cc16e802d0b7217846f180850d8a161a016c02b007200cc0308901004a009c184802d02da12aa019c039120200940138309005600b427882a705f6290406280d31c060a4a016c4f303be) (ReplayFast.packedGroup 6 0xd741ac803b094601c4261843d07de07ec18380950c7a385a038c0210c460d6452c825a80a30d741ac840d101a01fc2bc809d008b091c2fc4021807600842ef8e0d00220d4c1644021804a0a3c1448041048606442a8800d02a60904254803b093e128c08c802105fa0af402288b280430654192835707ea18bc00082750fba00840bb4045913a23040828896804b0484000804500a20c2c090803900020114028809d016a00ec52c8221068a02341ac825105be096c2148025010201c403682bd05de22cc44b83470d2100963d2840d101a15e422780b30ae6039c012408d808a048414882430f4a0102028c35d0b02090c0204045807206440d48051064a06446f38163032a296406c8ac513f2130c12c86a306b20b8419d80450119014601d8121016a0e8c04c803b0072000404b82bd0746058c0c881a9024201b415b85831ac20b9416f82e3012a057c1ac84c300a100860e982bd004222ca052c0751309025611b80668077222c01d403d814a025425480a5094a00f405780bb000212a405a82bf05820a8c056886c815f000425089ff13c204542298ae50f8a24f4056c07502f100f605a803d06fa26f402489b4814b2bfc42d4099894212941e880a500020f8c04c83090e7a258405640a587a23be401880a4815b0bbc05b81f707ca0f7c5e640a983aa0b1200fc4a9016a007c052c73d0131024e2ef807680b337f476481d30125002e005805880df002c03740978016032a047c00b02b901160058044811b002c0e6408b80161132044c00b097d02060058b2680fb002c3f6407b8016193a03bc00b1b1501d6005898080e3002c1224069801616e2033c00b157501865ed8cfd028a32f202ec2a7060e0a32025c90902222092021c3d7027a117c23f40418016179a01ec4d3016900ee005854d00261f0c6c580a50d7e101c4b681ef0eed00360068aff042e21da01bc5550b2d00be29380b48053002c257400f86fe003a011c30706b9007619a835706b20abc3e48b51060e20ec11a816701b21b5a00cc3810169004e005859a801f128c05a400d915617b4456400b801616f42f285c1001a013c0f588a90382138a006c00f021e00342dd85bf0b821c3c066800a801f002c2df85c10456179400c800f049e00342de85bb0b8201d2006c5bf0b8200342f680130c9100362f28013001a014c0c940138b7e002c2e08224801f17ac005c00b00321f82006c5bf0b8204aa005c023003216f42dd804309fe002c05d800d145e2cac58880e3166a38ec302800f0a622d3a007c0190b7a16fc2e0882d00e22be401b803b174a04b4541400d8b7602ec005804309fe008c00c85bd0bca170401481eb174a0884344801d036e00340718013164209547268ecd1c7619943028281068a003c2988b928027006407185c10bca16f40f58689036e00741108ba5017613fc2df857f0ea2004c1a2802f00e200ec0968192805f18143058e3b0cce393414082531619004e3a885bb0b82179400c85bd03d61a240db801d174a13fc32f800f0c0a38ec726830f000d003e2df85c100e200ec096870c801b00f405d400b8b82002c77681c11152017401b85bd03d6088402180230176003401e85e5084e13fc2de85bf001e2c845ba831107a200ba007c57f16f2004c3038ea9105e29ba006c019169628bc52e8b45001e004a005c043004600642de85a10b3a16ec05d8029169628bc57c8b110a36002c5a7822100da14c400684e707ce2d12014c0bb005200f6521857f148d00a601180bb00522c842bf8b248053010c2dd80bb005200f427f85bd1ca2191471d8ea90c0a2f2c1e885311cca2e4c02080130dde2de2014cb050afe2c22005c04309fe008c00c85bd0b4216742dd85190a3602ec0148531009615fc5218b21160a038c0058e50809716ec2de806d0b82035c00c85e515f222bc00088870d3a0f9c20f4023803216f42dd85e50b82008c28f8a4900962c241248287115d012e00c85bd0bca17040df804a8047018403380690b7a17040f5802280cf019c030851317262e6c035c57b017501a60308a4700c22e0c033806109fe00642f28b931cca02d41f78069049e2c2420d803d17962e342ad8f2280cf018400c8b4e80c302ec00c80610afa2d2a030c4ff00c202ec2bb857f172e144c5bf83dd016a0fbc033806980ba1c5a033c01901c616f42dd85e50b822c1401e88bf1712106c535824f045214ac4574061948615fc05d404380c2019a020cb0900322d3c2de85bb0bca17041278a6f01ae22bc020840f0085019e0338a4715de05440a28b6505be2ae2033c0190b3a17040338b6506aa0522033c0190b76170477e40618b7a16ec28f404b8d1207aa017c2550ee62f2a010c89d0706225a00cc019004216ec2df84aa805316f42e08023961200fc03b40198046030c0148019004216fc2e08d9d1b7204f40968a79143205145394023805e008c0298aef011e00842f2813d07ae006c0c98db90296291a017c02300a62bbc0d6808e804700bc2dd85c1000216f42df8023009607ac04488af00c2289c0ac822b03c21c3c53e406195ae17042df814b011629f40d28137035d008e017806700c2000404b85bd0b7616fc44e85c10f7601f401081ad004604ac07280a90b7604542df85c10e2a13140f440238b7a16ec2df889d0b821eec08a8a7914e6008c0ac8d9b1aee))) (q (q (ReplayFast.packedGroup 6 0xbec2da8519003f02643948061022a028a005c10f032a002c1ac8a59003e026c3ed401f821e0654010818f00160d6400f807d0156030401581a9009202240618285094220aa015c10f0042063c005835d00920bf40a9830b18c202e200fc1a90092178c6f388490e8a083c371864b0b11002e0c781a914b2148c2208eb7031e06a452c8523018e1be414a80490042065403e806f112202ac00d80c90112007c1424009894a043c0058009032a128c329849d031e207405b8049050a0224002847f10420142004c4a3094a002c0fc8049093a00e4004805b03d600ac02b80b300f20334698402b8066002e08784a50016128c0158257008900be1ae804101de090c050402b893a0654329818f103a050a005c4a5094612741a280530e9220740d6803105ca0b8c021873d120201dc0a580850056002c0178bf08057052c17182e5021e0214005802f17ea2f1c0538bd901d210b40bf8199005618e2017c02f00da13640594077920201dc68e8d27019e2f4203bc07701aa035c5e94077979e034468f4053821e128c24e805308fe16a42d785b7011e01dc05b807f03ce034c05a8bce80ff052c09f8bbf016a2f0203bc4a3021e014c23f85af093a16dc2d4808f0b66129412b80b10ca6065404e84f900ee0a1409f80cb19a6336c05a8cd680ef13e414280cb1a4e346405a8d1e80a7128c480810f093a128c41080b700a30bbc06880d716a90116022809c80671c0c028811100650146252803680671c0c2528ba9094a07e403b809700920a140168001093a07540138051199a01fc0078a81054217440198882808b17bc0298111008900be01780ba815b30940248285001e02b206cc3d1088902d61e980b481af0f6405a40d587b602d2069c3e1016903461f280b4819f0f7405a40cd876202d2065c52d016903262568de4801b05bc00640c789860032062c1710019030e0b5800c809f177c00640038b4a000a005c1ad0015000e0278002817f074c5d7805a817b0dfc05a409183aa308c05483790ce230b41e78091109e08c2025c16900190026004804a802f002400b40878012021a032c00900c902e600480be8167002445d40af801222c2056c0091cc5028e00484b2813b00240b040998012158a04bc0090e31025600487b881270024498408d8012269a045c0091355020600487ee80ff002440d407780121fca038c0091191017600489be80b300244954055801224ba029c009122d01460048804809b00244354045801220da01fc00911b500ee00488a0806f002442e403580122272016c0091181009600488ed11d2155447840238012245c01b86d4802300c409782b0801300241118049050d002600086b90046014c01686ed0d82002415e81d309de003c00840238be6004401280230bc20024029878703a600b437686c114e218c44db40238bea0024012802300420c02011c0090f0e014c01681d30dda1b0453889b70012004401285f506020a2c14e80230bda24b2011c00d005a1bb433b8011093a002401188fb09621fd2011c0090f0e07c40164011804600b437686c100a6002400885fd03a61e1a008c01100120dd2011c3a1002300442ea86ff00a600b437686c10046074c00885fd0bea0024180402380121e1a008c009057a00b437686c100a6074c5388b6b03a6009414e802d0dda1b0423681151645002602a800901260092004c009005a1bb433b86790cda1bac012800d006a0164008802309aa17b425888328023002401686ed0cda00d433c802500b2004424e87eb001200b4376866d1599004601686ed0d52004405a800d0fae397a01ac5ed10d900460128011001200b437686790cda01642f685f5002600844914011801200b4376866d004a004401a8ec90be617b4009894a806b128c00880090572065a008c009057200b43788053004a17541ca8011061e14fc6dc858100f900461ca84a30256153403b82910b1221140cd87f6801300b437682090d82014c01285d50076002415384a300220e2401a87cf02523184420403589aa29c40e982d50e8e04a2008c03b009a002425182a7004a00b437682090d521b04029854d09ca014426a84e914e20de40e9874705aa05d408780550eee028c01a810101f601740228131001a004410186db0bfe311c7218dd50915004615382d501f615343bb8baf04f6055c12e814704d20044721808b040e00fa022c2a705aa03ec2a684d50e8e128c0ba8777175e13941f8891f040609ec0ab825d028e09a44b58e430116011202ec03b004a014c01686ed0d82014427483790d4a1b3c6d4405580260092028c5d5004a00ec028876d0e71014601d8009004a128c2a680511b52107a028c00d005a1bb43548379160e2daa026c0250a9a29d2022cd15007f0fbc2f5879a807700b43788053004a15342cb86d109d61cc2012c5ed004a23ac01286b9005a1bb4360805309ca00ec0048baf18c2074c68387b3140e127c02e403b804a014c000802d0dda0ed42cb40258d7200b437686c100a6139453881d3175e00fa011c5c708ad0086010854b02121efc03380230192015404e8653081a2034012823f06ba01142bc40258bf60082011c0210f7e0424024854b0952008c594885905960772011c021094604240f189e70bd608fc0284021804a00842f58325032a01342518db9004604b2010c0250042) (ReplayFast.packedGroup 5 0x4c3aa400d894a000a005c0490361002657f8002800f38c400140058942000e03889b1000a001c0068401017600b4000804900b600dc6fc8049050a000c0488c23001e1d82003c7030007100443380491376219c0fc800300b60a140038009009a00d401b8005003e11d2003c0031376219c0fc803500760124002805b08a6007401b400393760c5c43380210016000401089bb10ce2ebc1538007000601f2003c9bb10ce07e40248baf056207645bd8c611ba200b40108d07000e018c0db8357065602fc00882850756005401f8093011608141c18d44802b00b44338049050a26ec00284530f0a114c4338049050a00b426a89bb007200840fc83ab1bf6017446b801700b235146a385c91a920e141bd842b01b21a8400a82a5062900464dd8039009207e404a800111062ebc0ec801116f6028c6a48b3100fa02341d58dfb1a8a10446a3400b809226ec0fc82a900160aaa010c3071375007e24f80188037006c1618b1b0ce5006e2cc801b08e50076237801b80022d22006c1f910cd0026004800d00ce150c00e8009001a019c2a189848013174c15789bb16a22ef419a808305f604e409d8dcd0011000e0018580801700340338543130a002c00680670a860072006c28500e6002e01080a4801300245a880c3010100260168001000a09844418b510106054c004800d00160124433400b850a02fc0058a29017a1d82006c7c904062d440a98261066a05f4000800510ce012414280bf03d6002c51480ad09460b1409580710ce231fc349822e801705f436386c90c6e19d40c482c5010d00263e4820316a20034062804f000a01f415d8285017e0024036851f0ba2127c55f400989aa104c012802303aa2a240544005801600e400280090365002e0028009021e12a4630832e800b043c0ca801b01de0d741858021021e063c0ca801b01de0d641ae80ed00160e1c05b802f0082027c04d80c10352296400e82e105b20014034801f009620ac24f848900a1007e379854e8037043c0c78021032a007c1c385eb0286006c10d831d05c201ea00dc10f031e002c0048195003e00ac019849f070e17ac2c98021000206a401880c7087a017c630801d00ca032400d80ab02660a140168729004e045402a4031821e063c0058195003e00ac1c385eb02860d4c4188021016e296429b833700d600c2019ca590956131c12d402f90921d1407b85570c3a14e4016402b832a12a4090800106161604017401f821e06541ab85eb06160024005802106b20a6c087818f0352365c1368269032a08d41c386cb005631842e8801e80570d6411a802a806300b403080af040a1de2015c10f18c2)) (q (ReplayFast.packedGroup 3 0x14008807500010016010800d000a02240074011801a004400e8023004a006a008c00300290026024800a800300040038015002e004400480f4801f00040038011001e007a004c009023900960048362804700240a64021801221e200fc00910e900760048872802f00243f3401580122142008c00910c1003e004804710a1000e2f88002801702ec2f78003800e000c008885e80070024440800b000e217c45a8003002a1fc4254800d113e000400c800e802b000c006889f022a0004014886d1d9219cc0098699003211c422984a11145004e254800280230044006889e8023000c15c803c801f0ae407a811710da) (ReplayFast.packedGroup 0 0xe0024001801300160034010801d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29610 : (runProg 6 (evenMask 217) (s29610,get4 s29610 0) p29610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s29610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4971,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z5862 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6887,Z1897,Z1897⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),Z6124,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,(R Z7093 u116 116),Z2189,Z2189⟩,Z3611⟩,⟨⟨(R u65 Z422 65),(R Z5378 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1407,Z6376,Z1407,Z1407⟩,⟨Z2619,(R Z7438 u80 80),Z2619,Z2619⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5648 u117 117),Z654,Z654⟩,⟨Z1726,(R Z6636 u104 104),Z1726,Z1726⟩,⟨(R u64 Z2898 64),(R Z7832 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z24 65),Z5019,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5968,Z1076,Z1076⟩,⟨(R (R Z1972 u104 104) u110 110),Z6920,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3386⟩,⟨⟨Z289,(R (R Z5163 u20 20) u84 84),Z289,Z289⟩,⟨Z1235,(R Z6176 u80 80),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7173 u80 80),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3691⟩,⟨⟨Z484,Z5519,Z484,Z484⟩,⟨(R Z1495 u94 94),(R Z6430 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,(R Z7473 u80 80),Z2668,Z2668⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z5705,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6723,Z1758,Z1758⟩,(R u121 Z2951 121),(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5063 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,Z6008,Z1115,Z1115⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6993,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3495⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u58 58),Z6244,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7241,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3776⟩,⟨⟨(R u12 Z548 12),Z5578,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1591 91),Z6492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7595 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6757,Z1799,Z1799⟩,(R u126 (R u121 Z2998 121) 126),Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5102 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z6062,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z7056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3545⟩,⟨⟨(R u7 Z339 7),(R Z5303 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1374 91),(R Z6310 u80 80),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2548 121),(R Z7295 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825⟩,⟨⟨Z625,Z5608,Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z6550 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2839,(R Z7746 u116 116),Z2839,Z2839⟩,(R Z4239 u117 117)⟩,⟨⟨Z907,(R Z5806 u127 127),Z907,Z907⟩,⟨Z1831,(R Z6843 u104 104),Z1831,Z1831⟩,(R u126 (R u121 Z3157 121) 126),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4983,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,Z5866,Z1041,Z1041⟩,⟨(R Z1921 u117 117),Z6891,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5133 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,Z6136,Z1210,Z1210⟩,⟨(R u111 (R u108 Z2220 108) 111),Z7122,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,Z3642⟩,⟨⟨(R u65 Z430 65),Z5388,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1424 91),(R Z6394 u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2651,(R (R Z7448 u80 80) u104 104),Z2651,Z2651⟩,Z4069⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5652 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1739,(R Z6654 u104 104),Z1739,Z1739⟩,(R (R Z2928 u104 104) u128 128),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5032 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5976,Z1088,Z1088⟩,⟨Z1977,(R Z6934 u80 80),Z1977,Z1977⟩,Z3427⟩,⟨⟨Z295,(R (R Z5169 u20 20) u84 84),Z295,Z295⟩,⟨(R u121 Z1268 121),Z6188,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7191 u80 80),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3708⟩,⟨⟨(R Z488 u76 76),(R Z5538 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1499,Z6448,Z1499,Z1499⟩,⟨Z2674,(R (R Z7482 u80 80) u104 104),Z2674,Z2674⟩,(R (R Z4133 u20 20) u84 84)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5716 u127 127),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1762,Z6732,Z1762,Z1762⟩,(R u121 Z2956 121),Z4524⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z6024 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z7000,Z2053,Z2053⟩,Z3503⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7249,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3783⟩,⟨⟨(R u12 Z554 12),Z5584,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1612,Z6512,Z1612,Z1612⟩,⟨(R u126 Z2815 126),(R Z7647 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5777,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z6782 u80 80),Z1814,Z1814⟩,(R u57 Z3030 57),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5112 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z6080,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z7063 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3551⟩,⟨⟨(R u7 Z343 7),(R Z5308 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1381 91),(R Z6324 u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7302 u80 80) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z632,(R Z5616 u127 127),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7753,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4272⟩,⟨⟨(R Z911 u84 84),(R Z5828 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1848,Z6857,Z1848,Z1848⟩,(R u64 Z3220 64),(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4990 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R (R Z5870 u117 117) u127 127),Z1051,Z1051⟩,⟨Z1925,Z6895,Z1925,Z1925⟩,Z3373⟩,⟨⟨Z247,(R (R Z5138 u20 20) u84 84),Z247,Z247⟩,⟨Z1223,Z6148,Z1223,Z1223⟩,⟨(R u108 Z2224 108),(R Z7143 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3651⟩,⟨⟨(R u12 Z452 12),(R (R Z5414 u117 117) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1447,Z6406,Z1447,Z1447⟩,⟨Z2657,(R (R Z7459 u80 80) u116 116),Z2657,Z2657⟩,Z4084⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5683 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,(R u57 Z2940 57),Z4464⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5052 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5988,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6940 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3446⟩,⟨⟨(R u7 Z304 7),(R (R Z5180 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6200,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z7195 u80 80),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3715⟩,⟨⟨(R Z492 u76 76),Z5557,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1578 u27 27),Z6456,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2683,(R Z7550 u116 116),Z2683,Z2683⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z5731 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1773,Z6740,Z1773,Z1773⟩,(R u121 Z2960 121),Z4543⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5075 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z6036,Z1129,Z1129⟩,⟨Z2083,(R Z7030 u104 104),Z2083,Z2083⟩,Z3522⟩,⟨⟨(R u71 Z331 71),Z5245,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1337 u94 94),(R Z6276 u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2507,(R Z7267 u104 104),Z2507,Z2507⟩,Z3800⟩,⟨⟨(R u12 Z563 12),Z5595,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u64 Z1626 64),(R Z6528 u116 116),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2825,(R Z7695 u116 116),Z2825,Z2825⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z859,(R Z5783 u117 117),Z859,Z859⟩,⟨Z1818,(R (R Z6788 u80 80) u104 104),Z1818,Z1818⟩,(R u121 (R u91 Z3059 91) 121),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5116 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),Z6100,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7072 u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3568⟩,⟨⟨(R u71 Z366 71),(R Z5312 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1388 91),(R (R Z6344 u80 80) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2596,Z7337,Z2596,Z2596⟩,Z3862⟩,⟨⟨Z644,(R Z5628 u117 117),Z644,Z644⟩,⟨(R u65 Z1700 65),Z6600,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7797,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4312 u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z5833 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1871,(R Z6867 u116 116),Z1871,Z1871⟩,(R u64 (R u62 Z3268 62) 64),(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5009,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),Z5958,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6909,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3380⟩,⟨⟨Z270,(R (R (R Z5147 u20 20) u84 84) u127 127),Z270,Z270⟩,⟨(R Z1230 u84 84),(R Z6164 u116 116),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u111 Z2232 111),(R Z7156 u116 116),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3677⟩,⟨⟨Z472,Z5513,Z472,Z472⟩,⟨(R (R Z1472 u30 30) u61 61),Z6416,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R (R Z7466 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4113⟩,⟨⟨(R u7 Z707 7),Z5699,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z6688 u104 104),Z1754,Z1754⟩,(R u57 Z2947 57),Z4475⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5057 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5998,Z1108,Z1108⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6976,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3469⟩,⟨⟨(R u7 Z317 7),(R (R Z5184 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,(R Z6226 u116 116),Z1288,Z1288⟩,⟨(R u111 Z2334 111),Z7205,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3738⟩,⟨⟨(R u91 Z535 91),Z5564,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1582,Z6472,Z1582,Z1582⟩,⟨Z2735,Z7589,Z2735,Z2735⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5748 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z6749 u80 80),Z1791,Z1791⟩,(R u121 Z2964 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z6052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z7043,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3530⟩,⟨⟨(R u7 Z335 7),Z5275,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),(R Z6296 u80 80),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2535 121),(R Z7278 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z615,(R Z5604 u117 117),Z615,Z615⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6542,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2830,(R Z7732 u116 116),Z2830,Z2830⟩,Z4211⟩,⟨⟨(R Z887 u20 20),(R Z5787 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,(R Z6816 u116 116),Z1824,Z1824⟩,(R (R Z3095 u44 44) u58 58),Z4724⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5121 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z6110 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),(R Z7076 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3591⟩,⟨⟨(R u1 Z398 1),(R Z5362 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),Z6358,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2610 u116 116),(R Z7413 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩,⟨⟨Z650,Z5640,Z650,Z650⟩,⟨Z1712,(R Z6622 u116 116),Z1712,Z1712⟩,⟨(R u64 Z2886 64),(R (R Z7810 u104 104) u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4408 u117 117)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5837 u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1888,(R Z6883 u116 116),Z1888,Z1888⟩,Z3318,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4975 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5863 u117 117),Z1023,Z1023⟩,⟨(R Z1918 u117 117),Z6888,(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z3328⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5127 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z6126,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z7097,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,Z3613⟩,⟨⟨(R u65 Z424 65),Z5379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1410 12),Z6380,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2620,(R (R Z7439 u80 80) u104 104),Z2620,Z2620⟩,Z4056⟩,⟨⟨Z657,(R (R Z5649 u117 117) u127 127),Z657,Z657⟩,⟨Z1729,(R Z6646 u116 116),Z1729,Z1729⟩,⟨Z2908,(R (R Z7848 u104 104) u116 116),Z2908,Z2908⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5020 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R Z5970 u80 80),Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u110 110),Z6923,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3388⟩,⟨⟨Z292,(R (R (R Z5164 u20 20) u84 84) u127 127),Z292,Z292⟩,⟨(R u57 Z1242 57),Z6178,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z7179,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3694⟩,⟨⟨Z485,(R Z5520 u127 127),Z485,Z485⟩,⟨(R Z1496 u94 94),(R Z6432 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,(R (R Z7474 u80 80) u104 104),Z2669,Z2669⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5706 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z6725,Z1759,Z1759⟩,(R u121 Z2953 121),Z4503⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5065 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z6010 u104 104),Z1118,Z1118⟩,⟨Z2042,Z6995,Z2042,Z2042⟩,Z3498⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6248,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7243 u104 104),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3778⟩,⟨⟨(R u12 Z549 12),(R Z5580 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1603 u127 127),Z6500,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2809 126),Z7596,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5760 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z6759 u104 104),Z1805,Z1805⟩,Z3018,Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5107 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z6068,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z7059,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3546⟩,⟨⟨(R u7 Z340 7),Z5304,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R Z6312 u80 80),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2556 u117 117),(R Z7298 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3830⟩,⟨⟨Z626,(R Z5613 u117 117),Z626,Z626⟩,⟨(R u1 Z1666 1),(R Z6552 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2848,Z7747,Z2848,Z2848⟩,(R Z4240 u117 117)⟩,⟨⟨Z908,(R Z5812 u117 117),Z908,Z908⟩,⟨Z1834,(R Z6846 u116 116),Z1834,Z1834⟩,(R u126 Z3197 126),(R (R Z4904 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4987 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5867 u127 127),Z1044,Z1044⟩,⟨(R Z1922 u117 117),Z6892,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3357⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5135 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z6138,Z1212,Z1212⟩,⟨(R u111 (R u108 Z2221 108) 111),(R Z7123 u104 104),(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,Z3644⟩,⟨⟨(R u65 Z431 65),Z5395,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1427 91),Z6400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2652,(R (R Z7451 u80 80) u116 116),Z2652,Z2652⟩,Z4071⟩,⟨⟨Z683,Z5661,Z683,Z683⟩,⟨Z1741,(R Z6656 u104 104),Z1741,Z1741⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5047 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5980,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6935 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3428⟩,⟨⟨Z296,(R (R Z5170 u20 20) u84 84),Z296,Z296⟩,⟨(R u121 Z1270 121),Z6192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z7192 u80 80),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3710⟩,⟨⟨(R Z489 u76 76),Z5540,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,⟨Z2677,(R (R Z7488 u80 80) u116 116),Z2677,Z2677⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5723,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z6733 u80 80),Z1763,Z1763⟩,(R u121 Z2957 121),Z4535⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5070 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z6028,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2054 u48 48),Z7001,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3505⟩,⟨⟨(R u71 Z328 71),Z5206,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,⟨(R u111 Z2438 111),(R Z7255 u116 116),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3793⟩,⟨⟨(R u12 Z557 12),(R Z5585 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1614,(R Z6514 u104 104),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z7650 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5779 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,(R Z6783 u80 80),Z1815,Z1815⟩,(R u121 Z3046 121),Z4699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5113 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6082 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,(R Z7069 u80 80),Z2131,Z2131⟩,Z3563⟩,⟨⟨(R u7 Z344 7),(R (R Z5309 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1384 91),(R Z6328 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7322,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z635,Z5617,Z635,Z635⟩,⟨(R u65 Z1694 65),Z6580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7754 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4276⟩,⟨⟨(R Z912 u84 84),Z5829,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u108 Z1853 108),(R Z6858 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z3237 u47 47) u61 61),(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R (R Z5871 u117 117) u127 127),Z1054,Z1054⟩,⟨Z1928,(R Z6896 u104 104),Z1928,Z1928⟩,Z3375⟩,⟨⟨Z267,(R (R Z5142 u20 20) u84 84),Z267,Z267⟩,⟨Z1224,(R Z6150 u104 104),Z1224,Z1224⟩,⟨(R u108 Z2225 108),Z7146,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3663⟩,⟨⟨(R u12 Z453 12),Z5415,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,Z6408,Z1461,Z1461⟩,⟨Z2658,(R Z7461 u80 80),Z2658,Z2658⟩,Z4092⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5686 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1750,(R (R Z6682 u104 104) u116 116),Z1750,Z1750⟩,(R u57 Z2941 57),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5053 u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z5990,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R Z6941 u80 80) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3447⟩,⟨⟨(R u7 Z311 7),(R (R Z5181 u20 20) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6208,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z7197 u80 80) u104 104),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3733⟩,⟨⟨Z493,Z5561,Z493,Z493⟩,⟨(R Z1579 u27 27),Z6460,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2689 u20 20),Z7568,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u12 Z775 12),Z5741,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,(R u121 Z2961 121),Z4571⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5078 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z6040,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z7036 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5246 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1338,(R Z6288 u116 116),Z1338,Z1338⟩,⟨(R u57 Z2509 57),(R Z7270 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z599,Z5596,Z599,Z599⟩,⟨Z1637,Z6532,Z1637,Z1637⟩,⟨Z2826,Z7696,Z2826,Z2826⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z864,(R Z5784 u117 117),Z864,Z864⟩,⟨Z1819,(R (R Z6791 u80 80) u116 116),Z1819,Z1819⟩,(R u121 (R u91 Z3060 91) 121),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5117 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z6102,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7073 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5348 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1389 91),(R Z6348 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2605,(R Z7338 u104 104),Z2605,Z2605⟩,Z3866⟩,⟨⟨Z646,Z5629,Z646,Z646⟩,⟨(R u65 Z1701 65),Z6604,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,(R Z7798 u104 104),Z2878,Z2878⟩,Z4372⟩,⟨⟨Z917,(R (R Z5834 u117 117) u127 127),Z917,Z917⟩,⟨Z1876,(R Z6869 u104 104),Z1876,Z1876⟩,(R u64 (R u62 Z3275 62) 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z5960,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1957,Z6911,Z1957,Z1957⟩,Z3382⟩,⟨⟨Z284,(R (R Z5151 u20 20) u84 84),Z284,Z284⟩,⟨(R Z1231 u84 84),Z6168,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u111 Z2233 111),(R Z7158 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3679⟩,⟨⟨Z473,Z5516,Z473,Z473⟩,⟨Z1485,Z6420,Z1485,Z1485⟩,⟨(R Z2663 u116 116),(R Z7468 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5701 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z6710 u116 116),Z1755,Z1755⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4484⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5059 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1109,Z6000,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6982,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R (R Z5185 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1302,Z6232,Z1302,Z1302⟩,⟨(R u111 Z2336 111),Z7217,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3756⟩,⟨⟨(R u91 Z538 91),(R Z5565 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1584 91),(R Z6476 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7590,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5749 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z6753,Z1793,Z1793⟩,(R u126 (R u121 Z2992 121) 126),Z4631⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5085 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z6056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z7048 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3531⟩,⟨⟨(R u7 Z336 7),Z5283,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R Z6300 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2541 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨Z620,Z5605,Z620,Z620⟩,⟨(R (R Z1657 u80 80) u128 128),Z6544,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2833,(R Z7739 u116 116),Z2833,Z2833⟩,Z4224⟩,⟨⟨Z895,(R Z5788 u127 127),Z895,Z895⟩,⟨Z1825,Z6828,Z1825,Z1825⟩,(R u108 Z3107 108),(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1177,(R Z6112 u80 80),Z1177,Z1177⟩,⟨Z2171,(R (R Z7077 u80 80) u104 104),Z2171,Z2171⟩,Z3596⟩,⟨⟨(R u65 Z415 65),Z5364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1393 91),Z6360,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2611,(R (R Z7429 u80 80) u104 104),Z2611,Z2611⟩,Z3885⟩,⟨⟨Z651,(R Z5643 u117 117),Z651,Z651⟩,⟨Z1720,Z6628,Z1720,Z1720⟩,⟨Z2888,(R Z7817 u116 116),Z2888,Z2888⟩,Z4422⟩,⟨⟨(R Z943 u27 27),(R (R Z5859 u117 117) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,Z3319,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4977,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z5864 u117 117),Z1032,Z1032⟩,⟨Z1919,Z6889,Z1919,Z1919⟩,Z3351⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5128 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,Z6130,Z1206,Z1206⟩,⟨(R u108 Z2217 108),Z7119,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3620⟩,⟨⟨(R u65 Z427 65),Z5380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u12 Z1413 12),(R Z6382 u104 104),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2623,(R Z7443 u80 80),Z2623,Z2623⟩,Z4060⟩,⟨⟨Z663,Z5650,Z663,Z663⟩,⟨Z1732,(R Z6648 u116 116),Z1732,Z1732⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4440⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5027,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z5972 u80 80),Z1079,Z1079⟩,⟨(R Z1975 u110 110),Z6925,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3390⟩,⟨⟨Z293,(R (R Z5167 u20 20) u84 84),Z293,Z293⟩,⟨(R u57 Z1254 57),Z6180,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7183 u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3696⟩,⟨⟨Z486,(R Z5528 u117 117),Z486,Z486⟩,⟨(R Z1497 u94 94),(R Z6442 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R Z7478 u80 80),Z2671,Z2671⟩,(R (R Z4127 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5707 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,(R Z6726 u104 104),Z1760,Z1760⟩,(R u121 Z2954 121),Z4506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5067 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R Z6012 u104 104),Z1121,Z1121⟩,⟨(R Z2051 u48 48),(R Z6996 u104 104),(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3500⟩,⟨⟨(R u71 Z325 71),(R (R Z5190 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6252,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7246 u116 116),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3780⟩,⟨⟨(R u12 Z551 12),(R Z5581 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1606,Z6502,Z1606,Z1606⟩,⟨(R u126 Z2812 126),Z7644,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5766,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z6762 u116 116),Z1808,Z1808⟩,(R u57 Z3019 57),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5110 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z6072,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z7061,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3547⟩,⟨⟨(R u7 Z341 7),(R Z5306 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1377 91),(R Z6316 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2560,(R Z7300 u80 80),Z2560,Z2560⟩,Z3833⟩,⟨⟨Z628,Z5614,Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z6562 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2857,(R Z7749 u104 104),Z2857,Z2857⟩,Z4243⟩,⟨⟨Z909,(R Z5815 u127 127),Z909,Z909⟩,⟨Z1837,(R Z6854 u116 116),Z1837,Z1837⟩,(R u126 Z3204 126),(R (R Z4905 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4988,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,(R Z5868 u127 127),Z1047,Z1047⟩,⟨(R Z1923 u117 117),Z6893,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3359⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5136 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,Z6140,Z1217,Z1217⟩,⟨(R u111 (R u108 Z2222 108) 111),Z7137,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,Z3645⟩,⟨⟨Z436,(R Z5396 u127 127),Z436,Z436⟩,⟨Z1433,Z6402,Z1433,Z1433⟩,⟨Z2655,(R Z7455 u80 80),Z2655,Z2655⟩,Z4072⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5670,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,(R Z6666 u116 116),Z1743,Z1743⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4462⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5984,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6937 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3441⟩,⟨⟨Z297,(R (R (R Z5171 u20 20) u84 84) u127 127),Z297,Z297⟩,⟨(R u121 Z1271 121),Z6194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z7193 u80 80),Z2295,Z2295⟩,Z3712⟩,⟨⟨(R Z490 u76 76),(R Z5541 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1557,Z6452,Z1557,Z1557⟩,⟨Z2678,Z7512,Z2678,Z2678⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5724 u127 127),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1764,Z6737,Z1764,Z1764⟩,(R u121 Z2958 121),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5071 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),Z6030,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u48 48),Z7003,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3506⟩,⟨⟨(R u71 Z329 71),Z5222,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z6268,Z1328,Z1328⟩,⟨(R u111 Z2440 111),Z7265,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3795⟩,⟨⟨(R u12 Z558 12),(R Z5586 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u64 Z1615 64),(R Z6516 u104 104),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2818 126),Z7689,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5780,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z6785 u80 80),Z1816,Z1816⟩,(R u121 (R u91 Z3048 91) 121),Z4703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6084 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7070 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3564⟩,⟨⟨(R u71 Z361 71),Z5310,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1386 91),(R (R Z6332 u80 80) u104 104),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7335,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z637,(R Z5624 u127 127),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z6584 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7758,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4284⟩,⟨⟨(R Z913 u84 84),(R Z5831 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1859 108),(R Z6861 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4918 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5007,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,(R Z5872 u127 127),Z1060,Z1060⟩,⟨Z1931,(R Z6899 u116 116),Z1931,Z1931⟩,Z3376⟩,⟨⟨Z268,(R (R Z5145 u20 20) u84 84),Z268,Z268⟩,⟨Z1228,(R Z6152 u104 104),Z1228,Z1228⟩,⟨(R u111 Z2226 111),(R Z7147 u104 104),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3670⟩,⟨⟨(R u12 Z456 12),(R Z5416 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6410,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2659,(R Z7462 u80 80),Z2659,Z2659⟩,Z4104⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5696,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1751,(R (R Z6684 u104 104) u116 116),Z1751,Z1751⟩,(R u57 Z2945 57),Z4471⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z5992,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z6944 u80 80) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3454⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z6212,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7200 u80 80) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3735⟩,⟨⟨(R Z519 u27 27),(R Z5562 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1580 91),Z6464,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2691 u20 20),Z7578,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R Z782 u48 48),(R Z5742 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1788,(R Z6743 u104 104),Z1788,Z1788⟩,(R u121 Z2962 121),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5082 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z6044 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z7038 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3525⟩,⟨⟨(R u71 Z333 71),Z5266,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1339 u94 94),Z6292,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2512 57),(R Z7273 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨Z606,(R Z5597 u127 127),Z606,Z606⟩,⟨(R (R Z1654 u94 94) u128 128),Z6536,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2827,(R Z7716 u116 116),Z2827,Z2827⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z882,(R (R Z5785 u117 117) u127 127),Z882,Z882⟩,⟨Z1821,Z6796,Z1821,Z1821⟩,Z3071,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5118 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),Z6104,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7074 u80 80),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3570⟩,⟨⟨Z387,Z5350,Z387,Z387⟩,⟨(R u91 Z1390 91),Z6352,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2607 u116 116),(R Z7360 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3868⟩,⟨⟨Z647,Z5630,Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z6610 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2884,(R Z7801 u116 116),Z2884,Z2884⟩,Z4380⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5835,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1879,(R (R Z6876 u104 104) u116 116),Z1879,Z1879⟩,(R u64 (R u62 Z3277 62) 64),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5017 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),Z5962,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1960,(R Z6912 u104 104),Z1960,Z1960⟩,Z3384⟩,⟨⟨Z287,(R (R Z5155 u20 20) u84 84),Z287,Z287⟩,⟨(R Z1233 u84 84),Z6172,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z7165 u104 104) u116 116),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3689⟩,⟨⟨Z476,(R Z5517 u117 117),Z476,Z476⟩,⟨Z1487,Z6424,Z1487,Z1487⟩,⟨Z2665,(R (R Z7469 u80 80) u104 104),Z2665,Z2665⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5702 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z6712 u116 116),Z1756,Z1756⟩,(R u121 Z2949 121),Z4491⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5060 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z6002,Z1112,Z1112⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6983,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3473⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6236 u80 80),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2339,Z7237,Z2339,Z2339⟩,Z3763⟩,⟨⟨(R Z541 u76 76),(R Z5576 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1585 91),(R Z6486 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7591,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5751 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z6754,Z1794,Z1794⟩,(R u126 (R u121 Z2996 121) 126),(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5086 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z6058,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z7051 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3533⟩,⟨⟨(R u7 Z337 7),Z5290,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R Z6304 u80 80),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2542 121),(R Z7286 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3809⟩,⟨⟨Z621,Z5606,Z621,Z621⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6546,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2834,Z7742,Z2834,Z2834⟩,Z4235⟩,⟨⟨Z897,Z5794,Z897,Z897⟩,⟨Z1828,Z6840,Z1828,Z1828⟩,(R (R Z3119 u116 116) u128 128),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5124 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,Z6114,Z1182,Z1182⟩,⟨(R u108 Z2177 108),(R (R Z7080 u80 80) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3609⟩,⟨⟨(R u65 Z418 65),Z5371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,Z6362,Z1394,Z1394⟩,⟨(R Z2612 u116 116),(R Z7433 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3886⟩,⟨⟨Z652,Z5644,Z652,Z652⟩,⟨Z1723,Z6632,Z1723,Z1723⟩,⟨(R u64 Z2895 64),Z7822,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4423⟩,⟨⟨(R u91 Z958 91),Z5860,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1894,Z6885,Z1894,Z1894⟩,Z3321,(R Z4951 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4981,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R (R Z5865 u117 117) u127 127),Z1038,Z1038⟩,⟨(R Z1920 u117 117),Z6890,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3352⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5132 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u20 20),Z6132,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2219 108),Z7120,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3633⟩,⟨⟨(R u65 Z428 65),(R Z5381 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1421 91),(R Z6384 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2632,(R Z7445 u80 80),Z2632,Z2632⟩,Z4068⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5651 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,Z6652,Z1735,Z1735⟩,(R (R Z2926 u116 116) u128 128),Z4451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5031,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5974,Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u110 110),Z6926,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3425⟩,⟨⟨Z294,(R (R (R Z5168 u20 20) u84 84) u117 117),Z294,Z294⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6184,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u108 Z2282 108),(R Z7186 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3707⟩,⟨⟨(R Z487 u76 76),Z5537,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1498 u94 94),(R Z6444 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2672,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2672,Z2672⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z5715,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z6731,Z1761,Z1761⟩,(R u121 Z2955 121),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5068 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R Z6022 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u48 48),(R Z6999 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3501⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1316,Z6256,Z1316,Z1316⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7247,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3782⟩,⟨⟨(R u12 Z552 12),(R (R Z5583 u117 117) u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1611,Z6508,Z1611,Z1611⟩,⟨(R u126 Z2813 126),Z7646,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5767 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z6777 u116 116),Z1813,Z1813⟩,(R u57 Z3021 57),Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z6076,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z7062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3550⟩,⟨⟨(R u7 Z342 7),(R Z5307 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1379 91),(R Z6320 u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2576,(R Z7301 u80 80),Z2576,Z2576⟩,Z3841⟩,⟨⟨Z631,Z5615,Z631,Z631⟩,⟨(R u65 Z1689 65),Z6568,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2858,(R Z7752 u116 116),Z2858,Z2858⟩,(R Z4252 u127 127)⟩,⟨⟨Z910,(R Z5816 u127 127),Z910,Z910⟩,⟨(R u108 Z1846 108),Z6856,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4989,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R Z5869 u117 117),Z1049,Z1049⟩,⟨Z1924,Z6894,Z1924,Z1924⟩,Z3372⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z6144,Z1222,Z1222⟩,⟨(R u108 Z2223 108),(R Z7140 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3649⟩,⟨⟨Z440,(R Z5413 u117 117),Z440,Z440⟩,⟨(R (R Z1446 u76 76) u84 84),Z6404,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2656,(R (R Z7456 u80 80) u104 104),Z2656,Z2656⟩,Z4080⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5671 u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1744,(R Z6668 u116 116),Z1744,Z1744⟩,(R u57 Z2939 57),Z4463⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5051 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5986,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z6939 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3443⟩,⟨⟨Z298,(R (R Z5178 u20 20) u84 84),Z298,Z298⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6196,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7194 u80 80),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3713⟩,⟨⟨Z491,Z5549,Z491,Z491⟩,⟨(R Z1574 u27 27),Z6454,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2680,(R Z7529 u116 116),Z2680,Z2680⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5730,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1765,Z6738,Z1765,Z1765⟩,(R u121 Z2959 121),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),Z6032,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2056 u48 48),(R Z7007 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3519⟩,⟨⟨(R u71 Z330 71),Z5242,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1336 u94 94),Z6272,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u111 Z2453 111) u127 127),Z7266,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3799⟩,⟨⟨(R u12 Z560 12),Z5587,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1623,(R Z6526 u116 116),Z1623,Z1623⟩,⟨(R Z2821 u117 117),(R Z7692 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5782 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R Z6786 u80 80),Z1817,Z1817⟩,(R u121 Z3058 121),(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5115 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z6094 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7071 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),(R Z5311 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1387 91),(R (R Z6342 u80 80) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7336,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z641,Z5627,Z641,Z641⟩,⟨(R u65 Z1698 65),(R Z6596 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u127 127),(R (R Z7761 u104 104) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z914 u84 84),(R Z5832 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6864 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5008 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z5956,Z1070,Z1070⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,Z3378⟩,⟨⟨Z269,(R (R Z5146 u20 20) u84 84),Z269,Z269⟩,⟨(R Z1229 u84 84),(R Z6162 u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2230,(R Z7153 u104 104),Z2230,Z2230⟩,Z3671⟩,⟨⟨Z459,(R Z5417 u127 127),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z6412,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2660 u116 116),(R (R Z7463 u80 80) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4108 u117 117)⟩,⟨⟨Z705,(R Z5698 u117 117),Z705,Z705⟩,⟨Z1752,(R Z6686 u104 104),Z1752,Z1752⟩,(R u57 Z2946 57),Z4472⟩⟩,⟨⟨⟨Z35,(R Z5056 u127 127),Z35,Z35⟩,⟨Z1106,Z5996,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z6961,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3456⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z6216 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2332 111),(R Z7201 u80 80),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3737⟩,⟨⟨(R u91 Z531 91),Z5563,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1581,Z6468,Z1581,Z1581⟩,⟨(R Z2692 u20 20),Z7588,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z811,(R Z5747 u117 117),Z811,Z811⟩,⟨Z1790,(R Z6746 u116 116),Z1790,Z1790⟩,(R u121 Z2963 121),Z4579⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5083 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z6048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z7042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3527⟩,⟨⟨Z334,(R Z5267 u127 127),Z334,Z334⟩,⟨(R Z1340 u94 94),(R Z6294 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 Z2518 57),(R Z7276 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨Z609,Z5599,Z609,Z609⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6538,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2828,(R Z7721 u116 116),Z2828,Z2828⟩,Z4200⟩,⟨⟨(R Z885 u20 20),Z5786,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,Z6808,Z1822,Z1822⟩,(R u64 Z3089 64),Z4723⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5119 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),Z6108,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),(R Z7075 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3589⟩,⟨⟨(R u1 Z392 1),(R Z5351 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),Z6356,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2608 u116 116),(R Z7401 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3875⟩,⟨⟨Z649,(R Z5631 u127 127),Z649,Z649⟩,⟨(R u65 Z1704 65),(R Z6612 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2885,(R Z7803 u104 104),Z2885,Z2885⟩,Z4392⟩,⟨⟨(R Z940 u20 20),(R Z5836 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z6877 u104 104),Z1885,Z1885⟩,(R u64 (R u62 Z3279 62) 64),(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5018,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),Z5964,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6915 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3385⟩,⟨⟨Z288,(R (R (R Z5156 u20 20) u84 84) u127 127),Z288,Z288⟩,⟨(R Z1234 u84 84),(R Z6174 u80 80),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7166 u104 104),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3690⟩,⟨⟨Z483,Z5518,Z483,Z483⟩,⟨Z1490,Z6428,Z1490,Z1490⟩,⟨Z2667,(R (R Z7472 u80 80) u116 116),Z2667,Z2667⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5704 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,(R u121 Z2950 121),Z4495⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5062 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z6004,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6986,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3488⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6240,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z7240,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3775⟩,⟨⟨(R u12 Z547 12),(R Z5577 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1590 91),(R Z6488 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7592 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5752 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z6756,Z1797,Z1797⟩,(R u126 (R u121 Z2997 121) 126),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z6060,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z7055,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3534⟩,⟨⟨(R u7 Z338 7),(R Z5291 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),(R Z6308 u80 80),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2547 121),(R Z7292 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨Z623,(R Z5607 u127 127),Z623,Z623⟩,⟨Z1659,Z6548,Z1659,Z1659⟩,⟨Z2836,(R Z7743 u104 104),Z2836,Z2836⟩,Z4236⟩,⟨⟨Z899,(R Z5795 u127 127),Z899,Z899⟩,⟨Z1830,Z6841,Z1830,Z1830⟩,(R u126 (R u121 Z3156 121) 126),(R Z4731 u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5125 u20 20) u84 84),Z194,Z194⟩,⟨Z1197,Z6120,Z1197,Z1197⟩,⟨(R Z2187 u110 110),Z7086,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3610⟩,⟨⟨(R u65 Z421 65),(R Z5372 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1406 12),Z6368,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2613,(R Z7436 u80 80),Z2613,Z2613⟩,Z3918⟩,⟨⟨Z653,(R Z5647 u117 117),Z653,Z653⟩,⟨Z1724,(R Z6634 u104 104),Z1724,Z1724⟩,⟨Z2897,(R (R Z7825 u104 104) u116 116),Z2897,Z2897⟩,Z4428⟩,⟨⟨(R u91 Z961 91),(R Z5861 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1895,(R Z6886 u80 80),Z1895,Z1895⟩,Z3322,Z4968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29610 ok29610)
