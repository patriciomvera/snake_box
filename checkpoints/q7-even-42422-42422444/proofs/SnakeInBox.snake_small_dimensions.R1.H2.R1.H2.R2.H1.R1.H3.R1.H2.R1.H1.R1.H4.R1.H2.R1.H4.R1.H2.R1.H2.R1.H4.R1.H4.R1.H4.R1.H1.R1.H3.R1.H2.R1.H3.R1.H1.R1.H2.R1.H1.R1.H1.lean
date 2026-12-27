import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7969876226739257507860) (lf 155653)) (node (lf 55528894341157) (lf 8412580074508629049372) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8265123232001670463546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 134701180829732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 109960827576454) (lf 981886982677020730) (lf 972867685371740196) (lf 109960827576454)) (node (lf 96768634421388) (lf 954873077803057192) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 1008918475173527628) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 134702523088952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 14630469672) (lf 972885277557784644) (lf 1450129)) (node (lf 34638441930791) (lf 7896161321232462676012) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917878962176150) (lf 1053967665586847844) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3277077) (lf 675614716265152520) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 123158993305676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 7527109351664846848054) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 134700106858516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 666609716033650700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 12886040640) (lf 8191210135125922136086) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8412724189696705167388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 918839885153534016) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763978) (lf 1103483074916057126) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 112709673787525) (lf 981896878281670732) (lf 7969822193439333613606) (lf 112709673787525)) (node (lf 16040452263) (lf 116556688949288) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1008922872817385556) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 11543707692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1008900882987483180) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 1130494775062216712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522845) (lf 747672309632122888) (lf 3522845) (lf 3522845))) (node (node (lf 14832345237) (lf 126458199326806) (lf 14832345237) (lf 14832345237)) (node (lf 106115691389105) (lf 8633941017687197483062) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926440472734) (lf 1130493676490096662) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178833) (lf 738667310071709708) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 909811792090578970) (lf 2483134469)) (node (lf 31338833174565) (lf 981879282806915112) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 1035933475465379904) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 134702522892330) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 125353386246244) (lf 7010591507102250238000) (lf 385035)) (node (lf 864788446912544912) (lf 125352782102568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369477) (lf 8486511197877514797142) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162371) (lf 138003608223814) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136297) (lf 8043645206227906461748) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275482) (lf 1103500665089097736) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 7010591485112017682440) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 128658296356966) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1008906380142968886) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 137998776270870) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 7453313345080875483148) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 9329164328) (lf 6789194542823244169252) (lf 73735)) (node (lf 90068884478223274941366282) (lf 963870381587218472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 981894678385999944) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 138000521019440) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 116558702215196) (lf 7453367412465659838520) (lf 1433759)) (node (lf 31339638464533) (lf 7896044227642150830124) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 8634112174264247173210) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 6051162634893771505672) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 12483280954) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 954862085505450036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 1103483073171226636) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 972852292208869384) (lf 3522871) (lf 3522871))) (node (node (lf 123158188507280) (lf 7895981168451274506268) (lf 123158188507280) (lf 123158188507280)) (node (lf 112713432342661) (lf 864793391492759610) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789637) (lf 137999044706330) (lf 15369789637) (lf 15369789637)) (node (lf 3424615) (lf 6789149498030877360148) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 909808493958610964) (lf 286731)) (node (lf 88255274414894044026257412) (lf 900805695434719260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 134701180911652) (lf 15504023753) (lf 15504023753))) (node (node (lf 352267) (lf 102263642112058) (lf 909818389160345638) (lf 352267)) (node (lf 4228259887) (lf 109959619084328) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1035940072937799756) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1103503966845255736) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 983080) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 954857687056285740) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568553951382) (lf 126452293894246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 6125057697579801018376) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 13691240524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 8412553067204515938358) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664121374) (lf 1103483073708097556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 7231799293808627335180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 15033524320) (lf 7969876227838769135638) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1026906485403975708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 954868682575216704) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 1026937272333533268) (lf 882796791127900198) (lf 95118293049477)) (node (lf 35737416605737) (lf 117656200593448) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586579) (lf 1026937271729553492) (lf 6107586579) (lf 6107586579)) (node (lf 16779215068) (lf 138001863278660) (lf 16779215068) (lf 16779215068))) (node (node (lf 10182981046450943836164) (lf 109963242962996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1035922480751755308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1103483072902791176) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211559) (lf 8781397851398063046664) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 900819989488533558) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338137) (lf 1103478675795738646) (lf 6510338137) (lf 6510338137)) (node (lf 3342673) (lf 747674506776330252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 85769960259595) (lf 8191210137324945391642) (lf 4630814725)) (node (lf 31338833174537) (lf 94566053412904) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 105561572966464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 16844898346) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 125353654730852) (lf 7969849220534656024624) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 128650914381864) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1026938371241181270) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023593) (lf 864790092957876276) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610379350171) (lf 1130534357481406472) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522861) (lf 828737103596027912) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 15704506474) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1035927977907241014) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 76971183226892) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 94566053412875) (lf 7969786163542802956324) (lf 1122439)) (node (lf 26941055131685) (lf 100064014286888) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960038027460) (lf 1035937873511891016) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056419) (lf 138000521101360) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 128653330300956) (lf 101160439038008) (lf 1187857)) (node (lf 1387137825643986964) (lf 7822284272944942678060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 119855224127578) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 630578719320277000) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 128655746220096) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451504287898) (lf 981883682867068980) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101304989) (lf 137998105100300) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 8191327221019652587528) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 7527082315773431414812) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 900822188109135930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 1103473179177041956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3441003) (lf 7453277320681902964756) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 7010456384819777716246) (lf 548899)) (node (lf 99517413499013) (lf 8412670146501176623132) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 8634112156672061128762) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 1103503965503078436) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 105561169854475) (lf 7453277330577507614758) (lf 1663115)) (node (lf 7449468971) (lf 1053954470104891432) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292552) (lf 8265105231896812109908) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986667575) (lf 1130511271360757822) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8412679162496524402732) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 1130484879457419272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 738665110377365512) (lf 3195163) (lf 3195163))) (node (node (lf 156132597514252) (lf 125358553464916) (lf 156132597514252) (lf 156132597514252)) (node (lf 864796144299327662) (lf 837769594705231926) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195727) (lf 1103489670777962516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 693631311247785996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 1138808) (lf 738675004102967322) (lf 1597603)) (node (lf 127005875298467) (lf 1053928083168247836) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 981890279936835648) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1130514568285077542) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6346382602072256233604) (lf 117656200593419) (lf 972868784883286054) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 119855223881768) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916691) (lf 1053958869493825620) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 1103512763743715396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647496) (lf 1103489669972656136) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326247) (lf 6789194527430081380360) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 954863185017077814) (lf 5570617411) (lf 5570617411)) (node (lf 15101321437) (lf 1103486372377247766) (lf 15101321437) (lf 15101321437)) (node (lf 3473749) (lf 8781397853597086302220) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 94567328481320) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 31339370061833) (lf 963869282075574312) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 954873080219074632) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 138003608223786) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 128652189614186) (lf 972874282441424944) (lf 1433745)) (node (lf 12148170899) (lf 810742498980167724) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1053959969005453398) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 138003205521488) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 112162668904506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630964) (lf 900818889976905780) (lf 12416630964) (lf 12416630964)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 855758700689211400) (lf 3309873) (lf 3309873))) (node (node (lf 12953297041) (lf 819740897712603164) (lf 12953297041) (lf 12953297041)) (node (lf 97926681079912863791333380) (lf 100064014827574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 137999044395034) (lf 15772442819) (lf 15772442819)) (node (lf 3375461) (lf 6493992585651732906004) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740061023700435124228) (lf 98965375615028) (lf 828752496758816804) (lf 9740061023700435124228)) (node (lf 1351106279510458404) (lf 1008908577555300392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 12080021544) (lf 8191327247407931654200) (lf 3288473609)) (node (lf 99517816152213) (lf 864785694508711980) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 8634112177562782056544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 6789068426640514777096) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957988797898440714) (lf 116561655005256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956091) (lf 1026919679140855860) (lf 69823350956091) (lf 69823350956091)) (node (lf 8265136760400524181660) (lf 1130522263121756172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211583) (lf 6124985642184786214924) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 7084369465202851627036) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8486421110491804434490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65427854647335) (lf 1103478676735262756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162479) (lf 7231952420594004721684) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 7969741119849947774998) (lf 1204357)) (node (lf 810742502000967812) (lf 963856090620674076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 102263038083130) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 134701314818086) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 918844284475113544) (lf 7231952430489609371686) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 8412697198885266473044) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 135805122822326) (lf 134702925742142) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12013723795) (lf 119858310889516) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 981879284820557868) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130488177992351752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 747672307753074696) (lf 3375389) (lf 3375389))) (node (node (lf 10537361549) (lf 14228111444) (lf 10537361549) (lf 10537361549)) (node (lf 860289795624386718) (lf 8043645207327418089526) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 1130525562193559572) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440973) (lf 738667307521572876) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 85771235426332) (lf 6789149501329412243482) (lf 1409359877)) (node (lf 1035927981061849222) (lf 900814488306286632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 1008911878103760960) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040943847) (lf 1130525563401519142) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980775231620) (lf 119856096591962) (lf 855785088431357994) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 123153758814248) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8634058128869695373398) (lf 14698569923) (lf 14698569923)) (node (lf 1040449) (lf 16844980294) (lf 1040449) (lf 1040449))) (node (node (lf 117110136283269) (lf 102266795671606) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 819754096684089396) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909905947) (lf 1103492968507588616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 792708306576998408) (lf 3195179) (lf 3195179))) (node (node (lf 1302679) (lf 126459138850916) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 134700241305622) (lf 1859683) (lf 1859683)) (node (lf 3227993) (lf 7010555458514021908492) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 119856096297000) (lf 855774093314965540) (lf 11074183301)) (node (lf 58826892337187) (lf 98964502642728) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388872717) (lf 963880279473832008) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1103486374122078256) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 100066027552796) (lf 855785088968278072) (lf 1695883)) (node (lf 12550824099) (lf 8264961094718503436332) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1008926171352268890) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 1130534362850115672) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 123157785346106) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576115755) (lf 918833288083767348) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224362949183415074970) (lf 134699569987596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424565) (lf 882780299124572168) (lf 3424565) (lf 3424565))) (node (node (lf 105563720745104) (lf 6641602571436743295004) (lf 105563720745104) (lf 105563720745104)) (node (lf 125907840311491) (lf 8412580091001303466042) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542276) (lf 1130507970409906202) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506533) (lf 7453223277486374420500) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79174032212100) (lf 1026920779927552054) (lf 8191237164420267802660) (lf 79174032212100)) (node (lf 96768634421388) (lf 1053947873035026472) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449747535) (lf 963882478899740748) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 134702523007032) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 13422362664) (lf 972881979022819390) (lf 1187981)) (node (lf 9002839869819446395028) (lf 900814491930394668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1053965466563592288) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 7969660047360073564168) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 13422755912) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1053941276905127988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 1103466581033435156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 819740902141902876) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 954865384040333370) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 1103486373316771876) (lf 15504007335) (lf 15504007335)) (node (lf 3342703) (lf 8781478922788425629716) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 8191237155624174780436) (lf 286725)) (node (lf 55528894275589) (lf 864776898415689756) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821732469624815622) (lf 8486484160886587736122) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 137999715713060) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960827576452) (lf 1035930177937129530) (lf 8191327236412815376420) (lf 109960827576452)) (node (lf 1433647) (lf 1026930672914726952) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1026932873280389196) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 138001057972280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 15033172008) (lf 118753162035270) (lf 1204243)) (node (lf 34638441930775) (lf 8043735273822407524396) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 125352782266468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7969669054559328321544) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 125358016593996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 7822257256844736544822) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451407) (lf 137998641741844) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 7969660049559096819724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 13422911560) (lf 882787995034877974) (lf 1335431)) (node (lf 1026919682631049348) (lf 1008892086491807772) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490495625) (lf 918839885556187200) (lf 13490495625) (lf 13490495625)) (node (lf 137454927306978) (lf 1130504672680280102) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 95118293082253) (lf 112158239719435) (lf 8191183122324250886182) (lf 95118293082253)) (node (lf 16040583343) (lf 1026938369496236072) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 1008922873220038740) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 134703328313412) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 11543756844) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1026915281094344748) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987498056) (lf 137997836435464) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195173) (lf 7453232278088559411208) (lf 3195173) (lf 3195173))) (node (node (lf 14832345229) (lf 14362280022) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 864791192066850870) (lf 12953575609) (lf 12953575609)) (node (lf 1004422578034032798) (lf 1103473178237517846) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211601) (lf 7969732107153134878732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1026906486007955484) (lf 7969786158045244817434) (lf 4630618117)) (node (lf 22542605918217) (lf 1008900880973791272) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 1035933475868033088) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 138001057775658) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 125352379449355) (lf 7453313364872084783152) (lf 385055)) (node (lf 1466419) (lf 1053968763756265512) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1008923972329013334) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 134706147213382) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 8265006135112823734324) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224209946) (lf 1130522262853320712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440941) (lf 7231952413996934955016) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 15436021862) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150531) (lf 1008906380545622070) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 1103503964563554326) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 828739302619283468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 7010555471708161441828) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1008906378532012072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1008916275747618888) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1103492971191943216) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 117658213859356) (lf 882806687403638840) (lf 1695903)) (node (lf 1387139475112869924) (lf 8043618180232095678508) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834291348) (lf 1035947769519194202) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 630578717441228808) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 8412679166894570913844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 1130507969470382092) (lf 14832853149) (lf 14832853149)) (node (lf 3178809) (lf 999873890375745544) (lf 3178809) (lf 3178809))) (node (node (lf 123158188490896) (lf 8412490002516081475612) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377215173) (lf 7822320309438543102010) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789605) (lf 1130522264061280282) (lf 15369789605) (lf 15369789605)) (node (lf 3539303) (lf 792714901499232276) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 972858889278717972) (lf 548875)) (node (lf 99517413499043) (lf 918820093944234012) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1008908579568877626) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892553) (lf 137999715794980) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 102263037575179) (lf 972868784883056678) (lf 614411)) (node (lf 7449485359) (lf 954875276826345512) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1053954471044661324) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 1130525564609478712) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422773267) (lf 1032232) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 954857687458938924) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 128651317149802) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 738665108498317320) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 8486340043499488362550) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 1130504671472320532) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293511) (lf 7453160222693544607756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 15301959780) (lf 82468741365782) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 8634112140179386712092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 963875881427320896) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 134701315047462) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479093893) (lf 116557293224020) (lf 882796791798988838) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 1008926169741606952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 1035944470581657684) (lf 14430150867) (lf 14430150867)) (node (lf 8523735135) (lf 1130522266879852612) (lf 8523735135) (lf 8523735135))) (node (node (lf 10182981059645083369476) (lf 112162266251316) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 1053936878858616876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 1130504670667014152) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 792708304429465608) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 128657491050586) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 918834387595395126) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 1130500273559961622) (lf 6510338129) (lf 6510338129)) (node (lf 3375445) (lf 6789149493632830849036) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 85770967695388) (lf 8191327230915257237530) (lf 9463472261)) (node (lf 31339370061861) (lf 94566456066088) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478226456714) (lf 918844283200045128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 138002265882666) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 126452293746699) (lf 882802289357127728) (lf 1187979)) (node (lf 12282405043) (lf 128651317035048) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 1035945570093285462) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 1103512764146368586) (lf 3252619) (lf 3252619))) (node (node (lf 10256777031044682629126) (lf 12214796342) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308769138242404392) (lf 7822320306140008218676) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178801) (lf 7969822176946659196936) (lf 3178801) (lf 3178801))) (node (node (lf 12953313437) (lf 1032312) (lf 12953313437) (lf 12953313437)) (node (lf 55531042086981) (lf 1035927978309894198) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 1103472078994309146) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 972854491232124940) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 94567329153068) (lf 8191147092427720228900) (lf 1237127)) (node (lf 26941055131661) (lf 864793387331960872) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960038027404) (lf 1035937873914544200) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056403) (lf 1103500667773452336) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 10469965852) (lf 909828285167910968) (lf 1140957193)) (node (lf 1387139475112755220) (lf 8043645201829859950636) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 8634103170363527299168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 630578719991365640) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 12885884992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 981883683269722164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 5534689831825006821388) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 8412526031313100505116) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 900822188511789114) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 792714903646765076) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8191048005539336503318) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 954848890963263516) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1035930177333149754) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 1130525563267301412) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 105562445381696) (lf 7969786164642314584102) (lf 1155085)) (node (lf 4228243495) (lf 112158239719464) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 8412679184486756958292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 134702925660222) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 8634040091381441675308) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1103464381204840456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 738665111048454152) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 126458065109076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299327646) (lf 7527136373262611120182) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195679) (lf 137998641971220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244363) (lf 6493947545257412608012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 1106046) (lf 6493992588950267789338) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 85770363666460) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 981890280339488832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 134701315129382) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 1026940571136852058) (lf 8191327237512327004198) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1026943867054456872) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 116556689244244) (lf 14698602707) (lf 14698602707)) (node (lf 14093884494345342271550) (lf 1130534361507938372) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99516339626117) (lf 128654940913716) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 7527091336166825705524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 1130511267736879112) (lf 123159866687688) (lf 123159866687688)) (node (lf 3408169) (lf 7231916385199915925512) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 128657893703776) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 8486466144289054965814) (lf 6644359235) (lf 6644359235)) (node (lf 15101321433) (lf 1130507970141470742) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 792710503452721164) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 100064886702120) (lf 747687702794911780) (lf 10000375941)) (node (lf 10920724719606218145828) (lf 1008905279020367912) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535388921925) (lf 954873080621727816) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 138004682096682) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 8456699915) (lf 972874282441506864) (lf 1695889)) (node (lf 12550856883) (lf 810742499382820908) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 117656200872022) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 134705073340496) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886417590) (lf 7822338320538517733428) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675210) (lf 1103472078054785036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326257) (lf 855758701360300040) (lf 3326257) (lf 3326257))) (node (node (lf 15100780689) (lf 1026906483658653724) (lf 15100780689) (lf 15100780689)) (node (lf 112713432342723) (lf 7822284280641524072506) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442787) (lf 1130500273828397082) (lf 15772442787) (lf 15772442787)) (node (lf 3391845) (lf 6789140490831622602772) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 98965107228724) (lf 7969822192339821985828) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 1053944574500093992) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 954875279242330188) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1103486374658949176) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 12214255656) (lf 8781623057767711047736) (lf 5435957257)) (node (lf 101716973625493) (lf 864785694911365164) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1035951067651424352) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 7231790284410349322248) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 117661166649416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1026919679543509044) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 666609713483513868) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 918836587021303866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 1130500274499485732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244399) (lf 828743700665794580) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 909809593067323414) (lf 1335429)) (node (lf 1026919682631049378) (lf 8634058096983858167836) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 900825486644019264) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 137999849701414) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 981894679258415176) (lf 828753595599355942) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632368042000) (lf 981901275053113428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8120901689) (lf 138001460625470) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 981879285223211052) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1103472077786349576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 6494001586253917896712) (lf 3440925) (lf 3440925))) (node (node (lf 14832345243) (lf 119861129461846) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1130534358286712852) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457357) (lf 6789140486433576091660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 819740903416971292) (lf 792718200034115610) (lf 2483101701)) (node (lf 1035927981531652230) (lf 918828887084204072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 8634103152771341254720) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 1130534359494672422) (lf 16040943823) (lf 16040943823))) (node (node (lf 139275) (lf 1053965467436007520) (lf 972878680487821354) (lf 139275)) (node (lf 12953460909) (lf 1035953265466703912) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 981902374564741206) (lf 14698569875) (lf 14698569875)) (node (lf 991329) (lf 134704670638150) (lf 991329) (lf 991329))) (node (node (lf 810733704834072708) (lf 105565330604086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 837768495193604148) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 1130514566271811592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7969786148149640167432) (lf 3244331) (lf 3244331))) (node (node (lf 1564831) (lf 128658162139236) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 981884782781349942) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 137998776188950) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 7969786150348663422988) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 125353654517800) (lf 909817289648717860) (lf 13221666949)) (node (lf 58827831877675) (lf 837769590141796392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 963880279876485192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 1130507971886301232) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 102265050841116) (lf 7969849224932702535736) (lf 1302663)) (node (lf 12550824083) (lf 819749698234925100) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1008926171754922074) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 1103512765488545886) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 125356808634426) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 918833288486420532) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 137998104870924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473717) (lf 7969876220142187741192) (lf 3473717) (lf 3473717))) (node (node (lf 123155906789520) (lf 6715389547731715719196) (lf 123155906789520) (lf 123155906789520)) (node (lf 125908377182403) (lf 8486367067296275890234) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 1130511268944838682) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 738671708118220820) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 100063611633675) (lf 8781532974780047196196) (lf 900799099506311300)) (node (lf 11812577444) (lf 105561169854504) (lf 11812577444) (lf 11812577444)) (node (lf 5302214727) (lf 981896877006602316) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 138001057890360) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 13690830888) (lf 972881979022901310) (lf 11879456909)) (node (lf 1098977826827436180) (lf 8043699245025388494892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631447) (lf 123153759010912) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 5682272789415183171592) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 13422805064) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 1053941277307781172) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690001951) (lf 1130488178797658132) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 819740902544556060) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 8043744288718243676218) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 1130507971080994852) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 882786895523250196) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 81369229738004) (lf 548869)) (node (lf 88253503491431971867082756) (lf 864776898818342940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 8634058113476532584506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1103492970386636836) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 1053944576715079738) (lf 792724797103882278) (lf 106507)) (node (lf 3288719403) (lf 1053952271081603112) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1026932873683042380) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1103500668310323256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 15301640232) (lf 999917870841004102) (lf 1543675923)) (node (lf 31339772698647) (lf 8265096202707324796972) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 1053968764695822438) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 693629112224530440) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539944263818) (lf 128656551526476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 7896044233139708969014) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451359) (lf 1103478675661520916) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211591) (lf 8191020978444014092300) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 14228217940) (lf 7453367393773962166294) (lf 1597575)) (node (lf 1368103) (lf 1008892086894460956) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 8412670166292385923136) (lf 14564270217) (lf 14564270217)) (node (lf 137454927306954) (lf 1103486373450989606) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 112710479126669) (lf 112159515148364) (lf 8781478932684030279718) (lf 112710479126669)) (node (lf 1450033) (lf 1053959967663112232) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 138001863196740) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1026915281496997932) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 1103478674856214536) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227941) (lf 747672310303211528) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 14362329174) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 864791192469504054) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 8191093036038052151308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 1026906486276390940) (lf 7969822186842263846938) (lf 2483200005)) (node (lf 31339370061863) (lf 1026915279751708712) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314768067) (lf 1053947873974894656) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958065) (lf 138001460477994) (lf 1958065) (lf 1958065))) (node (node (lf 647199) (lf 125353386295396) (lf 7969822198936891752496) (lf 647199)) (node (lf 3691421747) (lf 126451891093544) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 1008923972731666518) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 138004682096710) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248516) (lf 119858981978166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023605) (lf 8633941016587685855284) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 1103503963624030216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 828737102924939272) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 15436071014) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1026920778652483638) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 1130525562327777302) (lf 15772459235) (lf 15772459235)) (node (lf 3490139) (lf 8191183108030599725068) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 954857688062918700) (lf 792723699068698660) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1026920777309929512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 1008916276150272072) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 119857237147676) (lf 7969876246530466807864) (lf 1695919)) (node (lf 1387139475112869908) (lf 8633913990591875072044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 1053962167626055770) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 6493884492663606050824) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 112163071557696) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451705688242) (lf 963869284357554228) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101305045) (lf 1103489670241091596) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 972852292208951304) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 774704905868115996) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 8043681238323460374586) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 1130525562596212762) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 909808493555695636) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 6051225692985136201750) (lf 286739)) (node (lf 125905692565667) (lf 918820094346887196) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1026922977675739194) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 1103500666968145956) (lf 1876169) (lf 1876169))) (node (node (lf 1155211) (lf 102263910547514) (lf 6789194543922755797030) (lf 1155211)) (node (lf 3154468903) (lf 1008918473160097832) (lf 3154468903) (lf 3154468903)) (node (lf 130856783569098) (lf 1053954471447314508) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986798679) (lf 1130534360702631992) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 98967589650476) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 8043744281021662281772) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 6493992579054663139336) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 119860995244116) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 8633913996089433210934) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658223678075989245982) (lf 1103486372243030036) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 675616915288408076) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 15704612970) (lf 909809593470238742) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1035913684658733084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 963875881829974080) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 137999849930790) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552835717) (lf 116556286296075) (lf 7969876236634862157862) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 1053962166686400552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 1035944470984310868) (lf 14698586323) (lf 14698586323)) (node (lf 8523735103) (lf 1103503967650562116) (lf 8523735103) (lf 8523735103))) (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1053936879261270060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 1103486371437723656) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260711) (lf 828737101985300488) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 14630715482) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 918834387998048310) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1103483073842315286) (lf 6510288977) (lf 6510288977)) (node (lf 3391829) (lf 7231871351402665394188) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 85771236130844) (lf 747687700915863588) (lf 10000343173)) (node (lf 26940786647049) (lf 918833285130780712) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 8265096218100487585864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 16844980266) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 128650914381835) (lf 7969876242132420296752) (lf 1187975)) (node (lf 12550840499) (lf 8456699944) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785989) (lf 1035945570495938646) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 1130534361910591562) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044238822162438) (lf 12214845494) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 1130484879725854732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 8781478916191355863048) (lf 3211569) (lf 3211569))) (node (node (lf 15100797085) (lf 774704900767809564) (lf 15100797085) (lf 15100797085)) (node (lf 55531042021381) (lf 1053942376416755766) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 8191264172823892541452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 7010591500505180471332) (lf 1368199)) (node (lf 24741897609229) (lf 963872580610506792) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 1053952272424058952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 1103503966308384816) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 10470015004) (lf 8191264197013148352568) (lf 3288473613)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470535) (lf 1026943868396666976) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326221) (lf 7969624018563054534664) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 12885934144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1008905280631341108) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 134699570298892) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 5682263784414951669772) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 810733702887145500) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 7822338323837052616762) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 134701180600356) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506539) (lf 7969786154746709934100) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 738672805079711766) (lf 1106053)) (node (lf 125905692565637) (lf 954848891365916700) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 1053944575440011322) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1103512761596231716) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 105562176995392) (lf 8781442903887011250214) (lf 42334217805837)) (node (lf 7449468967) (lf 112158642372648) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 963886876543598676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 138001460543550) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 963864886311043116) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1130485978969063432) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 7969732104954111623176) (lf 3277083) (lf 3277083))) (node (node (lf 156132597465100) (lf 128657088397396) (lf 156132597465100) (lf 156132597465100)) (node (lf 864796144299262110) (lf 7822284278442500816950) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162959) (lf 1130514567077117972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260747) (lf 7453178237092054122508) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 1032203) (lf 6789140494130157486106) (lf 1089541)) (node (lf 819750800901554310) (lf 837764092583575592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 8634085138372831739968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538449985582) (lf 137999850012710) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7527046280383705464964) (lf 1053962168901124186) (lf 828759092217905194) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 1053965465221333032) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 1040505) (lf 138002265882694) (lf 1040505) (lf 1040505))) (node (node (lf 117108525670533) (lf 12080578612) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 123159866671304) (lf 134699301781512) (lf 123159866671304) (lf 123159866671304)) (node (lf 3457321) (lf 792708305905909768) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 15033368672) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 963870383869182006) (lf 13624713411) (lf 13624713411)) (node (lf 15101305049) (lf 1103489670912180246) (lf 15101305049) (lf 15101305049)) (node (lf 3539285) (lf 909804095509184524) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 109960491499560) (lf 7969741127546529169444) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 1053941275965161512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535388921869) (lf 8043744296414825070664) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 1103483075587145776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 9329164408) (lf 8191327243009885143088) (lf 1302667)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 8412724223781565628506) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 138003608223824) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (node (lf 12886417588) (lf 7896125296833490157620) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956933029675162) (lf 1130493675819008012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375413) (lf 7969849198544423469064) (lf 3375413) (lf 3375413))) (node (node (lf 15101075613) (lf 85769960357916) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853827) (lf 7896071256936496496698) (lf 117111478853827) (lf 117111478853827)) (node (lf 8634112179769926238370) (lf 1103483074110750746) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424613) (lf 7231862348601457147924) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 98964502642699) (lf 7231979450987862016036) (lf 79791760605864921497911300)) (node (lf 1351106279510409228) (lf 102262634922024) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 954875279644983372) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 1130507972423172152) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 12482723880) (lf 7969876249829001691198) (lf 5436219409)) (node (lf 1098979476296319140) (lf 7822320301741961707564) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653084887) (lf 1035951068054077536) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 666607516339306504) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 119860189937736) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 1035926878395613236) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1130534357749841932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 6493920523659648335884) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 7527091322972686172188) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8412670162993851039802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 1103483074781839396) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 7969822183543728963604) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 1138728) (lf 7969822184643240591382) (lf 1597573)) (node (lf 1026915284114751620) (lf 981870488727535644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 900825487046672448) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 1103478676869480486) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136196747268) (lf 1053952273296474184) (lf 7453313359374526644262) (lf 81000834017453136196747268)) (node (lf 16040468655) (lf 1053958868151468072) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 981901275455766612) (lf 1728595) (lf 1728595)) (node (lf 1693419988264353848) (lf 1130522266477199422) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 1130493675550572552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 6789149491433807593480) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356228145) (lf 8412580088802280210486) (lf 35738356228145) (lf 35738356228145)) (node (lf 1008928926708973726) (lf 1130488178931875862) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490125) (lf 7010501415318493364236) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 900805696709787676) (lf 828746997589950490) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 954857684640038952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1026926276210622528) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943791) (lf 134701985955882) (lf 16040943791) (lf 16040943791))) (node (node (lf 139271) (lf 123154631426144) (lf 909831583300042794) (lf 139271)) (node (lf 11879686289) (lf 1053967664244621352) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 981902374967394390) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991297) (lf 138003205521478) (lf 991297) (lf 991297))) (node (node (lf 954848892909928580) (lf 109963377180726) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 7527136372163099492404) (lf 35737953558569) (lf 35737953558569)) (node (lf 50033349713947) (lf 134699301863432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 8191147077034557440008) (lf 3260715) (lf 3260715))) (node (node (lf 1826975) (lf 15301804132) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 8486511180285328752694) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 7010591487311040937996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 8053391371) (lf 972867685371428900) (lf 13221798021)) (node (lf 58827831894059) (lf 864791188308672552) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 8265123239698251857992) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1103489672657010736) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 109961632350236) (lf 8191210153817619808312) (lf 1433735)) (node (lf 1482805) (lf 819749698637578284) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1026940569861783642) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 1130534363252768862) (lf 3260681) (lf 3260681))) (node (node (lf 963870386419851398) (lf 128655343566906) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371814629418) (lf 8265096207105371308084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 1103478675124649996) (lf 15101305051) (lf 15101305051)) (node (lf 3506485) (lf 8191237149027105013768) (lf 3506485) (lf 3506485))) (node (node (lf 123158188507292) (lf 6862963500321660567580) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747322053) (lf 8633941019886220738618) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 137999044624410) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 7969732111551181389844) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 900822189384204346) (lf 90165322760228) (lf 900799099506311300)) (node (lf 11812577420) (lf 105561572507688) (lf 11812577420) (lf 11812577420)) (node (lf 6375989323) (lf 8412724216084984234060) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 1103492971728814136) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 14227767336) (lf 107757508804676) (lf 1187977)) (node (lf 1098979476296204436) (lf 918828890037256236) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068439) (lf 1035953266674679908) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 7231799291609604079624) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 117661435084876) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608588390430) (lf 98964503199796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 1103472078591655956) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178821) (lf 666609715362562060) (lf 3178821) (lf 3178821))) (node (node (lf 55528357437477) (lf 837755301054070812) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 963872582892437562) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911015) (lf 1103489671851704356) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 7453367392674450538516) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 972858889278636052) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8633977032190565351452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 981886981804605498) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 1130514568150859812) (lf 1892581) (lf 1892581))) (node (node (lf 221195) (lf 102262634921995) (lf 828753594659717158) (lf 221195)) (node (lf 3288719399) (lf 109959216431144) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1035940072535146572) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130522266074546232) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 15704342568) (lf 8781650096957661364312) (lf 1812111379)) (node (lf 34638307680295) (lf 8412670155297269645356) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101206) (lf 1053968765098475622) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227927) (lf 7969687068957837836296) (lf 3227927) (lf 3227927))) (node (node (lf 8043618171440365453450) (lf 13691191372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372719) (lf 8043618185729653817398) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 1130500273425743892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 15033171979) (lf 882787995705966614) (lf 1204363)) (node (lf 56628540153895) (lf 1026906485001322524) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746287240) (lf 954868682172563520) (lf 118760746287240) (lf 118760746287240)) (node (lf 137454725906634) (lf 1130507971215212582) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 112711552868493) (lf 112159515197516) (lf 7969849215037097885734) (lf 112711552868493)) (node (lf 26941189365801) (lf 117655797940264) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586627) (lf 1026937271326900308) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 134703328395332) (lf 2007261) (lf 2007261))) (node (node (lf 10182836931262867980292) (lf 105565196386356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322647) (lf 8634112148975479734316) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764553) (lf 1130500272620437512) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 7969741112153366380552) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 123159932829786) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526449) (lf 900819989085880374) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 137998775959574) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293521) (lf 8781388846397831544844) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 1053928084040663068) (lf 8191183115727181119514) (lf 4630683653)) (node (lf 26940786663433) (lf 1053936877918584872) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1053947874377547840) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1949872) (lf 138001863180330) (lf 1949872) (lf 1949872))) (node (node (lf 647215) (lf 125352782102539) (lf 8781478938181588418608) (lf 647215)) (node (lf 3959857203) (lf 126452293746728) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1026938370838528086) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 138002265931850) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 864790092555223092) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350219) (lf 1130525561388253192) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506477) (lf 7453313342881852227592) (lf 3506477) (lf 3506477))) (node (node (lf 14966579351) (lf 15704457322) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1026920779055136822) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1103512760656707606) (lf 15369789635) (lf 15369789635)) (node (lf 3539291) (lf 882782497476739084) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 94567060668460) (lf 792723699739787300) (lf 581639)) (node (lf 1417261) (lf 100063611633704) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1026930674257133640) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 134701986218032) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 125354795368476) (lf 8191237175415384080440) (lf 7600842271574581133446)) (node (lf 11363446580124630417428) (lf 837764097147093036) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775721031) (lf 1053962168028708954) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 7231754255613330292744) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 125357211287616) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705688218) (lf 963869284760207412) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3391803) (lf 999873890375827464) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 774704906270769180) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8486403096093294919738) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1130534358689366042) (lf 15369543845) (lf 15369543845)) (node (lf 3391851) (lf 972858889278406676) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 693636808805924886) (lf 548883)) (node (lf 125906229436579) (lf 8265096193911231774748) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 1026922978078392378) (lf 40136939708425) (lf 40136939708425)) (node (lf 15436906696) (lf 1130522264732368932) (lf 15436906696) (lf 15436906696))) (node (node (lf 1269899) (lf 1053947875249963072) (lf 792724798580326438) (lf 1269899)) (node (lf 4228243499) (lf 1026932871938015272) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 112158642733132) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 1103489673596534846) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8265105209906579554348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 1103463281693196296) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 6789140484234552836104) (lf 3162395) (lf 3162395))) (node (node (lf 156132597514260) (lf 123159530176596) (lf 156132597514260) (lf 156132597514260)) (node (lf 7084410014100092207262) (lf 837769594302578742) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195735) (lf 1130507970007253012) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 6051225687487578062860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 1106040) (lf 8191327228716233981974) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1053928082765594652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 8634058116775067467840) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1103492970520854566) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552966797) (lf 116557293273172) (lf 91264834388006) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 119854821228584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1053958869091172436) (lf 14295916739) (lf 14295916739)) (node (lf 8523604031) (lf 1130525565414785092) (lf 8523604031) (lf 8523604031))) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 94566456688684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 1130507969201946632) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309863) (lf 972852292208640008) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 14630764634) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 954863184614424630) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212121) (lf 1130504671606538262) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424597) (lf 7969741114352389636108) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 94560953106439) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 31338833158153) (lf 954862082686615592) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 8634031099575349706824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 138003205521450) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 128651317035019) (lf 96762392526896) (lf 1302673)) (node (lf 12148170915) (lf 7896017206044386557996) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 1053959968602800214) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293443) (lf 134704670638160) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965446) (lf 105565599039546) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565532897460) (lf 900818889574252596) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610245066907) (lf 1130485979237498892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7231979435594699227144) (lf 3244337) (lf 3244337))) (node (node (lf 15101075615) (lf 810733698323644444) (lf 15101075615) (lf 15101075615)) (node (lf 97926090784102505085681668) (lf 1053942376819408950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 6051225691885624573972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 98964099989515) (lf 7231952429390097743908) (lf 1122313)) (node (lf 26941055082509) (lf 981886979388424232) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960037978252) (lf 109959619477576) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 11543085096) (lf 972878680488017976) (lf 5435957261)) (node (lf 101716973740181) (lf 8633941012189639344172) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317907527) (lf 1026943868799320160) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 6051198663690790535176) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 112163608428616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 1008905281033994292) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 137998105182220) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 6051198665889813790732) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 810733703289798684) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 8043699252721969889338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 137999715483684) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539307) (lf 7010591491709087449108) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 6789149499130388987926) (lf 1138821)) (node (lf 125906229436549) (lf 963856090218020892) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 1053944575842664506) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 105561572507659) (lf 7010591501604692099110) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 963886874261880872) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 963886876946251860) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 1130514569895690302) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 963864886713696300) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 1103466580228128776) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 8191093033839028895752) (lf 3293467) (lf 3293467))) (node (node (lf 10537361557) (lf 14228062292) (lf 10537361557) (lf 10537361557)) (node (lf 864796144030826654) (lf 7896071254737473241142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 137998642053140) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342667) (lf 6125057699778824273932) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 1138814) (lf 747682203357724698) (lf 872488965)) (node (lf 1035923583015338118) (lf 864785690750451752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1008911877701107776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 1103503965637296166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980976582794) (lf 119854821228555) (lf 972874282441244714) (lf 7527046286980976582794)) (node (lf 12953460911) (lf 123153356161064) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 8486484176279750525014) (lf 14430134419) (lf 14430134419)) (node (lf 1040481) (lf 16442327110) (lf 1040481) (lf 1040481))) (node (node (lf 117110136348821) (lf 12080627764) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 8264961099116549947444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 137997836664840) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7453277314084833198088) (lf 3162411) (lf 3162411))) (node (node (lf 1302683) (lf 15033417824) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 963870384271835190) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095064) (lf 1130511268676403222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178841) (lf 972854491231895564) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 116553870016523) (lf 792723697592254500) (lf 13221601413)) (node (lf 58827026571307) (lf 98964099989544) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 8265105225299742343240) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130504673351368752) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 94568469331996) (lf 7231979461982978293816) (lf 1433739)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8486511200076538052698) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 138004682096720) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 119859250413626) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 8486421107193269551156) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1130494775330652172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 882780298453483528) (lf 3391797) (lf 3391797))) (node (node (lf 15101075601) (lf 85770363011100) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289283) (lf 8043645209526441345082) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 1130504671874973722) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 738671707447132180) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205152083120300038) (lf 864791188308672523) (lf 882795692287361060) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 102263037575208) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 963882478497087564) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 1103489673193881656) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 12885426216) (lf 104458973921342) (lf 9731940489)) (node (lf 1098979476296319124) (lf 900814491527741484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110881943) (lf 1053965466160939104) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 666607517010395144) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 1035926878798266420) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1130485979774369812) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309887) (lf 6789068428839538032652) (lf 3309887) (lf 3309887))) (node (node (lf 1017911383462019235) (lf 8486322014807327686684) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412670172895966150788) (lf 954865383637680186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 1130504672546062372) (lf 16040911075) (lf 16040911075)) (node (lf 3309935) (lf 8191183112428646236180) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 12080734260) (lf 7969849206241004863510) (lf 1138823)) (node (lf 1026919682161262724) (lf 981870489130188828) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270277) (lf 8043699256020504772672) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962059) (lf 1130500274633703462) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 109960491892808) (lf 828753596270444582) (lf 95117487743109)) (node (lf 12819226791) (lf 116556286296104) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 1130525565012131902) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 128654404042796) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1008900882584829996) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 7231871349203642138632) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 125358687682646) (lf 10537312397) (lf 10537312397)) (node (lf 4362592305) (lf 8486367065097252634678) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926708908190) (lf 1103472078725873686) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539277) (lf 7453223273088327909388) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 918820095219302428) (lf 855768595756826650) (lf 1409392645)) (node (lf 26940786663461) (lf 963864884028997672) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 1026926276613275712) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911055) (lf 138000520839210) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 123153758814219) (lf 999917870841004074) (lf 253969)) (node (lf 12953460881) (lf 125352379449384) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (node (lf 794689) (lf 134705073340486) (lf 794689) (lf 794689))) (node (node (lf 954862087519248530) (lf 112162400469046) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023607) (lf 7822284277342989189172) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275530) (lf 137997836746760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 8781442887394336833544) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 15301853284) (lf 10671579287) (lf 10671579287)) (node (lf 1017928978064244931) (lf 8634085132875273601078) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778806339) (lf 134700241387542) (lf 6778806339) (lf 6778806339)) (node (lf 3391835) (lf 7231952416195958210572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 8456044555) (lf 1071946878649974820) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 918834384642424872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920055308) (lf 981894677983346760) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007219) (lf 134701986136112) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 112160655638556) (lf 882806686732550200) (lf 1695879)) (node (lf 29140480991253) (lf 7527109346167288709164) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1026940570264436826) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 5460866824533992112136) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 12483231802) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629402) (lf 954862085102796852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 1130500272888872972) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 74772159971336) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880251736208) (lf 7527046286976412385308) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907840344261) (lf 864793391090106426) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848296484) (lf 1130514567479771162) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408231) (lf 8191093040436098662420) (lf 3408231) (lf 3408231)))) (node (node (node (lf 109960357789828) (lf 981886982408585274) (lf 972867685371658276) (lf 109960357789828)) (node (lf 11611177100) (lf 918844280247222312) (lf 11611177100) (lf 11611177100)) (node (lf 7449731147) (lf 1008918474770874444) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 1130514569493037112) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 14362001448) (lf 972885277557702724) (lf 11879456905)) (node (lf 1499191) (lf 918828890439909420) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101266) (lf 1053967665184194660) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227925) (lf 675614715594063880) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 119860458373196) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 7084387493895012302902) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 1103473178103300116) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205))) (node (node (lf 55528894308389) (lf 7527136358968959959068) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 963872583295090746) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 1130511269615927332) (lf 16577781927) (lf 16577781927)) (node (lf 3391859) (lf 882786896194338836) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p40215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabc90ac6d10ea1484e6d782511a2948469078de503663672907c1ab035e3712906c0050801482e14591af00c6019c6dd52098c2a36f2903c08701123742902c0f501e234fa8fbc08d033e46a23b1c7630e07204438151f5853e1a8c1cc831523ee012c8fa520380da01e2900c07123ff03248d5d1ab0dad47f62788150a3f70a7c0368315046947e63fa8714a3ef0a7c03686a307320c5407c807923eb47cc6f98df704a234728f9d1f31a4e093c72b51f3849a092c69551f184022af26ffcdff1a3a103c70151218d460e8418a839082e305c48f08e7082e344840b882a504f547b614380650d4603248d786f307361b2c1c8872b05fe08a2890c1bb224147a611a82ff029147760d58148a34b0a7c1975121a34a0bfc8ee817104ee39c48f48d4901e20184729828522421a8c8f6839503b20a7c0cf8e3b1b36091c8d980390e4e1b0c36b8070a3db47748f78de7234a0bfc0b882771ce247a46a480f100c2394c1428089011a4484133839b070e0e8c74691d704a247b407386c308e21c9c8d791b3035638ec1918dc8a3df06648ec51ed84a203c403086d70e960aac1cd81d9033e47b28d2d1dd02e209dc73891e91a9203c40308e53050a099c3518391234a0e641cd83a3053e3a3471d825103d60aac3a5874f0d861b2c39386db04520c146e48157021e47b66cd91eb807201c28f4d1dd00aa01a48908078a3cb204439351dd82e2476e8f0827ca32b204c388512182e21a8c06780d1072a0ae4363c0f904f905c6729919523c239c41358d7501f2394c8f08e71232a09ac6ba808d04d2385c02a80b10332379c0c591951ca64784738826b1aea02341348e1700aa02c40cf8d9b016a0a140dd8089020e47740b88dc900c606ac8ed81490e0a1c1c36386cb0e221bcc0b680c9224246de76684731dad05c68ee91b7232a394c8f08e7104d635d404682691c2e015405880b508a20a140dd91d7011205c48908ecd0a763b7476b91e509ca13dc76c8ec508e60ebc208806707fe1e0c8f3c6c30f4212528f2c1bb0d461a842d1859901ca07541ca512188a21a842318ec51d663b5c0338475075a102c3668edd090e167c2d185a509ca44828f1c8110f051b3623a8067035e032437786f30d861b2c3d08787092615d41ff41719ce209ac6ba819f1b36041c14282691c2e015404481711d9a118c7628eb31dae019c23a840b0d9a3b740d7816d0192463e388879590261bc2366c6a1090e167c2d9918f12e905c6738826b1aea067c6cd810708a20224350869f1dae11cc8f187950d9a1c540b8825b1355478e04486a30d4210d412d8956a3bb47748f0c1bb0d460a6c8efc3a50729477673880f51dad476e0dd91b71d1a1a8c17f830507320a7c71d51bfa37e1bda8ecc6a30d4206160478184a3af19b4330806b00da0cbc8d251b7a36e03748ea51b7a36e475635181bb07460e528e7c1eb239d474e07b8078a39307048c551b78d4647248db51d1821e055a8e7c065048e052411491cd8e121fd439651cb829201c438188110dad472618a8e3b232a394c351869f01a20a6c738826904d6385c6ba805500f2352412388f504b6241a8e3c8130df947160278078a38720643fe5141812245028e0c70b03d646fe11491bd8da21cba8ddc04b00f11f9e40a87e6a3730c5c0ab51b18e5e032436886f684471a8c35091b08437086c00d8222a36f0e8c1c851b5811e46c28d9c1eb045146c608b8188a35f0aac8d6c0c90e9646ae40886eea353014c05851a789023b128d2c6a301b603741cc51a39492468635a8a4aa33f1a8c067919d81a20e628cdc06d053e46660f68234a32f01b414f81ed046d465649091938d6a248a57cc6b515f1464600e80310431463e213918d81fa01e28c5c6a30d420e4e047818887230e4c0708390a3131a8c34f82a30c86461e07183948ec319e41ee856b09b51b5636a8760a2fb45f43b241f583e607d433a518582ca063a8c1c8090eaf20543ab51818cf60b2c17b517fa28600ca8bec8190ea945ee25084c6a2f315843544801900219523dec71b0f5f202c3d747198f7a206438c51778f8a1f3c3b651758f5645ce40c87bca2e3150432a87c1101620021b3c6a306cd1d664058758a2df0afc15b80e6a2db12942a0516b8ad60f9c23444a9894212a41e780130efa20443605169893e13128b3c019005e0fc20f7c1ef06d1459603480ff00f145862b29160a2c701a4212807ea2c307740ed81bb0751457e178811302754576087813aa2b704ec016821ea2b30ab48abc72710221d2a1b4c6a306d1455606780d30b3d454e069915181c6076a8a7c06901fa01ea8a6c78922971fd43845149859a0bd28a3c1bd0b3d451606c80df0065450e0f781f10ce94506243844ea27f0bcc09d513d81fa06e40ec513b8916039a89cc115097944de2b3846a8b3706f42cd513588e6125a899c0fd226306e40ed512f81fa44b60348078a25703f4034842100f544a6087813c83c7159c23741dd83c6033c0ee51278d3e1a8c60b512580d2448e211807ca2430ffc88fc493223b1e0c40887a08a0f141c3328500a23734ec29d8d468b3b06f40ed85b10d5116662ce80e30b31446610b820f0065445e335865d222b15bc35447d3902a1f4a889c66b0cba44462b386a8a21f10ac2a248179032205a886c11f0305442e25784b1006544262ba84a50a7d) (ReplayFast.packedGroup 6 0xe9c7118303127137ae0db8dcf010e06a406780d500c203c490b826704d609a46ab925d1bd544fe02c913ea6170d6c1bc5309a50a1d3a8ffd1ff00ed4c1e0f58e44a60b13942d28598a6070a3c1428e5aa6030a5c7294e079d2e0c0c73f4dff81c60354030806f0d421a7c703844f1c060eac1da84f11bfe0ffa97fc40f08014bf62f58236a5f71ac431b52f981c6038434f92f78bfa190a8e5c06124621f2c3978229001a000c8e5523180c21b7c3859230a34f12148d3521da43a08b297ac6a10d462eec1b88b86a5e703241be86f50fea1dd2939ce4501c6038406a86a50d421a7c95b86451d42185474b844b24e6113a978c0c90dde20443a582b0a5df0e6c976c26705814bae2408dbaa443396c1858daaa2371a8c14d911a8e27488438952e9a24e2f723cac01301921e54362473f8f961cfa973c1eb25ce0de41be835b0d6219146f352e78d3e1dcc3bb88050f961cac37b822f019217ac24291a7053a190a970d2e11bcd4b9640887a109314b8e3c383fea5c30d6c72952db835a021c96d52df821e46e296ec7790f194b6e1bc816b0eee1f2c38b5183a30648ba92ad25501914b6637880c8a31f0d6c064918f02d5049e37e8126a5af38fc1ad8e5aa3f707b48fd52d580b207b410c52d380c203ac04b807325a34a1437352cf82120522966c35b04bd4b2e2ba8ceea58f1a8c96352c980da4662963c1c1258b0a6c1ca52c38112097a960c6b513911d9e40a87668e7b1fd439e52bf8c0e087a95ec069009a463295dc7a90ef21bb2375c73f0f961baa95cc0f31bc14ade07d827705814ad604680fb04ee4972959d1e11ba525a64e486b912d148661b89218a5631964336834d05ed1b3e3e586cea55f37143588dc8a55b0a6411a47358ff61cd2741ce831a1546ae06491ab00e5466614c919892bb1a8c34f895ca55706ec8f086590cda48ac8e491ef05ee00b400c827d04314a9e1518646a3eb4a9c34f91f4a55317f411d47bf902a1efa953c69f13914a9635f8cf8a5471ae44e452a18dee032294fcdd9044636ca94ecd9d245635da6d7cdaf0446375a3d6c8150f5949d616382e4a48b0b1c1af512787361a7c3519275248a449a94dc0652366374293ac69f24ea0dbc1bb8c46a4eb1a7c5e78371174149161b98b8ca45f0b1c17151f58d6a271a8ebc6b516f1446e0e083989d071aec67c4223837e088a6aac08f0d421a8c6aa4df7811e1a8435180370072358c6c78d55822206740c34b1985920ddc1af485181f247da37ec6fd10261b622c1cdd10c2a377a03fc72d24ea0a8c58c858310a2388c11f82471bee01fc6954851848a092c1288deb1a4201fe027807e909f446c68c45838376198433682a30d460e6493a8b19065e088c9039299072a0e6c8eb86a10d3e292c51a8a4110a2213c6aa864301ce17ac07481d103ae49144e6859f0b0605946f24d5588e212242458585235e03d476a8ec70a7637822c2c1670b0a379258cc6a3054606ec1cc927523ae1a7c19185fd0c8608dc238848b005a07b48e492072422468c351839906460a941ca839b245e47d40318b190496390c741828501ea485a58ccdef1aaa382c14280ef242d2c5658c858116294a6614282871c3548de245859ea3fb018c7288e49246e06cc8fe5297890238b294ac6a3038a0c5c1cc522b822247228d4c0cf01aa46a203fc0690d3e01e403f80d30c16190a8dcc06b038a46e28f6c69f2456190a8acc2a3050e019434f81eb23da11c432185eb22b2490a943c2f3043149d639682a323a9486616392748e5b0a943234631a432019437a872d019218c4117527f84c249be06487950e711cde4088736a2c74a1c9378d5a8d97013c8b146c380ca0a2c06486f30d961cac37786c30e961a8c93f91b2a52707ac2f7822ea5230324947d21d23654a36402872aa51705246d3528981e203b4686528784de09ac6f75285900a1b6a941c065048e47aa940c6151c6149fe17f839107360ac293ec4791c6949ee03180c9243e054293cc6a109ca13c42d18e38a4ef03d4064527585c645f41af476590321d92939c3b508dd49c60718398a4531ce491482aca4df09a46aa526d8d4619b433081bb23aa0cbc1cc526b9c6217bc75a526990261b92933d1ad0559499617f91b2a4c7373c2f78ddca4c31ad460a525f8bb6470e32a91c30fa1339e3558ce6a4bb0154058525b90261ce290ed21d0e5549660329242a4af38c469d924301e2456292ac6ef10221b8a929c05701694946352804b009a069a906c47f09063ad2369c78d01921b4c37c46d18e4e1cbc36186d10dae1e2c906524f8de60322926c0c90dde1bcc36186cb0dae1e1c906d20d00e9492e4028786a48b071411186a3072a0e641cd82ff05621d2c36186ef0e4e03241169244a4931cbc3e5878aa48f01940338e2ca48b059c6e7524383d608aa920c19f03b148fe1d784f1080d48f603291b31c7d48ee30a83af0a7610da111c08f0445482e044826b01da482a91cc063243548de08181092392374291ac1092435471607e91c4a467018c078825101921bbc37986c30d961b5c383923180e200040a4522f9b5e01b4909824b01fa47146d0522d8d961c1c0a4522b88e2485a914c8130e99489e0268078a44b018c0a45223809a453a90dd21b019148864028706a43f1c1c90ec8050de5486e37a9219a296052290bc0c90dee)) (q (ReplayFast.packedGroup 6 0x33c0d48815036e481c93f931f24e64c0403080c9265606e40de934125de1bcc40287870de2204c39c836d01c6035435286a10d3e4cfc6179337262a4ce46ff82672352359c99a846a9bff06dc903825f04c607a470b8e130c2a37fa617c0db01c2205493f836d03724cfc067809304fe30bc0e782c0985f036c070881524fe49cc1b681b7240e4c7c0d4930103724cfc049827f019e06f49a092ef0cd619842848c2f081210542098ed11d52135c2964c2f836e2054903931f03520184939930101921bd43fa87750de620143c3927f019e038406d81dd26620e6c2f5837b080a160461753418cd6198428486a31ca6369c9798e50a67f19b43309199065a0e9c1798354a6574c7c9398815036e038c07080db01aa1a8434f932b089e4c8c1da8ddaa67b135c29a533b88a2124a98acda71a9e36848d481e926294ce607180cf01aa1a8434f844b016635ac29d8d72a66f20549399301263e49fc0db92070352033c07080db00b6014c6ad92ef1acd4cd61da844ea66717ac998c23b05820bfc1cd8378a5df018406486f50fea1dd437988050f0e1bc44098739081e0eb420085eb046e08ec0f282ff04be4bbc1bc532f803608da6cccdc51b3235cc084818d02d54cb62788dbca65706dc994d1f50b06379a993c615086d4c960d481b9037a369c72884f10d6214ec2c65301851e4c02991c6f3100a1e1c1d5803100c2103c97e8400a6430bfc11a531fa4e6120c23a8ed6985f01843508405080213941d78599185d4c762278e4aa63306f40dd8e9ea6234a143d2530d80c213c40a5914d08094c1e30a86ad182d4bfe147835b001e00440b9842f04c94be60188234a5e713c43588bfea49b01849264c2f81c6035403086a10d3e3b242278ec107560ed461752eb89e249ea8dbd20d236d4b9e74f81c71b654ae637780c8a4ff191c939d2f91029488698182891c8920560dc8814a417191473751c1a40e37440f589f0a36312046ee4deb8c8a374a6dbc4130931339e6738295052e389a673ce3b05263a82617d2ff1d5d2ee613382ac974b1a847228e4b0d6214ec6714a5b8bde4bfa43bc5ef1c69205640a88771b4d27c68d8822a90ef20540de8dc525d6369443b81b71b3a021c0d480e301c2018434f828d13e2372432185eb14b608ac39787cb0dee03240798dc094b7091c3228daa93e320546d2828d037a371497581b71b3a1a8434f89f11b7a14ec30a8ce693e321dc0db8d9d010e06a407180d500c21a8434f844b089e36ec228802f003a0eac1da85ef1b6e00f420784010f061e143c38811102620143be86c50de60f3c00980c9097e041c0758d771a9e067c09e487783d6369a40ac66d0cc2051c6f5927f102a0db4185833310ee27c452d8c2f01d606f41858293035201845d292cf238239425d2c10906160a4c07180e100c21a7c986835b177208b411485eb03ce190c71f8def1ca6356c35892b503962e925dcc1a90d421cbc39587cb100a1c2c3b9815106fa15e42c09297039e2ee2617c30b10ee0a4c0d491ca94b737ac93f88150616051c336866106da0ccc43b89f1185e06f43518e5106b6296a617c06105260c2c43b80f1185e27c404381b703524c3497086b1090a4bca617c0e301c21a7c32185eb17374c3c11649f1852606dc0d4931125361c9c3958811100a1d2c3b9837d0d62379c3228dd301e20ac243bc30b052606dc0d480e300c2092412389f12622375c6e983a7257221dc9738dd093e3091c124830b037a27c498c8e8b074e39ba4f8d30d06b638fc72183a7252e2e940b2857713e207345cd48159bd6051c0db80e1037a4c749908dd9010e20541248247048639d472d83a724e520560db93211bb237ac983814701c206f498e927f00c24c7c1828e75241620547508645244203c49914815836e376498380610d421a7c14a932504561cbc3e5878b102a3a5c29d8c2f24bb1854722520b836e376404393070352033c06a806103960e9c91080f1050e4c8c7508485235e099c722920b04d2358c92e8dfaa6470a1c07180e10d3e190c2f5822b261f455c158527f828e06dc070930f037a49fc9368dd8a4ff021c987839b1bd6051c070931d2646091c121926d24e706a406780e100c24c1c72d8dfb05824adc322927304ce39146b18ea1051a03ac242927ea64703840a3930f263a37ac9909323260e021c0d480e301c2018434f8e9b01e611dc06486f3100a1cac11585eb0c863a84992c5ef1d29205607180d50d421a7c2278e95075613c424084068fff20543ff8654a63f4c1c0d4806126464c7c1145323851a3912990c14701c249b298fc72f0f961c2c967531da4da3a7a987cdeb028e19b4330836d06664c3a98dc37114b54c6604382930352033c0708061048e090c7378e1305824adc32282671ca235cc76e8ed503d60d6c075847924de097a98bc1eb06b64c56133825ea627169424c5311837a3792987c30b261a0dc44a6530d8d4624e26f5c147036e038433686610d4619ac6e7926d037a0ccc7138e391bd638b428484f11c360d6c5c2837317fd4bd635086a325ea0dbc1b98c069bd737ac70d52978d421a8c5cc8c3306ee2f5a6f5c1bd1c7203840a3926d1c4e06dc6e786a10cc21a8c335835b1bd62f845eb85810a122f526f5c1b71b9e03840a3926d1c4e0d6c14781bd1c724a5c336866106661a8c0e58deb1c3e) (q (ReplayFast.packedGroup 6 0x473c225844f08a20eac1da92731c6a39a475c8ea9048e03c4240803d081e30be61780c8a4e706bc043806101e611dc97980c91d4a1bbc20c91e6a39f01847638e651c6203cc23b82471c07032437788110e961b361cf82b082d3205435286a10d3e380c0b480910d9946fe2078ea882d31a7c701864302d249cc29d81af010e3a5c8df91a90212478440a86a307320bfc73285fd050a473c7184e0382d249cc29d81af010e2054351847109123ad474b91bf1d8e0e648d480f305fe0424278927b050a380a939c53b102a1a8434f86a324e6190c72580910896113c2288e4d1c8a392401283ab072a45bc9798e3f0bfa4a62939c4891c95380e8f08e6482d3205435286a10d3e05a404884890d9b112c2278025264505a60b4828f1c0614ec0d7801f010e018434f91a91d8e0424079847701921bbc37886f31022204c40287a10e221ce43c3816b24e63b1c23b80f301b2037c0698eb508261d44366825e82d314ec350869f1c9605a40488489004a113a701c06b003e205435286a10d3e05a414793250a7606bc04380610d3e3b1c079847701921bbc3798811100a1e843c38e0324e7190c2f58eb5246311dc0798061082612642ba84049c07021c29d8ec701e606bc030847701921bcc40287870de2204c39c87110dde20443d0806b102a03640698eb508261d4412f86cd02d6040c00783ff140f13940ac475180c2079400881eb08024bf471846cd83161a9413386cd016202dc02b84688d9b3b1c23b86a50d4611ac6b5809517e615dc2494169a4e6392200fc1672522007c0b482a3263e3a7a0b4cdc5102a1a8c98f8e9f07320e5417f839b23c247547378e8b1ca203c4128828524621f2c3a882b0814b0094073401f803e021c350869f26320244244844b089e11441d580a505060a8c74d86cd1d29029634f931901221a84244844b0d4a113c1da846f07560074012803108a2007c948816902ce205432180e70bd6029c07d80a50c0e182c10e930d1c06281c7058e9b263a39a2701ce951c06398498ec26900fd4c367248e4d1b4e1204209930ca633007c29d929102ce021c40a86a323523a5c76382a3073211dc17f91e123aa399473f8e4b260f0a14919401f8a761a8434f835b260e007c01280df26394a460b388150d4601ac98c931f1d3e0a8c94a8399064638e47458249102a0a8c351839905fe018435286a10d3e3b540799291264a3b22948ced5010e11cc728828d25214c7e1ad8e50a63301ac983931f1d2a0a8c40a853b02ce021c35286a10d3e4c648df932581221224225844f2647039c1da80f908dd46fe7638477237d4c6603593070a764c6298fc1670a7601ac98384812632021c350869f237e0244244844b089e11441d5931f05060a8c9798e9aa63f1a7c04381670a7612048df80910d42122422586a5089e0ed4237806b102a4c52503c16508264bcc12e8a06a37f205403086a31d2e3b1c151929501e60e6473f82ff064638c414681eb049246fc064531980d6205435286a10d3e392c04884890896113c72283b5054611bc98ac0f901cd4c1e1ad8e4906b649ce29d88150d4a1a8434f8e4b01221224225844f08a20eac1da846f24e64be672692f3810e1b3607984130d9949ce141828901ce03ec71f4c2f8de64a1403a4815836e20540798de1185e20540798eb89c273b742788dc89b4319ac33085090d4239146d38e511ca613c43588cbc985f49cc33581bd0cc206e428481bb102a03cc7268dc11d360d6c76b8ed50d464bca40ac1b7185e377461781b7240e06a40308815037206ec0de8e131b42032437888130e2236ec7248e9502124b9e1ad8172a55f11e475c5199800a01ca37cc6f90191205661781b7102a481c0d480e301c2036c06a8061037606f474a8e131b42032437a87f50eea49cc8cc527f8d620dfc17f823b0bd618da91dc35b0d3e1a8c98351a99b8a14ec6de51999c920d6c350869f1d8a3b0429d86b11d6a0dfc22782ff25f1384e724828f1d2937fe9808dfe9b433b0423b8eb89b331ac43518960985f06dc90381a900c249cc98f8c2f1bce37449958291019130be6d08c2f24e61a84330869f0cd606ec0de93191c8a3a846cc8db30a1213c474b86150a7632e26ffce4505223a826d0cc2f263e49cc0db9207035201840a381c525ce3914750829101921bc440987911b3248ec74b4d99836e2054903931f0352018461792731d42391414880c901c6038406d80d50d421a7c6b3c44f26460ed47484d4f89e2052a617d31f24e649fc0db8815240e06a406d806106da4c0406486f10de61bd440988050fea1c4439c87870f924cac0dc81bd0b1a30bc6b3816b26820034083810904be35dc133933f10a236841368d4e9acf06f40dc81b701c6035403086a10d3e4b841ad93251c9a369c7288e4b082613c422783ab07fd163690386a10d461634603817302124aba2c6d2e106b6369c72886b109e21632617c18b036e2054903931f03520184939930101924cac0de81b90dea1fd43ba86f3100a1e1c37888130e721c4493f80db02ca4d046178d671c2636648cc826704be37fc0f48da0a333038c06780d50d4a1a8434f80b1016e007402b844f08d1366633586610a121a8c6cc8d7525e6353a709d301256a46646cc8d7505fe1ac41bf4d678cd6198428486a3012606346cc8d9b25e635da617c0db01c2) (ReplayFast.packedGroup 6 0x4be604886a10d3e0eac99548839dba0a447608483102a018433486610d4638e430281eb0bde08bc441840505fe0c2c272815d1b8948d61bd8e50a3533b042098ed4873f0dec1cf91a781e63b5237bce391dba19a4330869f0d463b04361c6050b0b17bc608439f803e0dec76e8ec908fe021c0b0881500c21a8c1cf8e9f1ca20a4430a85851c720a7c1cc82ff0646484491a91a88b0b007c1bd8edd1ca2021c0b0869f0d464784737824715961b0c2c28a72873f007c1bd8edd247639421bdc01f073e4be41bd86f7234e03cc9918e9aa34f007c323801f234e021c0d792f9073e0dec37b8ea10522018406486f3100a1c1c3c386ef10221e8440a86a305324bf474d839905fe0c8c9678dc0a5fb22246ccc09100c23662918c41301220184350869f246149fe8f08e9aa4e7032437788110f421bcc402878701223666350869f0826126424a857508a20ffc1d5844c8def06bc043835b25fa1bdc0798d991dad1bde14786f6a4634bcc20283ab0aea3abe99d844c8def469c03080c90dee1f2c3fb86f50fea1dd4036927f234e018406486f50fea1dd437988050f0e1bbc40887a100da3b1476b933706fe0bfc52d85eb0475296e03080c90de620143c386ef10221e84918437ba5f20e7c00f837b1d5e296c07880f31d360a6c7344a5b803e0e7c97c837b1d5e0244350869f01ca113c1da83ab0506469c0d7808700c2032437988050f0e296c14d864694b7007c75080611d2a389c52d8e909d5f0244350869f01ca113c1da83ab0896114414186610cd218148d381af010e0184351835b1d5e03240798eb91dae1ac443b8c129d5f0a0c33086690c0a06bc35186f50fea1dd475786b106fe304c9398a77044e38d2757c6f50fea1dd437988050f0e19843348605234e018471d8ec51d664cfc207858107fd0dee1bd8eaf263303c40798e9b23c239a2757c01f0c8e007c8d38087035e4be41bd8ea10522018406486f3100a1cac3c386ef10221e841cf931926823aba99cc5ef26713abe04381af052201840648eaf26714d0699b8888a6334c6475c4eaf9d5e222299cd1e11c4d3abe37b87cb0fee0a4475753198522205403086a31c6a3a6c0f585ef07320bfc1174889a3c23a521bdc01f0cc20e7c334860525f206bc04386a306b60a3c9a086b118260dec079931886f71ac432391a700c2032437786f510221fd43d0877506fe0dec1cd86b10d461a7c35088890122205435293390896113c0739343876a03ec23753398d621a8c33086690c0a304c8d380d3267217bc9a18e34a6731a8c99c8e2ca687205420984990b4a07829a0d34101e63b5a9a0ce3b051e19843348605234e018406486ef0de61bd440888050fea1e843c387751d8a469c99f93371dad0296052844ea66f01842099336a67f1a8c609837f2673089c53b533781221a8434f85810aee0ffc24983ab08a2113297cc01f25f23914991d1e10c8d4c6671a85ef1d713a860b88ea0a5f30e7c04886a10d3e4c64072844f0756112c228828325f2392298cc39f003e4c8c98c8e49266b393420991a7010e06bc030930101921bdc3e587f70dde20443d08e530d6218dc2f5806d01221a8434f823700624cae226932588a21252991c0f31c994c6600f93191ca54c7e01b809aa6331ac400f91a7010e06bc1b68ce700c2032437b87cb0fee392470d8eaf8bde18da701ce031d990e7e00f853b1d9a469c0d780871d8e03cc1cf8e4b1d5e3a5c14f829b1c623994986c2470d853abe75792fd8532191a757c53b1d9a1ac41ad8e038cd21984351860524d6304a366ce311cca091c366439f8a763b1c079801f1d9a469c0d78087102a01843518e031c960a4406486f30dea20143fa87070e561dd41cf806d1d5e3a5c1cc82ff25f93abe76686a306b61ac444680e70202191a1cfc291102a1a8c718839f1d2e0e641ca82ff02d10e7e14881af0d460d6c358888d11120dec0738101073e3992701c01f091905a603091b30492091c73f83a11cc9007e350869f02d2007c04884890896113c760845107560ed4757803d081e3b54043806101e611d47018283053a0a841518e6f1c723a7c12381ad185d380e23a80f30d3e190c2f58495223a4bca00fc1691d92021c0308ed501e611cc00f8283053a0a841518e6f1c723a7c12381ad1c05007e0b48ed501e6205403086a3003e394498680c3035a483c74f8399072a478417f8323073639bc71c930f848e482a986c69f0c8617ac0b48ec9102a1a8c9878e9f07324c34760929188e601841d79290a61f1a7c32185eb08e603cc0438061051e032437886f31026201438887390f0e4bfc76092f380c24a462098400803f05a47648ed501e6205403086a301b2034c76092f31d3e0e641ca82ff0736394400f80c3241e4a541918e8b1c7247841248e6f24174c3c8d9401f882605a476480f3003e021c0309291050a482a948c47325214c3617f8ec908e603cc04380610f0e1e2440287f50de61c24064828d1c724bf619192cf23514bce0b48ec10826034c06c847301e6007c0438061035a3944147929181921bbc378881110261e8439c849508a210ac229845504c63abc6b9925384ce494a8e7c0f101d6357a0b4c16905460a0c07280d70a761a8434f91cf1d2a3a5c74d844b089e11441d592f2a39f05a4150829d0506039406b853b035e021c03086a10d3e)))) (q (q (ReplayFast.packedGroup 6 0x22242d184e504c6018434f86a31d360a8c1ca8643073617ac97e8e351cd2101c123878d8f1a0ac43bc8752a5fb0eac1d792f71d8d4be61518e9aa55f46a4350801f102a22242cf85a50b461394131864724c3104c23a806124c20a8c5f383ff07560ebc97b8e96a353098c8d4927ea37f0c8c1cc51a9a55e2054350801f1112167c4ae826323520184444801f0d4220542d184e50b3e16942098475237d498623a869f0c8617ac93052af84c64abc93f487789061a8440a85a309ca018443b83ab075e4bdc935875108094bde350869f25cb0244227487789061a8440a85a309ca018443b8406a55f098c3228ea126720184444801f0d4220542d184e50b3e169413186451d42104c241926197ce10128dfc3af226b0ffc5f3d2e50f05222600f848b0c8e098c444801f0916191c131927f003e122c3238263003e121c8d4913504c6007c2458ea117ce1a7c351861524c2305a89ac01f090e098c89a91a9a3c23a5a89ac471010e098c00f848b1d422f9c148806102ce032437988050f0e1bbc40887a108261a841d7934097cf007c245864704c64784722442d806e0ebc22a80990dce1b9440288130f0e1e8c8d4426384c603cc2168eb889370c2c30a8b8c885b007c13180eb01e635bc04680f11cd239341ad80e9102a01bc35086690cc21a7c351849b0b3e1b0c322842d1dae18142258e3508c616cc2f78eab084e2f9a361c06d0532039a24dc01f090e126a216c6451d8e3b5c30a842c8937098c079801f260a3b1c91d8e4c885b19a4330869f0d461b0c71a4263803e098c243842d226a126c75c91a78d3e11e497b8ec489370244350869f003e121c22783b51d4a20542cf85a50896114471692af0c8a398475c8247007a018420c80750db620143d2849aa26b10b400f8263090e469c34f848308ea3b5c97b86c181221a8434f8487089e0ed41d5802f004a19143604eab882a103c75546c1851e021c40a80611c6a39a475481eb048e00f420780750dae20443608727002646cc08482ff02ae3702216c6a1003e205413184870b3e16942d184e501221a7c22783b50756112c22891a7051e06b4043806101921bbc3798811100a1e843c3842d1d4a3ae4701c4190925257604886a10d3e113c1da802508960a6407380fb03c510b603091a9237e0ffa131c26325f23ad48d3826306b610b44ae4263a34e098c701923b1d69380e131801f0d9a3b147688e031d693b4634f92f69c071a8400f88150d9a167c2d291a7051e021c0d6806101921bc440987390dde20443d0835b1c5a07ac132842b226a3ae26dbc0610bd627c41238e60873f06b4043839e8d9b122c7624263a34e0a3c04381ad00c2032437788110f42007c40a86a104c648ec3668db68ea3104c76346cda34e0a3c04381ad00c2032437888130e72098c91d86cd00da18a437988050f0e0d6c0728ec708261d4412f82670c8e104c06980e500da021c0d6806101921bd43fa87750de620143c386f110261c4437788110f42380c99992f29c07021c007816b03164c4c8a946cd84c618a48d3828f010e06b403080c90de62014395835b0cd219843518605247638c4701926b03d627c4117824704920dcc7328e7f074e2f6a131c01f0d3e1b341318ecd09164bda131d1a7051e021c0d6806101921bcc40287870de2204c39c8711003e205435092ff04c6039415085a309ca4bf41ff46cda696469c1478087035a018406486ef10221d2c36691a7051e021c0d6806101921bcc40287870de2204c39c87110dde20443d0835b003e205435092ff26924c142d1859f09ca0ffc20a85b31da14d2e8d3828f010e06b403080c90dde20443d0801f102a1a849a5829904c63b342458db78b3e3b1c2d28db684c701b48d3828f010e06b403080c90de620143c386f110261ce438886ef10221e841ad801f102a1a8434f86a325fe4d1c209929123520ffc2f5845108561154272932f110a098c2d1826701a6122c05a8d74a6974d2c3228ecca697469c1478087035a018406486f3100a1e1c37888130e721c4437788110f420d6c00f92ff26924d1c14e8ed6a693205403086a1082646a41ff842b09ca09942d181eb091638ea9a3c81500c21a8434f93050b46139420385eb0c863b5a982c48b1dad46a603086a108260ffc9828492a34f007c8d4920d234d4abe9578ec4a41b392423a8e4ca34f1a8440a84870b3e1694048869f089e0ed41d5844b08a2392472391a7081e1e0c40887a1092639328d4d1a9241a46a414b81ad003e021c03080c90dde1bcc40888050f421e1c7258e49268b018435083af2689469e40a80610d42168c27291a6a68b3934209934187fe13949898598a67f0404073533b852e021c0d6806101921bcc40287871c96386c72485ef252239328d4c01f2352394a97ec4131dad46a634f848b23524bde15092f6a353191491a92fd23514cde123932b8616472a97ed2f91d6a11cc75c52f988f611d4763523585120a4c70f51a9835a021c03080c90de620143c38e490d42205424585a309ca018472583af234f0ffc2098e4c873f04241bdc30b24f5007e00f837b073e48d444193231d3d220e8d38087035a0d6c32391a91dba3b04241829100c2032437788110de620143c3872b110601b437a87f50eea1bc440987390f420a6476a92f925e617ac11b823b03ca0bfc132862b06fd) (q (ReplayFast.packedGroup 6 0x359e3ba839f003e021c40a80610d42104c6b386451bfe032437888130f223b647228ea11d3e39d42cf895d1d2d3b6637988050f0e1bc440987910e220e7c00f8087102a018435088830b46167c272895d07fe366c00792e69107007c0438edd1ca2220c73a8ec89acf1dd41cf829900da007c04380610d421a7c3228dff01921bc440987911d6639147508e751d2e02446b34eb38eea0e7c14c806d003e058440a86a10d460404073888111721ac49704775a3c21dd273ac3af264d30061ff800f075e05446de4a1b8d421a8c6038c010af22fea3bac77514362f960d68e9494371dd474a86451bfe021c03080c90dea1fd43e48775003e1a8434f86a31d8a3b64724835b180a185476084871d691dd6322801f010e0184350869f0d46104c3ba81ad243a391475084871d2e0ebc30a92ff180a1e4c0b18805085a286c36d8d63033e363c01c80728eeb19146ff801f010e01840648be50de2204c3c887751d3e3a842438e97075e4bfa3bac39f0c8a37fc043806101921bd43fa87750de620143c386f110261ce43888be501a60a64036801f1b660d6c0b9800f001a4bcc12f85eb04ce4cc26d9ce51090e366e37988050f0e1bbc40887a1268a392a5f2c4130c8a0e7c14c806d003e021c40a806101921bbc3798811100a1b5c3c38be51d42366c97e8e751b6617ac11b81ed1bf600ec12780749b67018406486f3100a1e1c37788110dae104c8cc92f29b3715cc35086610d3e19ac2848db309e232e4202862b19792f96043806101921bc440987110ae6123420980d301b20e7c14c806d003e1a8434f86a326460d6c60392ef17ca05bc0b986b11d66062c0818107076a366c226805b07ba04f2991c39f05324cd297ec29900da0c64956823b005a17ac0af84e508094be674a8e4907fa3b0290ec1ad035e3a7a444c01f0d421a8c754835b0af2301a43bc6f3100a1e1c37888130e224a4497988891d2d0e7e8f0839e8d5f48740644435851a46ca1cfc39f1d360e7c21a86451d72120c76b4435886a0e7c35781ad010e01843228ce701921bcc40287871dae21dc75c46af803e1a8433486610d3e122c24393051d7238d476386050bde338430a933a886b0e7c00f86a10d46191476a8ed70d62301c1ad8e4c87fb0d6c3578c06873f10d41cf8e2707fa205435092f90b46167c32284e50b4a3a542098be71d494be600f80870916121c74a8ea11d2e17bc1d7929125fe3af63c2858d90261e421cfc39f086b11d423c86451d890e7e1fe84350c8a339c35088150b4613943228087035a018406486f3100a1e1c75286f110261e4439c87110dde20443d0859f0b4a1a7c7168ec5073e36ec27b8ebd083a124c228858d1d6a3abe048844a8b1b007c043858d264e3922752c06108264be221ac1ad07fa007c04380610916121c67380c90de2204c3c884351c5a38c471d83af25f910d604381ad00c2032437888130f221ce4243801f1d5e104c3668eb51d4a10d430a8e489d5f021c0d6806101921bc440987910e721c44330848b0cd2181424380df003e3abc75a8ea50b1a10c2757c087035a018406486f3100a1e1c37888130e22007c40a86a10d463abc1ad81731806040c00781090bde0ffc5038dc89d5f4cec72943fd87fa3abc74a531988ee3b02757c3fd003e19147575317857a039a989c10103b54bfe9938e449db31ac42c4c5ab0b113abe35086a31d823b143588c0706b63922752c29301a60364043845108a611547528d6900ae392498b80b48b1b06b404392ff1c910ff600f808700c21a84334866108ea104c757864519ce18141fe8e9f1c4e3a840d785ef0192338c37786f3102220143d08787093215e497c43fd9d5e1914673841308ea007c0438161102a0184350869f035a032437886f30dea204c40287f50e221e1c3e492f909ca0ff4048844f004a00bc0ac858c87fb1bcc40287870de2204c3c886610cd2181423a801f010e0ff49798ed924d617bc97ed3271c353b6623a801f0cc219a430283fd0de2204c3c88413010e1a843518edd1d9a394c273843106b63b642298be5083e3aca1fec6a1075e0ff47648ecd0d62338a97cc3ff080a0eac1d792f724d63b32757c41308ea007c04380610d4219a43308eaf1d3e389c0d786451d42339c30285ef0192338c37786f3102220143d08787093215e42024eaf882611d4043881500c206b43228ce7091a032437788110f424bf4272931301be0364350869f02b24be401785a51d5d4c4e04381ad00c2032437a87f50f921bc44098711003e05842c652fd8de620143c386ef10221b5c20984750807018420152f981a6037c336866102ba07841d3832a9d53018437886f310262014388878707fe22260d6801f010e003c1d7817304c70d6c725401f84c64c644448ea91da2007a754cea9003f4c8c00f82631d294abe064921f02953aa600f86451d5239848d4c2871c593aa613188890c8a007c74a8b9b902a018434f86a305460e541cc864307360bfc2f58e611c5a091c5cd401f911246a400f878d9da2191a201c073000a0ffa00fd1a90c8e4abc8d486a111121a7c999931308f6007c20787510122113c1da8ea8803f22248d492af003e1a8440a85a309ca098c97c9333102a018434f86a30c8617ac74d8e351cd24bf41ca824708060e6c3c653339c6a0a1c7345313a55e46a400f86a1102a) (ReplayFast.packedGroup 6 0x1dd600f848b0da6122423880d9102a1a8435187751bbe3b247188223031236f4081830b25d510be00f8dd10446369c35086a3011e20540c481111b0600e48fa80610912122c7258e511c9210bc20984f100e6255e1ff887fa3c61b5a3bad1f508561b02369c1b1036a37141118de48d83022c209806107fb03248f386ee8217018404586d32521007e08580f101e639a48f0801e82c7389c75086a10cd2198434f86051d2a17bc670401f821603cc74d8e4d06b6007c086c6a10d46255a085c87f02c6042c08683fd1c9a1a7c23880c5003e021c35086a31cd23b4471a824722b229bc12d8aac87fb21fc1fe810b1d363ae408684711da2042c23d84811d8e1b0476a439fa5ea4a5a086c1630c8e04341cf810b102a1a8c151839907fa0a144ae82ff010e38d41918ed11b823ae43ba810903564baa4aec39f07fa0a1440a810d11131a8c440c2a307320bfc1ca839b0ea30184987410d821a21fa0b7c4e50b4504360858751010e01841cf8163021a488406486f110261ce43888e4d1d36042c00f80870d421a8c1ad888102e605bc00681070316097c133826b04d2365c6b78e0b1da2016406980b091074a0471d487f82c6191a3a8c1ad1d3504361fe839f0216007c35086a31c6a043474d43fd821639321cfc10b02c639a212ec6d700ed042e0b1810b08e2031c23a84791d8a469c5cd8e6108ea007c35086a31c5a3a5412383fd241905a61ad830b170d043612383fc8217058c323816902c6021c0b088150d46042c151839905fe39840868ed1062a0c8c2458e7b242236ec9838e48821b058c730810d23522e6a086c8150d460a8c1cc82ff010e01842458e2d1d82091c14381af01924a3c724410b82d2007c35086a302163b4424592f8821705a45f281691d2a05a412e862902c6007c04380610d421a7c351828901921bc44098711073e0d6c6028c0702e60034086810b0ea2300c2e086870be621de3ff87de8ea336dc716439f82d2392212ec1631cc105a60b1864702d2104c00f86a10d3e097415186430c16318435a8c5e84bb05a476888150d4209740d6921d0b46167c27285a524c109762098163010e018412e930301921bbc378881110261b5c388839f0ea20d6c713824700ed1d4600f808700c205cc0008072873f021c03081632606032437988050f0e1bc44098711003e205435086a325ae21fc0b98103001e04241ff8a071b5509760b1825d073e48d41438e26873f0974209808700c2032437988050e561bc440987110dde20443a586d7003e386c722824700ea0004001817304520dbc158425d82c638fa0b4c1630c8e05a407288150d46122c12e921d237e483a12ec489091605a4072841302c6007c40a80610d42198434f86a30cd60e7c1ca839907360bfc18a83230a121d4443b82850f2232e412e8bfa90ef104c0b1808700c2032437988050f0e1c1c600879110ee3a2c9198dc490ef359c99647919cde13c46d547519ca2392c6d383af23fa13c438692dd07fd0e7e244848b02d2034c07280df01b2104c0b1801f010e01843a8930301921bbc37888771022204c2f587a10e224cbc24c849508a20e7c7648e9f08aa0d6c6b9816f031602ca1cfc6f3100a1e1c209801f00c21a842d388891d3a3a5c1d7845307fe0e7c74847518912122c2098163003e021c03086a11c8a394471f8e4b05120ebc06486ef0de23aa4408881309ce1e843c88e4f0862114c24c8e47073f15e420f8c6082d3058c32380e502c6205403086a3091605a406181af243a38e473783950732091c1cd82ff241639420b4c48b01ca058c043881500c21a8c1cf839905fe05a471c8e6f048e0a1c064928f110505a60b1875102d24a641468e1e82d31d4440a80e50d460e7c1cc82ff072a0e6c244841302c6021c03080c90de620143c3872b12ba359c0b48e309acf021c03080c90de620143c386f110261e4437788110f42104c00f83af252210dc1ff85eb09ca47b412d84990b4a286a4aec81501ca1a8c1cc82ff00c2387c732923d075e09241ff8e5709e24a546d547518d46039440a839f072a0e6c0b180870ea1220e07286a3102a0e541cd875180c238fc70d8287048e4bc21cfc48b02c6007c35086a3073e38e47378e9f048e39441fec35b14dd0e7e20983fd073d10b63d085ab09310ff624480d301b2104c0b1808700c24c0c06486ef10221e8424c8495111211447138e971cb61154229824724ce358c9298e90873f034c0b1808700c238fc7228e1b0512091c06486ef10221b5c3a58075055a00dc01c82671ab647dc6c14163902a0e7c0b183fd1d720ff4238847b09021a8476a8ec712ba167a1fec4710d4211d423993190b3e257475a416382c60ff40d6927e87fb0ff40b18eb887fb47840b1839f0532007c043881500c21a8421686451bfe032437886f3102620143c887871d360ff476c88830b3e25746cd8751075e39d49a3442d82c6021c030842d0eea37fc0648e9b0de2204c3c881630eea007c0438db31106121c9828e751d8d1dd62458ed4885b058c74d83fd803e1a8435183fd1c9a058e1cf829900da007c04388150d421a8c3ba8d67035a4784080921d01ce023404888811d2a358c74b81630859359e8f08775073e359c7598ed11d2a007c40a86a10d3e1a8c760859f1d8a2574724835b180a466630a8eb49d67359c3228eb31d29))) (q (ReplayFast.packedGroup 6 0x1b5c36287070e56128c3608da524f2052a360c6a10d46023c40a81890222040c111806103d6004c01c8d871aee091c18591b289471a84351808f102a06240888e3f1b064a0c70d425d873e007c6ef8ed1075e11ec225801f1ba603c440a86a11b9e091c251859f04ba16cc6f1425d8d4220542d184e500c210541ff878310220972251c01f1b9e091c6e881eb08f6022c14480f123ea018435086a30da6032437786f3102220143a587a10e560ab415882291bc2096c1b98413092a10ac603439f8896007c40a80610d421a8c06c80df01ca11c4245895d0da6128c1118189005a040c0888583073e398475a8dbb1b26022c06486ef0de6204440286d70e0e4a0c0a493211c590e7e22586a301ca036435088150946062401680df073e16262fe82368b074c0c9108e3e873f1a8c06c86a1102a112c25181890222040c111801f09161b4c4ae847100c248d45cd808901921bbc40886d70b060e7c7328e31250636522c1c95d1c6a365c9418e68873f0ebc238844b246a007c24586d312ba018435180e501b21a8440a84a30312088c08181111736022406486f3100a1e1c3368661066619ac28491d923ea104c52d87750d820ffc2f592f5073e11543c891ed04b647bc0ea8a1b1ae5128e00f848b0da6257423880d301ca036440a80611ba6377c6f08ddd0512022c360810b08260324228845308aa17ac3778ddb1aa2204402b80b50f42099c24c91ed0b4a0e6c0f0444b803e47d440a80610d421a7c35186450896376494f8ea1011e06246fb802f0946022414886151d2e113c74a8471090e257474d8e9f082606cc8d544a39c8a112e32288150d4a1a8434f858309460a645038c050122112c22793430d85128e2c1801f102a1a8434f86a309461624048844f1bba00bc0c445898946191467391f511623b148cc82231c96369c0d886a10d46023c40a81890206088c8fa8061011611fc30a8e1b1b4e0c2c0a487090fea1bd406480eb23de356a251c64519ce160c00f881500c21a8434f85890b46139446580910896113c228802f07560ed48c58ddb1bce373c931803d081e120c20387830f0a1e2c40888130f961df4362872f07a20f3c00f91f50b7a01849038dd103d6490c949801304860c3418384a324bd232e2c186a1102a16242d1859f0c8a19843358c0504461b362d985048b13198432286690c0a339c2c1801f102a0184350869f0da61624048844f005e0eac1da918b1bb6379c6f29263081e120c358840111961e1c40286f312ba03222c4c6610c8a19a43028ce723ea19b433591b717f6338411183330a1216240448c010c2a49ac7648dbd0d621b32600c6a10d46023c40a81890206088c00f86d31b92384c71d830b24f603ac6004bfb8c8a46dc00f86d319ce160c8fa881500c21a8433686610d4603cc65c808f0446062419981030b122fec04480c90de620143c387071d4a300c2789208997303cc8db801f1bce373c6ef85ef0215281e35086a3140d301600f93288b07191400f858319721b4c60293011d72037c67082230d421a8c06c8815031200b40818cb908e24ab417f895d1daa370472684f11acf022493d4ce1803e3782602c5831972301475c4cb9a3ea4c142438ec70c2a3932602c6610c8a19a43028583003e19ac76b8de11c6a3b542f782230d62370428486cd89e233322c4c6610cd218147288be50b11160e23880df01b2191400f881500c21a8435180f30b061b343698c05260222c41118189005a040c7248dbb0112032495686f305fe48b2602c01f0b061b34369864519ce3012366d1f50d9a121c8cc8e48980b03cc23880d9102a018435086a31162088c0c481031c9238b46dd80890616486a601c0611b92301471d4b9b88e201847258e1b1b4e022c18580c9243e4a2a458c01f1bb9160e07280df01b219148fa88150d421a8c2c18223031200b408893010c6208dc2f588b1090e32e452dc41301e611c4030810b1c9636540448039235522c63228583044618c406f86a10d46036440a8189005a039411b92ad05fe17ac34f9301005e104c0798471003e0184369848d089a1144601848d003e1b4c35180d90d4220542c181892602040c11180f308e20184458808901921bbc3798811100a1e843c38707246205246e248b18b064c040798471003e1b4c33582230cc214247298e511b4e1ac427888b114b518c635180d90d4220540c48103044647d4336866106662e6c2438631197306c46e48dbd110718546d34631a60203cc23891f500c218c45f2808901921bcc4028707110601842f78dc9180b0c2c0a446318cc219a430280f308e201840858ecd1c62392c6de81eb011218c25cdc2230cda198419986a30d3e0364350881503124c04081802f082603cc238801f00c21b4c246844d08a22fec5cd8c039b4202241fe4c01a3de35d25fdc01f0da6198433486052602018476e8e511c72371404485ef03d618c6185863117952e6e98080f300c22e6c5f2808924e52f9672985ef1c352e6e33086690c0a4c0407980610b1202245cd45899ca6386c6d386b106162f2a2c1c0f308e2007c8fa80611bce0a5c9038583090e1b4c6f280c90d621bbc37986f5102220143fa87a10f0e1f246cc85889737032437786f3102220143d0878724612ab61498e1a940f023c0c48021267d257600f881501d603cc6b791ef1bc1) (q (ReplayFast.packedGroup 6 0x198432286690c0a0a9c994866d01820ccc351835b085e38c46de8ecd24d60c2c5c5442f854e1914994835b0cda19840608333021a10bc22580ff00d21a84330866b0b3e168c28285290101112e1ad842f0d421a8c23f844b170d11fe33086690c0a1a7c351847f1c76369430a8303224e388c1d38bdc88ff1a7c351830b1b7637243c185848897034c06f86a50d3e1a8c5c6842b170211ac234804b224510be00f869f0d46348468a849b1a9104361ad810d0a76112c76e42a78c8a19b433080c10666391470d8da70616394c33486611c9218145f286ad179505a633686610666007c35086a31a423454697884f02d103060608645265210bc03582a704bb097489e42a780d619b433082a6889f30440b28a2b24a201e2225c6150ded10be00f86690cc21a7c3518d211a5e34ec6a4835b0c2a18142c28d36854f0e9c1958127824e055a12ed251231905c60358159024f00648c640c1a40e191400f8d231c96394c23f8e1b00ca01ac06081710192049c72642579ca619a43308e490c0a2f945d24171803e348c729847f1c36019407f806b0de620143c38e49075e2f9420084070812139403d801902b1020e0288082824f03bc6ad80c78096474a060c0c1051e0a3471340c1955a391200fc25d23c20304441801e8183097400f88150d460a7c1cc8315018e112c8f7827d018201fc95591628183007c12e844b0c8e2054063808f053e01b48ec86a3072a0e640e880e709160c8c0608dab036639ba063c25d003e2054351829f07320c8c060921112ae301200fc25d102a1a8434f86a3018e024400f8223031200bc22780e524d9007e00f8dd10896007c6e98dcf048e377406080c5017e030c12e8061024e05c493192430da2104c6f04127818202fc061825d102a2222063c6a10d46031c047881503120064016844b04ba47d452d8171073e47bc13e807f22c6086416e81270c2a09ac6b541278d421a8c04788150312040c8ec818b04ba48ac22580c1017e360c2518039024d05263fa8700818f112c00f8dcf1ba6007c06080bf0186097440a86a3180a22046e840c181822574063844b1105031e0608091102a1a8434f86a3018e0624017844f01ca22c2063c0c1018e097400f80611b9e37746e98247050e1e440b884830bde4702063c25d003e2054030866d0cc21a8c14d839507320e8417f832f028e088c6d78dcf1bba3784124841300ee1b5c40887270c5e4a6a060c95d04ba18b440a86a3053e0e5403686a10292031c318808f23b248ac0c5844b0c8e47bc0e8827d01ce0304142807f1c9a10bc1538900818303048fa8d871c7e357c7308e690072095c20992d28c63097400f8dd1050a4aca0a4c25d0c5a2054351829f072a01b403086a10c62023c8ec81890206112c0e880e708e2052450d80c88293097440a86a3053e0e6417f80610dde1bcc40888050dae1c1c0a4825d102a1a8c14f839906460c5400f806100de4a746d5921323d518c612e862d102a1a8c14f839906460c5417f801f1bbe481c6eb8d9d0896374c3a592328c5b097433686610c5a18c41118709258e446c1d0832e8c6303c412e801f256518b612e862d050618c4111926c8c63007c6e7862f851a3742316c8cb089609748fa806100de1a8c3188171073e120c23f927d0c5a18bc724824714ee096c92b46318c62296e12e8223054649b2465c8cb143702240458e4a919747d4225825d0c6222c4151839f02e2018406486ef10221b5c2518615261a38c2458c22324da0972318c44b003e374c6ef8dcf0c621d2e2398de08c63091c00f8ddf0116097440a80610d4603243798c051ba22014151872b24ca0e62225d1e104bb007c40a80610d421a7c351844b04ba376494f808f04460624384802f020618c474b844f089a3a542388489090e11447228dff1d3e02240d9874b019118c600f825d253e376435086a3011e20540c48103004200b4225870923ea022c3188e271c8a160c30a8ea10542232c45881b31d3e255e2458ed09163018445880c8919711ec74a48b180c21bcc402870723d118c6045801f04ba376435086a3011e20540c481111b1e47640c5844b0e1237dc72d92830db2204c3728e9b23de358c22a809884bb112c12e863111071b04323474b80c21bbc3798811100a1e84383874b1b82353c76a474b88261252360c4891da118c6350825d0896007c40a80610c6202fc06286d3090e168c97b874b09ca0eac1da822309ee376c6e98ddd1b9e3aac01e824712ae01d2318c44b246a007c3188e611bba38b407882230d8118c6225825d246a1e4434f86a10122205433686610d4619ac441822303120ccc017844f0c62121c6e08e351dae3b54284830b0d6213c45db4883a46a1e4400f80611bce374c6e79263090603c412391c08f23007c40a806109124bdc01783b52316376c6e98ddd1b9e481c01e840f01e2091c03a86d710221bbc06484751bc11e0e4418dc8873f399471f86151ce1097612e844b0c8d09761cf8ed104b91dd651b8a3506e2292a12ec44b073e097445882230e1248d47308e2d0e961b0699b8dba84bb0e7c768839f04ba088c3a5844b0e1248d43608e651c624cdc6de474b803e205435086610cd61b4c2d186cd0b3d1c2640a91ef239d1b061d7847b011648d435086a3011e20540c481030446018406486ef0de21bcc4088813100a) (ReplayFast.packedGroup 6 0x3434688828900c606c401f80c9012e1b9440986f10c5a34fa064c01f04d6348a03cc079053201b403d8223011e007c350866d0cc21a8c0db91ef020204348ec8189140e065c016801908e24ab411b832d074e0b042fe8267019237fc69b8d3b1a2a34fc6868d1100ce022c0d880ef007e11542174163805e0fda03cc6a10d4601ec04781b7031200640108101044619b43308333003e058c03c8d2e82c71a84351808f036e062400c8021020247bc8fa822300f2007c35286a11a4234ec68a830b128a10ac235893e81b7018c0328da480f701ec06d8ddf26520a846ee806708f6058c6e9801f1a323764036866d0cc205a41d48dd704ba0e746ce832d060608d452e81ed049637320b4c01f1a3203f46e8828f240e01b422580791b9a006401a804b00a209a43808d511bb636740768457036210ba0b1c26301b7036c03d810d1cb6007c69780fd1c8a3a5c03686a5089601e46fd827b009a012c928805104d2363c6b186ad1d21043600f81691a5d036e377835b0c6201ec036866d0cc21a8c2c280db0dee09741968707021a1c240b184a31b791c263518e8d1b920e741818b7e8e0f0a84036866d0cc20cb495444a39cfe381c25146f781fa1964336844b00f2013417d83548b0706f42db40db8b0a03f4377835b00f618c42c181ad00da196433686a307360ea4225807904f60134025925105f61bdc1a882ff26161dc440980db1cca36546b59163031a277206dd23b1ce2385c0f480da8e0301b40dc831902ad1bde2c2807b0b1301b407e807900360a842c445858dde0d6c318807b003e1a843518d270c8e161437b8a6f17ae0aa4571827b0deb07b437a46f7803e255c427458580f61bd400d858501f2023400f8d2700da1a8435182a10dea07b468e827b04d202c457181cb2276213a37ac2a10de701b42c44585803e349c69d86a50d421a7c351827d1a1a09ac5728ae308d61612377c63100f601b400f8d2301fa392c71f86a5089601e413d804d009649440288d831ab6458c72386ad88da063422b89de8c6301ec32286310d5a05a6080829900da05a400d82370c160202356c01f1a7648ec6a44631820201ec036801f1a4646ec03d801f1a460e7c08082990c5e01ec6ad801f1a46392c35286590cda0e9c721839f1bde0bd40b4804d24a201446c18e4708da0634170845713d118be13f82c088ff06e4073444f80620fda1cfc06d238905a60809202818f07b410e40c1a4de099203dc0c100f6377c06393291b9e1a840de848b0b3e16cc6f185a309ca16946e98de101ea11cc032844f1bb9031e03d8ddf011603046ec8dcf246a031c6e9801f1a321a8c2258dcd1ba209ec11f82690ee9031e6ec86d31ba601946f291b1003e3464034839b0896373411f8169018e354203dc0c100f63a5c3238e271cb61a841cf81bd09163a6c2cf85b31d3a1a8424585a309ca167c2d280f508e6019474a844f875e104489a439f9c4e3a7c29d8e5b003e34bc2258dfb047e396c6fd86a11c8a09ec1348a4084bf01a4027807c82c71a7c351835b02c505a613780ed235d043634f86a3073e4b5c974407b818201ec32340db86b6021c39c923b04be09ac6ba407b835a19b4330869f00f6038407186430bd6036c7188e4b037206f41998dbd021a3b2206dc69f00f6038c0708643019e036c0dc81bd089e11fc317816888ff033c06d801f0c5e348a227c0c1089e11fc0b4444f84fa19b43308333003e1a846918e3f1c3639446d3853b0616113c56b462f80960326305807c80f7030491a81ad010e007c03d8d3b1c62392c03281eb06b6126c06444a3873a2dfa064ce4b1cca35ac13580ed04be1ce440986f101923b1c23a8eb4854f1bd4064407b81820a9c03d8e1b06b6126c70f8e1b1c6a1a94351827d08d6355c22a826b15bd01ee06082a70946126c03d462d88e649da03dc48b0d42168c272859f0b66169403292350d4a1a7c351827d08d618b41ad807b1cd235bc1358ae515c616162158ade80f701940d6808708e601ec6af8d7101ea032437988050b0a35a203dc47306b603f40328069035a021c35180ef08aa032456f86ef04d609b44088df30f42013c249840900f518b624586a10b46139491a81ad010e38fc6ad8e4d1c9e03b423980c90de639244028585875e104497144a388fe126e025806923a511fe35286a10d4609f4235847f06b6128c24d8e691daa09ac29d8ae2894709f435086a31abe35cc29d844f15c5126e35086a308aa2b7c5f7826b0a7639ba23fc27d0d4238fc6ad8e511c9a14ec22a8afb089f458c225c04f225d0a9e91a81ad010e007c6908d3f1a46349c03280f508e60d6c0f580c90de2204c388873904be099c13582691a1a3474046805510a203e468880b1020e062c0b540c18182098e99482a51bd5095e027916482c71854974410d8616042414980650d421a8c1ad81eb170e2e441178581054e1cba060c0c10c8a043474b8ea124ba19140b1853b037a3a7a086c6610182191433486050cda1a8c0868e311d9a49ac0dc83331b7a0c2c1318b8a821b03040de8645021a095c728442fa4aa026a060c6690cc21a7c35180c10c8a4ca40d68e971c4e391475086150c0a3a540b185ef02ce3042153c7cb0e160542060c2a70c8a4ca4330801f0cd21a7c3518605018234bc74b8e271d2a3a8403480ff0bde185422781628183))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc97283b503c537761798059043d376e6ee81ab1bb537766ee9011036641226eec1b1035a06d48094ddb835e06b48104dd9a4d21e126e9c4011ba321fc03a480580c613c4402914d02a1373e33d8677043d373601e840f080221fc0394dc9809602ca6e2c1170de137062a789449b7b017410e821b006204dc1fb4dbb81fe36de02891249b67179c1f983f7083e157c26e4daf822206dc0cb81809b57086c10e82cf05ed369e077804308b2026a6d2c181030a047c2a94da1809e109403e4ad784d22b5a6ccc1011b3249026cec03b00e91c262e987089b37175433a4d99874e0404428819f00a609dc0598d271b2f15ac6cac6790d51364e04681a69b1f15b43544d8781120a3c06086f90022360e96e83fe9aef0224147918e81830224147835b018135d62b384688dcb0c2c37291cd045135ce0dd92409ae30a6c1604d6f85960bd2383c70704e135ae17f8357073135a601381569ac701ac0e280e69abf00dc20c845900e6356e96880989aaf10740398d518dc21ea424c4d4f83421aa26a4c1c702ad351e00b912e9a870064896438f838a0a6c1d08317071d34fe697839488ff01ac23f4d3b81c2076269bc291249d34ce1ad81ad02d534be1cb82d306d134ae1c280e69973072465c4d27827a051408982f49a47172c3134d218a4e12ac3b04d1d875a0ffa68cc63b01cd345627281589a231cc4686c7790c65339e53783f499c30c9c18f867499730a8c89d4c118b8a189a602c10d02d9300e2f186749803116404c4bfb8062087a5f7c0f903b12f9606880cf07292f7601883f297371f3c37c86d725ba2e6a5ebc5e304392e968a1821c973701d400283fe971b13c40a84b87898604a25c0c4f702b91b3e3e786ce96ff0eb42004ae5843207c43134ae385460e5a56fc35707360e3a4f8c9f10dbd2b5e14281e924520982556c1a30d5129be1dc83b70ce9296e0d787ce945701348964331831a0cc2251c4a302b1286e36d8070940f013c89649f1a42a0ab237bc0530ded128e34b832a8663041c25143298652199c198422d845a277e9248400909f121497d442f810a10ba357c06513e112a603286ae894f129c254410b88f6042a3a8c2870ea11b4603386d089470a3c251425d80ca097240cc0892599204e0798e029023022c73a480b80ce4a4a402c47d247d200e04292d2900315b48b047fd80b2456a3fdc47525e51fe6042931e803f007c42747f780b24a1a03ac06100e901c6030807080e70184039407780c201da0b5c08702d508a603282288137021404d409d810a0272130c08904c105b6043816c82e7021c0b9440180ce100204bc085012d10ce045843287ff019c1ff440780ce101a202c067080908be032822e84570194115422d80ca08b20a8c06302a1052e031814a829b018c0a6414f80c6053a218c08b08610266042809884cb02241324437811610da3fac06b244d1fc640588008fc3202c3f047d590161f52009c80500251ee640287b88e4b201439246ff900a1bfa3e7c81125711e3e40887f08ef720443c7476f8ef61dba3afc77b0ebd1d263bd87488e431dec39047c58f9e1f123d9c7cf0f651e763e7879c8e3f1f3c38f47eb8ff61faa3cdc7fb0f351f5e3fd87d68d93206436447e590321f923eec8190fb91de63bc87f88f9b1de43e647a98ef21ea23c0c7790f011f2e3e587f68f931fd43e447bb8fea1eea362c8130d891dfe409877e8e47204c391465590061952364c7fd0ca9004e36480128d8b1b14009437986b606b41478378886b019421a49dd8212018c8ee495d80da4ab24abc05922bd111e04884468173023405c40b5811a02d217cc67b05f10bee33d82fa846b01b411a444981221122226c0910899188e34f8622847b01b411e423980da08e211bc06d046d08ee036823a89bb19e426e45558d421552313c69f0c4d155e35085568ab31a842ac45538d42154a0abc06b02ad0576035815c82bf01ac0af408180d20202059c08d016502c604680b0816f023405b415b80d6056a0acc06b02b117a633b85e889c719e427144df8cf2137a26dc67909b5138633c84e08c4b1a7c31246218d3e188203ec06900f90bde33d82f685fb19ec17e42f58cf60bd21b5c6a306d50d963518364928b023c8864183811e060a0c0c08f0301061e04781868ab71a842ad48cb885205a2458c47526311b4e0d686d2911319ec8a4488380a244aa440c01f1a91205600f8d468f2f007c6a14791803e34fa3c3c01f1a751e0e00f8d368eef007c6994775803e34aa3b9c01f1a4d1d2e00f8d228e8b007c690473d803e347239cc01f1a291cbe00f8d108e57007c6864727803e346238ac01f1a5d1bde0cf86f68e2306e4387c06b23a11c262e880328db71b6c402874f05611c1e3ad87fb0e891bde07c808d016644440ed46f180d606e40ab44a3811206b41ad84a302d51bbe025806b23a5049e03581b9024d1b960d6806506164b3a367c7a1092d1ab60de85b303b518c62d981dc8c5b06f42d144a3894609922c2c59f0b4212cc2ac44a38e7a1c521bfc7cb0eed088e122822284c70c148e5425d852606b41ad91b306fe1cac40287728447092479b41898ef21e5a0b4d1e100f10436408870e80f7004c367872e80f301e403d808f003e1a8435181b70312008400c918d1a7634bc04581b723b2065c0c591ef0446007c6938d152512) (ReplayFast.packedGroup 6 0x472e0d5810902a1471603181b3254147061d18364a37f03e40cc80b0a3630ef433a51af8226006c167813aa34f0a341175199833a0512688c0f700f93436688822a8e8309846868740a2e30fb402c85e8a2c314a42db47eb8912187c1de84488f871fac3e1513f8fca1d5284ac75f101e1a72831c93111ce04944c8505f80da08dc01480e6a0b70b240b2917083231c640c85059812a1ef282bc6a30d514136255903f8d2e19d281dc5bd0bb1192e325864d235d40de1e385d8a06716ec2ec845b0f3b1e743ec50318b8a188a80dc69709fd39ee2de8e7b0c314056168813105f5403e2de87d10fca18627f1c0af04f91ef60ca87bd0991058e00c81629f73015c05c4fb39e3a4264207909a9f53421c84e861521493e362de8f898bb639a673487da9e0b023477dc21304fd35a630a9094906f20dc41848c983fa177a459c22710ed22864508f8d08a63e22450c45508ae409a43cc029046920de35a883690b70f2c32ac6550f66131242cc56f08d5214e2b391b68c2720c4309883f0d6a21aa423c52b09b521162ed88418fae1d6a41fc08d10770aec13e482d858a0b92309c8310c2620b241cc6930a0920b635a888c8fef15942928e428c2720c46b491b11e0a20b430987f71072005c1d383a3225e214c0b2900f10b11fde0488c1101ae00a411a826701aa032c04688450fee351c1d383a303b6214c2ae8567108e20fc41d80951f663b8c1238fa89077024441d901b1081211642d80d7005208d413380cb002e413443c9057048e2114785487981ae44aa42dc0d7005208d41338d4710b63c64126912b2109216e06b912b1fc52116306807c8c2720b47828d69106246c406b8029046a099c0658017011e0874450861310b6211443c88c9225a403c45981652331184e1338029002e0874309881c91930e8c80a46138122189404781fd2062416c82f88470c26176c3ed87490e5a09c2450c2670052005c10e882d1e0a35a441891b101ae03544508efb0d6a0e6446481fd20b13bee1338029002e087406b82350196023c1b68fb903fa211443c912d201e22cc0b28efb206d403e06a80cb1f253ee600b8645225e3ee2450c6b510c120b606b826722563c1441891b11059211e423855d22c120b612d826701aa032c0468027002e00a41d1882d06b62284831913f0432469c4238f938aba076a416c267004e005c0148f93206644fc10c91a710593c168d991be90a7035c0148235011e403c81b903b207e3c141858852a37f457c1a84fe3848608fc7954fb981ae00a411a904d20ae40547858853848e214a7d9c08d1f6606347f148a184da09a47dc483f907e059445051bb8eae48ba7c9c08d011e09b41348f92a0c73e741359062a36f0244046846aa367035c06a8091073201e245ac08d011e059404a90331f2609a47c84847916a211a8d8c1d52179469e048801700523044313821d0ce20bea85ec6bb1051405682c901506164132412c091011e157c8d3481b9036207c0928824a113009c00b813ca037096c21590bd20360c2c844461d8b7a096c215861ca35f131c8d5c2e523531d7c3da5033811a023c7c7903104d640ca8d3c4ad0ab146667828243206d4036252910e9df70c2c77d8243201935a606a8d68917b22f435b88d4a31f17dc33a4dcf9b9e09fa3b5c7eb0ed546363eb85d8a31707f474f51638b7a176a45ac1651169458635d88baa2bf19ec354515b8122023c2598558a2b300dc03992d10ff1452654d81ed0c0e087254dc29922752a2e02b80b495032a6c54583c7150144f60448285254144ee0f68236a26b16cc2d0512b82020e9c16051278bde1012892c1091d8d11f6045847d0f9d448e14981b5249d419e07880f320cd446e2d3858aa21b0404877c1bb01cd43960809049837a039a810d0e5083243ba80ccff308323fc2809c02f1d82442c09e50118d6a1af46214f9599661ae46134e2d896638b279bc5bd0bb93b7602e8ce69db311542298f7a9daf03e47c04dd188ea104c6e884048dd709ac3754ed5820e1c4a768c05902811bae04b86eb25853b362158f94970f011c5c346fd8836130c37e80729d9304140848f6c8dfb1bf40944ec780c64aba389c1ab02d61c4c0a54ec580ba00ca760c5cd1d731a5433a4eb585723ace053827c9d570a140f4826904c13aa60df811702bd3a9607d80b49d430e0416983648607428418190189d3f16ec2ed4e9d8fba1f4274dc7d30bb53a5e2dd925e9d2b15943544e918aca136a746c4b30aa905160888180827f051400c813e9d1712b43b04e7f895a136a73dc5d91ceb1f543f44e718d421aa21fcc2e90ca217721f7c3ef003a0fe2737c05708c60ed41f84e698ebe0b8a732c6710bd139863cd845c9cb7157c25684dc9caf0b341b44e538f5a1f4c2ec864f0989394625684e09c9f084c17d4e4d859a0bea725c3e709c1392634b85089c8f1a5c1964e458956137a721c4ab09b938fe16582f89c770f9c2f44e39a2fa49d271ac5610882154a718c5631c5b05ec2aa4e27826a138270fc5c90b8e00ca70dc4ad0aa5385e15a93169c27074c0e680e69c1704dc17d4e078e3e064e09281929c070aec3234dfb858e0d8a6fbc08b011216f430e4df38d3e1aa26f7c4a10a8937ae032878b249646f492780090455379e04693149bcb006410c4de38ac2156243bc8770be9378602b80b29bbf)) (q (ReplayFast.packedGroup 6 0x377c91885b708720f0420f850b07ea016c0d3816122ea30c661986b90d6a30c2619cc330d7a33a29c8d17706c54d869c886b926c14e4661486bd19654e3e0718156986f30dc61cc6bb0d7a1ad461c4c37986e1ae435f8cfa986f312435b8c36968f2d1c9a1c6bd26852d1e5be86b9168d4e3600e821e87bf048c17240df87be48c2012c02501bd4e2e25a8032a70b4e14701538982c237ba9c3c3551be94e1624492e5076a48c29c1c6a32469037e06f92e4a7030ef4972537f8f661f62217c03f085d4df60df8117030549e640487570f5a0b9432984c68fc349e426345f38fd21ebc3f084c9098e10342f95019a0323bc29bdc343066e29a29bcd12d084d4dde09288eca27344e433a5375896e19d28bac4a11bde45d42624cc18b0233029b9c6b514094dc625b81531c914dbe1a18345159140868108f4a8e331c640c9535b836e060a952c4890c8d45f66fd917d245d2d0e9ad8b6f0d722d0a623c65d0d5130d661a86b9254930d66238c348ed31da416487f0988f1adc623536d867620b27fcc3eb1fef08542f44fef9fde3fe43588ff6a3af06dc0ec4b7ba3ae2dea9b5c6bd18694da673a85daa6cf0cec5d0536586760d1c4795363a4f2132a9b0c6b5184d4d7e5b086b516bd4d7635a8c3ea6b71afc35b8b48a6b314642868972a6af14544c55355836e077a9a9cca10d6a328a9a8c6b514494d3e35a8b6ea69b24d49a5c6b5126d4d260db8180a68f19fc3428b38a68b146428d8b4ea6871ad45a45341836e076a0b5c28902d5474635191d09b6701746d94d77835a35da060c1ad0181100e0798402a67f03f404042638492098a375c0850dd540ce1e39032a67703d4158512380ca448a88dc477223537460798dd0900b06cc40246e585261b92085c0f302151d4607887509f2706dc7c9528f820e4a3a830c24920c14a660329298a39f06bc8e7504d8cf24132893c483224d30060778c00a21b0a6c8865135837a44d2389c1090e2535ce07c8d729abf03bc6af4819851e2062408c47b1021202e148880a900700dc40148478aca211a983c1f3260d273e0e189cea55b070c95652318ade48c299cc1b902b12b8e0e48ae29c5b158c71647f981d61fe299bc6a10d46061c017869f030a038c97281c100f1037634f80dd00d6009435080df25ca01b49368078a66b0b341b2454f8386153a96bc5f925ad37060e18dc0a3671a8c8d953339d5e11242569331876a1382997c5ef23f94cb60bd932b8aaa19cc1b45329810e02246fd532781f202d2991c20104e54c8629585b6a63f07b411a531d85a60caa98cc7d50bb54c5e80d8710a62b149c26d530f853208ea986c1fd04aa3a7c3e98732a61700b400c821ea60f0c4411c530583da08e2981c0f123f94bfe339832ea5fb0e8c1a952fb859a0daa8fecdd323f94be60f3824104514bd624592f38392167a8d3c1eb234d4bc602c8142a5df0f2c79b52eb8aca1372974c68d0d061a2468452e792c60d144944a7f87960f2453f4c8799560f2c643454f823e153a924c1e7052608a26e4c0f71b9149062568554a413070c0a250658b9e00ca829c94d126e0cec4e549eb86d20e624f1d053048e41924ecc0fd2411274e0dc80f92481273e2439248939b27344e789d903fe278a4e7c1fb03fa27aa4e6c9cd13a608044e74f9383363e4c0c152e38202076494b81e0a5c3043c1898156a5af198c32d86690cde07d4969c299046d4b4602b80b08f2b021c08481ab0f294b3e07f9208a3db17bc8f652cd8ad6138295cc65d0cae14227b3c40b1ecd4ace0cc80b2a55f1284262526183ce4982956c55103054aae10c85e8a5534b0c39f913ca53f1dd4354529d836613c40a5529b8ac211aa832c24320c94a6604481eb0d894a5e2b486a8a52b1a5c19952938ada390a947c03f031a04a2945c0cd03b14a2633784e0a50f14d4299856b09561382780c40b1e014a0e7908f1f08163c923e6c5b50d51161e2c387cd0e194a062f382faa4ff1cbc354527d88a2125a93cc7b50ebe0baa2c5c70d0f9a162a93bc0f1048e0a1c3e78ec70dae0004038527388323a8a937c1eb0d5d49ae100926585d6498e42085dea4b30a3492c5261847e480a92fd31d0e95232e4658786a4bb19dc88a52578d3a1b2440352558cde198c28252538cf64452924c5510b3d490e149932a906720bc35a8832a47f1d5c175523d8ad6390a91dc40f21c548d633b86a89c9712ac2b58e4aa46711043105231815e11ba916c3af086144960d59124a457157c3544f45a1be3d126e9c0110006374a914c45107ed489e2dd85d8a1bf104c20c90dea44315848af4ffb882610647fd4ef59dea102c779521f8dae478c1ff508f8f5212526e6c3ad1b99414e829824d211d487642085d8a43708fc1218f3aa42739a474f51cd858a07fc2dd8e9f0d1e470a0a8c22f239a0542908c4d50d51483e2b186a8a41b46a493a5061848e090c830520b9cca0bd2904c4250101100e36e87890826100a901c2870d5d47f6368822aa3ef0b4c1b551ef875a10341ff51ed852a08aa8f5c56d09b534460258d10a3d3038c06981e0a3cf034c0688642a3bb118c8ecc3b5088d474e083818d02d91bae14580ed249d153e2a783928dd307d411a416b86b609ac374816b0002003437546e98e2e47e439f86e91032000c04b51d18162445405a51cf8a7605ca375c2850dd5) (q (ReplayFast.packedGroup 6 0x23149e28c3d118230d2462c6b9137d225609285610876024435e86b50d76231444a8e61040239a27c4c6291d674da430c4e698b7a0494422936d05d60d1c5344e618ac22b7482b936d0cba31fe3ae85550e3e4f0244ac5bd0d6a1af421d8c7f04024c6416985bd012210a438d87e90c3218a475088950c8e44340c7816106d531fe7508af2918b30fc4628c3519dd30ee0ca83c1012611ba439c5610876024449a86b50d762d1c4398b6f186b415c0eb865f039e2efe073838306c92c7e162833704020b8a22ec45d0f3a17724ffc7d720751d0e22e879d2075116e759845b0e86285435a8a128e87116c3a18cb10d6a32ba3a1c45b0e8619dc9d193528e87116c0f7842913fe2d7c65385bd16120804639809526321d0c3f482750c322c761528a258c52191a511c055017127fe9b086b51d422d845858ca9176216f410082c50f3f0cec7c4445b9d66116c3cf8a310d6a28ba3cfceb308b61e7c33b89ff14661adc51149ff8cee1ad435d90570aba28923cfc1ef1d66116c2a584290f3e27944ff8a0b163a1adc51385bd04024bbc3e887e50c321aac10d8e111447415c2ae8a22963b3a8451489fb04020b1497787db0ebe4ddc17449ff885227fc51986b9140216f410083cb277e4bbc22487d1006200741da87e5044241e4355861893ff283435c89fe8f3f3acc9b986b51d42279c5068a2913f608041628799867639a4977454b93de1ad44f6445b88b6152c33b87991a161adc9d847998cee1ad435d93a319f1152e0f7845b16f60494214854b19162cac04a8b1d0d721adc58f8ea119fe08041e5879f08ba15743cc8bbf0eb24f2a58fcc35187615741e5879e963b049468083cb1cc21e7c750855d18691ebe1dd91b08a97049435a8969191a340475083cb1cc1116e0c581ef2752049422d8677255611240698489016e181c9df92a51d42415c306930f0aba152c1b383a10f5e4f2456d8095163a1adc5e08cf3156e18ac1138fb0963b31bc5e88acd19f614641e281fb06724d8a56dcb2f0d6e2c7a3d7c6bb0d6a2f0c55c8b21190233d419d8227012a3eaa22dd3a903de10a49e7845b0f5e1adc56d855d163a02549da8cec963b1adc63f4adb83de4ea43d786b908b610a49e7812501222b6c04a93b5187a415c995865f278a23040be83650706075c1d292a501cd2b6e64185bd04024eac7508bab15b30b1442282e88f5f116c21481ef27524f3c6478095276a340a22dc42903de4ea49e7812515fa1ebc2ae854b06d20b0c169845b0d6e2c7456c8adb05ca1d6c3eb92ef03fe290a56dc3391485116e5928b2115ba0f2c56d82e50eb61d743cd87b308b52b6e19c8a4a8f5f07bc9d48429279e04943d793d71d422b6c99582c502c24f64172875d0e3e063a9ecc33914914f5e35c81ef15e11ebe0f78b2e8f3f049422e87990f3e1ebc39084c9032612740b08554a79f049435d86bd0d6a2bfc90e8095276a33bc2ae93cea76b08041e593b4a79f049461f8ea1178e4cac9b68e0782c2381c3ae521d9846321475085bd040221149e74aff8d6a1af40928af3164a2bfc75085bd07962b7490e936ca7534ea433b93d720ae15749d253d78cee1aec35a93a316dd4aae018801d25554efe07280d3277d4f562e0862b0c314ea69d481ef08522dc45ac8ad10796025422e87990faa4bbc0fe8a56a69f1aec9a753a983de10a49e985bd0d6a2b4c5ad8095079611749d48798a7a71ad45b953d18d6a32c29e6c6b516c14d4635d93509cc32cb49e680951cc21d6a9e6cb2d279a2f3a9e7caff175a4f3610093cb858a0ba29e4cc7f0d6e323a9e3c48901cd4f1668186b719d94f0e169838106d54f060b0818ea77f0b0495252ab877a0ed495553bd8bd24eee30683f0a57f015405941ef83de3acc9dd92bf26c14eee0f78eb327764afc4b453bb9d664afc61b8b47274619dc9dd8125275f4ebc9b9c6bd26e54eee9dd93ab277e1ae461e83cb277a07fc53d53bf9a060f2c9de81ff15994eee35e86b5184630fc1e593bb277b4bbc9dcc7d90fb61d7c3d993b905d14eee0ff8a7ca6cf0d149b352bf85764a9413d827d0892015401880b301a2380c95f8642a773194c26453b78f66132a9dad2ef0f3a11729a9d3530d6e1aec65953b38d6e33da9b5c33914f516b635d936a88b7132c2d6845aa7634e8c67b53af94664eb635c8a02a757308435c8c8ea7531f542ec53a794661adc51153a596fa1adc5b653a38aba415a9d0c1ff1d3d40ce2479032a73f0f2c8b453998d460b4c7604eb38ac64cb20f7c561265a008e011939d03de19dc75941ef80464e749d0939908ca09f413f82b5261607ba9ccc023273a415c32f8369273e4e640ec53a1a73a0d9432f8eb3a0ae159c61b4023812210ec2b0932b20ae05f433b80231d6507be69780e303824b940f7938c9a5f060c697539f836e06ec1b3539d8d460aec13e92a508ca1aa4972865f005e4a2e1b483650382060a759d0570cbe0d949458e17254e3aca011c56108761a8c04886a905763ad432e865f04f609f42aa8365015a05f41c180e70046087a759ce171d66039a38cc7191bdd4e660679398a62f4c5c283539b8122442c26d84dd076a04bc0195331812200cc09d9330a733060c069802f25c94e5e2bc8cb49c4f15ac1f48e26a72b044409d53938ad60f7409d84e0986715bc35186a90cee02bc2149385186e) (ReplayFast.packedGroup 6 0x4d4c0ea8a13012a3e943558fa68a731224750935f01a6380c05a822101c61ad49a98c9d195231d45858bb103aa16f410082c506761a140c18a1505c602543aa8f8f1f4a14e43644a33894a2c0250ec02326c128361e5886c93ff127c65d49f9846a1812454cd030b531aec67740238b52008c45489f912d21ad40ea8a2e93f328c40ea89689153008c3f0454b86720b8a0f7c6a32229008e2d4801503de19dc01192ab25ca11349df9057139a15bc5014023802a22a401182bb186d07be2d4801515b207bc2a589ff01ca034c95282c1139b075459f454b83de3abc22680e3254a00c4017801d076a08842a58a0d14662dec75081d5139a27e45058a1d144e4bbc162868b094216f48e14b7b94661ae435193ad15e24eac5bd8c3c94671a8c6478d03165e2dec5194a0d8d6a30cc0ea8183139a283451489d706ce0f2c1a383a120dd30ce35e86b50d464ebc5798c23187e2dee2b483cb040237f4354454b968e07542a541ef94062dec2b781ee984f31bc35b8c6283df1a8c3548ae9186e10a40f786290c8e086c6138adb278a08047088bbf1c11309e35186a908521ad435d8cef19b62ae45908201068e458c6fa87d1074245cc9c4836683df309c56d81ef2789309e35a86bb19de07bc5904b7b95d230dc757844d091200c400e83b504423a845bd8adb27924f141e5820120ee41ec83c8bbf8b561aac67d4b7b8d6a1aec6778cdb15722f0c5908c810b7a0f2c25088c9058a1a148e14ae9a69e4e9256cc5a9002a008c15d8c31186e12849d785690b6e142c6198ad9275617cc68186b918792b6635a86bd187e17cc6114023802a4a940118eae915319dc82b85690ace22a24ffd2e51bbe007407c91d1237e230632f8368915701741fa47ab8796394a2f9c3cb13fe1ec426240239fc6008a2d4c015031616a43d585f32556113461a8b3f0fc33a0c35a93b28be700542d487ab0be6062c5bd812511561ad435b8b2b19fe33dc59f8eaf089a1f8464548ab8b5200543d585f316f604940c58d01165a342c35d8cf9167e3abc2268c8d0fc3034c017801d076a0f2c04a80b702863dea3d5c0150316008c75784891c0617ce4b485a9831600542148ad9024a1f845df8ae9184e2cfc2d486070c1a2b6c3d586b719e6336463185c10c561a1c9ea84a10be51eae6748cfb159a31bc25081fb0a32131c3d587b522e61d7c6f788ab05d116a600a818b15d22efc6138b3f0fc22b642d484290d6e2b6c9e2820110da0f2463185bd0c1633cc46085da8b5300540c58ae9177e309c59f87e115b204942148ce915b64f1467d82010b7a176c25087d10fb245cc3d9853f0b52131a613cbbf002a309c61ad2ab277e4b92613cae9177e1f8456c8c270d7230dc2b38125187a2bc41009318984f2ba45df87e115b200540928c31186e340c59784a10ace08042db850b1876131a574cbbf03160054757844d01c64a94017818315d1309606980e505812bfe04a81948fc32b64092818b002a1ad435d8bbf15fe309459f8b2119b61284613860d157231940fd83470a3a1f82613c6bb0d6a33bc59082011d4239a2612c125186230dc25085670b6e142c26387b50e42065404993bf1bbd2bfe35e86b5024a062c2148eaf089a034c018802f003a4aac05b822102862bfc90e8095276a3dbc0fd8ac0977f062c00a802311533abc22680e501c612240178e0311512cfe2b38bbf20ae4a9432f83a506c92b660c5801526962b640118b3f168e062c24493a5177f4b9400e8ddf03ae02c259fcb3f0bae086c5be93a515a2295c2b381fd20ae38443558e14967f4e945b8856727052b660c580151d5e11340718489254a00bc0c18ad915d34efc1d2836695b3380c5a348af8ace16da455c16105860da2454c1831a5e0d9a439d1ab099521b609293b91e6d21969db87d888b707fc525443b879617620f7c5bd04023aca00ac45b0ac24e0c00a845b0ac210ec0f7935301224d841cd88af10da219445486b5040232bc04884290b7a458c3e887e50c3218a432386b5115621cc61348a9915230d4612486590ca30d4574486d90da30d459f48af812210a45b08cb1115e2c2c6548c2910e608042de8f890c8d219e16282e290971a54197401588b615849c18014908712cc80d401588b6158421d843d03de0244433932d140616dc56c88431096279400a89ec9097280c9b986b520ae075c0e7884b177d2b6622d856110ce4cb435c88ec94074d449d34015840228bc04884290b7a458c3e887db0fca1d2430c86290c8e0a9413a809308de107c1fa801510e6280a500c1011a760b02460c7d10fca4f52421ca01108630d2439c1cf22dd219e22d81ef10e6049443392c111822cac1008ad90ac22f3482b82c50cba31fc1744ad9a5463a846224895827e35f2433c1ef08b621cc09285610876024444a88c11f6246c4433820115b216dc2858c3b0996131c1e0849d0ca611bc2aa82e90126381a56cc5bd024a4da435b8ad917814da62de8ad917a1219e56d8867186a2bc25dfc65f177d46c635c8b2f04024da42db850b26f646c29b4c39b186d3ec60928e611f6208047509318a65716f44225319986e16dc2858c3b0996131c1e4849f183614a46154c3b8f621ed43eb872118763cda8d8c12505d64d8c3ae83c10e3e11bc04981949f633a845784e618d72272a462c343159923062b0843b0122)))) (q (q (ReplayFast.packedGroup 6 0x45024c5c51d1315244e48b85171225307e48a8511122d143e4bc850f13452e8693182e297331ad44a64b93a04e3bf42099022968b252c19c8908968314146a484fe967b16f481b4b31a57a109a577c0d1019e0e5a575c6b515ab1af44b64025804a19e43e0d3ad0f331a8c94b45f3885631da012d3ad03aa1f0401282cd05a62bbc01282d3059a197c16187c10b7a4d8435e81ef0be62cc43cc84a1188a2b545c9820125dd1e665758b99183e08043cc4b3196822cc459e84a10d0a216a2f9c65f03de323a012c9690f821af43e093610be645cc9d68025168917ce35e867b03de17cc5a2c6b5186245d461145f3a75a38b435a8c2d0be6308a577c6bd168a2bbc5d0820126ce0b146974c458b7a495a58fc8090d391f063e093dd163d2cae1e593c4963f197c0f782d3059a323c7ca8b47163e30c49ed820126da0f2c9d54b1f9656322c6728bcd188a0f2c58f4c8f859a0b6c33993ad0ad205ec71885590b2241da58fcb1f23524aba3e0c9c7275a1f049eb899703aa4eb47168c8f186245d435c8c209c5b163c71653d7a7ae4f760ea93aca7af4f5c4b453db95e21ae459753d7a2e64eb43519253004b4f5c01253d998de1ae460d536da6da4aba9ebc19906d1323e6749175191d1f069d687c103aa4d848b98c3112d245d49d553d583fa2b323e0d3ad03aa25a435189cb24a645cc61893b7168e1ae45788c2b040216041b481610a821f043ea9162a79f0cd417a46898d121a2c5da4025a26e00942438ddea797034c2d145f3893e17ca9e2c3c918954f061e388c89467128451953b78942129464a510f8ada13723e1c7c3221d29965328930a76b14544cf4bc18ca62f0296dc10725b53a0e8768e82a7670d441d450658d2619d42e6c5cd20c94ec635a89b6a4af1a1492b53ada7124e3e35a938ea75333e40194b0f8b022c3a9c7d38f136d4e9e1eb84e0a74b12ac72184e10a4e4e7602e83f3273700c410e517382f60da2462c8c51891150e79b842b0fa245cc2a153978a4e390a9c7c6bb271326d49c2c6b713954dfe25a8ec0a5df0f2c977937f255d4aa614292a8a4af0b1419d9256a6f714444ce537393621adc4df445b8402116a9b7d37f25dd4db69bf8f36814b0244052445b88b62b4a9b5c5770af2266a9b4c5bd0c354d7e0fe88f0a6b308047c65345844e4c322fac2270be918663e18618a65b28ac213532789924dfc81d53198402219a8bac42b079645d40b08368a5cf29bc1f94b278b762c9a951c3cb255e48769bf85dea3a3336c35a8e52a37f0d4c17b51b180a605028d5c4b5223143b62438eaea1cf12d433a507ba38e1e1283cc133042e0bea83bc449003a05047e2454b858a07ec2a55033890e11227e2d327034d3ae600d803107e139a633b85c31d7102ae2b780ab07d611ba651cca30a3e314a69dc6930b3e2d36245860496972d2c5a78b6d0a322d7a5a5cb4d268a147c5a54b4d969a14745ae4ca1a5ce25e2493c9b512f214644cb43438686242219bc337124a249c19f89349923121c2d04c6385b20d92626cc4d26b23e3c4cb4c4d989a34ec6314c4d9922328428b8c4c9a77144428e8c56998725ec35a8978866f34ec19b8e6898c7318c2878cc29f6319fc342868117953e9e0ac83289f4b2d241a48a589f43023c1b34f8f8a2a147c4b94f89819603540f04eb392ee145c4ce42d985b20b6c0194d93811e364a741ceaf271e142219bc345066e252a734d36b174534ee19d8345127534262b69382993b43b487384571f890f7e24e865307be13825e0c1fb05c52efe0b0854494270ed422649cd80a602c23f4c0150cf21fa42b290568fd300943f0479fa6de31123acc577272d009600a86790d463a545748a13193a3abc24480251c0630da012ca13193a11341de83bb003a00c4757848901ca1e7c012801508524aac5df856d27364f1461b93c915b63a841008e531a7616f43f486b71a122f4481982c518de1d6429387c12212334a3f4c5bd1782273416287590fd1394e66c86b719d12efe5098c9d089a0074955803104423abc06980b509121e7c9e293c914062b6c04a82011f4a3e9c5df8fa09c0f00bc00e813a99f31a542e78674915316042bb8cc28f3f284c64e844d0776007401780310f3e009400a8cf911522ba269dc9f90d26182c2994cf98f3e2d1a67bc66f0cca33da3cfca13004a005467c8c7f089a00c4017801d07761e7c454c56503aa4cc23cfcc7f089a00c475784891c063a8400e86ab004a1e7c2b6939b0a161ad435d88a916422f0c10082c5067634be342909505c51e7e63f86ab1d5e1224701844d005e038c0c193c306d20b0c35a86bb11522c845e185bd04021e7a532c33b068e299267cc0150cf21a8c74a8c3699ef08c43024cf381c6060a580c0e31601327600a8c7f8cf215ac82b4c3b8b0232fa56cc67106c91d663ac87d505d22b642ee4c3587821382619c6b513dd2dee611809515e52cfe34986749603034c0ec4ad98782048c2704a1d908a0baa509c0150abe19e482b49cd99f64f5467945398abe12b4011c05d00b2138200ac023002a32bc00a802327a100560118015143a14e433b90570d56159c9a946ab9d5e11342448e03255514e650e8023002a14e435589cd26a51aae9c2939c8a73287401180151d5e11340698489006200bc00e8e03044202d49af85391966329c6398b090402) (q (ReplayFast.packedGroup 6 0x1a0484a4c7798ee4dd29fcc3db095e13829fbc6390c454fd66b880790d514dd69ee8c36a3531a4c9ba505d812246a27ddc59f139e07241b54fb78d424fd27d1cfa3216e3eec13690689f473e8c134826f1f6d3e8e7d1826b20b94fd69ef903e9d671dcc03c925f0e790b0606580d705812bce5a48a7d15e607ec759503f896640fa9f9c5850aad4fc69558448a7df0a7431153cf8d3e48d296dc051229d45d60df81589ae32f946b840c9a7ba45d203fc0c900fd30060218c00a5631ad410c5281859a0bda8f9c59f203547262e291ab8c8a188a6f2c25b22f932ee0168de48be732ec2f98ccea3530ed401950c58d6e26d27c7c3b5254a111a10cc219126d3d2e22685c7076a17a247ec01b00624ef2248c10502950b8615d8280834b12440d288fd03aa0b825a5c2a3073123f633b856d026e1aa4335866d25021382170c1a50922344433b82e100aa084c0e8819f034614d405a86a90f2e445c34f86610cda1a849588c4d05ee14141d183a70de201e401792a525c90b860d28491034619dc3548f4b0cda4f3a0d2c677034a068c82b41a5892219dc0d2856d0d521a8434f866911fa38ec35580791a221cf41d183a5033e1dd48f9872f05c2296435a8a5691fb19dc0d2856d0d5219ac0cf85e709c106960d181a48a031aec4db4219868e242a0d2c219034a124468886770d521cf40ea8d110a6a1e5c5a582e1033e1cba10cc1a30922075424886770d521a8434f8055034a344410c86ab00f203e405a82bb1f1e1dcc0cf86070bce14d4397913b0eee1e5c3a284c3048a23f210cc4910cee1aa402a81a5066a34440578219005a00c40f685350f2e313428083a50d42198433590c48a031a8433686610d3e19ac19580790396055c8a08500834b12440d281a31e95447607d93e2a18b191c97a84fe924f146435a89269e97344433b86a90cd21dd42f48e6f1e95069624881d50349313e30a8260834b344433b8c4f034a1aa433586610a6a3b443cb810f0a0a3132627c4911a22068c6274f8f8546380a627c0550cee1aa434f86a10eea1d2c6278219015e1aac7a5c3a300f1313e397839b031607b43a2828d189e1c9c1d183510e2a0bfc96d4c4f806200b435083932392038c545d2f700f10eee1dd8446892319dc54584910ada4fbc09b84e10cd646a25f1c32f065607140ac4af58cee4c6c33b93e9235512467c784908f3f3d2c8628247214112465458d110cee1e7c61b93ef252e19b483c874b033e1e443bb869f0e5e12443cb841709862f8c627825b15e912463c887770b4a074c2d98531016a22c427284510f060eb420583ff223a12429f7c34327dd4f2e06793caa7df30dc6888677252e0d543ba53ed853e08da648cc910ab14b6e1ad92daa7d70a8c321417582ea06e40904d0b9a162cba892c4f122492f4660c836f17a14ede16584a2a6370b2c81f50f386b623d285fcf69217e43543a890b2a19f0d2448544a389460ca27cacf392196103c867479f9516181c33b80af0f3e30dc2b492970d3e19a435085e9089a09dc94a864682f3158c0bc4c9ba1b643c435890f282f312ec0bc8c9b1dfb40cc2ac4c9b8ac63e542aa844902f245124ffd3b713fe326a3cfc0af1516181c68886770b8e17a410982771dfa30dc2b492970d421d2c1aa8775118a418494a87871102185435a879e82ef05dc2aa5061a54a3aba7c7c6770d4646a2545c60715152e8e34a93df0ce92e3e5c78ba29e1f00e40394eb3969248bc5f04a6b94d229dc1b78a7c94bb29ac98d8a5c97a72f4c787906120a12de67c78eb28f3f1e7c5bc525d83f648ba738c32f023619d2685cd0b04b63062545cd111ce2015c54580fb016a118c465925ca7d31a5c9ba53e1825a00ca545ce710cee4f8473783b508c62a2c06992f71b1d4f9e1a982f4a7cb0b3c1688032a7bf0b549ef53e1a7c2191a9f1d1e70c8d13ce27c84f30ce94f8673893e100ae19dc8f380b50ade4a5694a86a8a7c317843134343918a1ad41a152ef8d722bc258bcb21163615d458b4bd3a5de2f4a738c5e71ce14f7e16b803294d70dcc1bb8a6aa7b70a8411b5295a31201e293bc06524ed39c605786771dfa4a5473783b50ada39c422653d7844e425a5d1cbdf06ee2e8a94ad2951a2219dc8ba864711961aa29e2c57919754db617e82fb05960d4a9b5d0a120e6090c7a55367a02a0bec1678032a5df093411f8f1ca52b191413d51738d2e12dc16b8674994715b48858033025e137228cc51922e6328a92bd2f50b3e16640e39294a3531aa48bac569186d3e965fc922f16c132ce0578858918b25b465988c516f932ce1a28fa4970b0dc41b98b848a3331bc659851919f545ce28e851b18c941de1b78960a04f4dac4d3858113393cc64d7857513492f4e84690611e610d0e49a834312d50cf64b5894b067a242219fc33f069223ca5cacbd306ee2e525c7c37306e22e3a724c1551c91044e08981150ce91a2633f86888b4306f42d0502383760e527d3c56f08d93e562b185529dfb31dc61b40c183d60302647c48f191d38c62cb81550a1138b61aa8fa69a5f1a046664d2b8b8a188c33b864520ae068c13e4c8f878a14648804c778cee31da051c0a304f90e0e1c18d2a98ef1a7c94b499b931a14444cd450f8a1e265a618cc31226d0096012850b275a15a40f785b70cbe45cc1b48199188b11ac618cddf0872) (ReplayFast.packedGroup 6 0x529e294858f0b6d529633c867b124a250409288d8a9470d1c4824b378d762cdaa4ac6bb120551ce02e821ea89f104c75d4db59b7e36e46da80f31b9950362a8859aa70b03cc0788e66993f329c0ff8a9e97f71ad45504b5d80ba2fec1fa479d88be1e742ef47e38ca20b8a36ac6d50fc520be33b86790cf6327c54c81ff16b9073633c867b289e265c49a89a3024a23ac0e6834310374e140ea89b4839b142c40d8679132e130c33d8935024a23ac9d6867b126a19dc4de890903fe20bc0e686a70cb25254a0681d528e5503633b86790cf639dc6fa821b00ba087c018940d07ed513e33d934b289e19e435a8998a9431ad44bd544f8a364ec4092944f0d6a075456a487f90fe5002a4ec6b912d5074ea4981d32939527e8e185d8a93b1a9ca4880e68efb478c3be511f88ea447ca00549b88c60fdaa4cc1b10921525e07982b8a91700aca4554958d4e16542db54938cae19740de81b90a0552462ca9160a91f24d410089bc9037048c35386790cf6206aa46c157005a08f2a45c6a70cee19e400b809108d60fda9fdc6b919a5206e6c9881aa04f011c9fd4f31a04e3cc44db51ad81ea46b2a44c6950665521e163825b06c517d634785f49b1f19e46c7548583fe0ce41628f8ca9070a7c8cd823503e60bd2a40c29f0dd151fe33c832b065e0714738904d02b141f61b6835c9e273c4c20a907c97bb006c5ee547d80a602e2a3dc0fd03b5433620c90cca8f315ac1f384da905320a40194d2f891634baa3bc4b307750c3e11382c9061d51d69b68354a8e71aa433d8354a8df0184a37547184f63acaa37c06300ce3bfaa36c1ed1bb90aaea25824d055548ae33c86a1245551ae2ae8569030550562b6941481ef012c07b546995160ed403c54678fee1594292946580b6136aa31c37705920d729fbc5cb27ed518638891290422503a98ac56d09c12f6e2559314973f310c5ed8377173d4cbe14f823497ef120c997436782c20d6c1b38bf6a8bf15ac27152e99ef63dc47be848303ce0eb420692e8866307ac198545d8c2a227243cc87901cd512e01d944aa8b700ec0395459997604ea18dc23b046e0c6c0fa4d958aca3652a2bc02b07e5515601b8096a8a71ad44df414b8212052aa28c48723b1513e35a88eca6131ad455442aba6120aaaa26c5f90ce9512e1268070a8934cdc393544785261f3aa22c4eb0a41510e01b8072a8830254490543f830250f600c943c86bf0b241af533b8112021c7c84fc988f2120c7e451ad851646b499d543d805e0fcaa1dc28505611e063c086eca2eb045c8ba5439809a0502a1bc21b018e50d6165834d00b20bda357c00b00221abaa19d2d7153617a2a18c3b5206550be2208de2a85b043c0ad542b854208eaa14c1c502b9509e2c885b6a84b049441649f181e227c403a542388e61252110c05d04414c862b29320a84304dc8c043bd8cde15542ac83bd2065507e2438446a83b19cc3338502a83704dc72d4c1f983e2482383c67b0e0d50661c383a8a82f15ac2375415a216136aa09d2a50c761882a08c34d2301503e1a68d6ea49316f43eb92490bb5503670b8fe2a4431a84910540ba28213fa8bbc05d20b915068bb8540a6070a1c981540981ea12528efc1bb23bd501e0ce8182985f0184617540581ea0ab424a87a90ea5500e24091eea38f11d427591ee82571c148e3812aa80311ec1d783fea7ff045c95646fd80721bf25c6c1b317194fee1d6840d09860f3a920c55f24814fbe18590daa7d303c403a53c58ce2198c19753bf858e1b229bac7d31d3e49260fc827a80f7079c03d9248880711d4201533b85164cea7d3c0af1f4d35ce1d18d7295e715745794e7f8abe39fa977c10f2671404e01890129b0f06b46c3484f852e213a974c5ef13be47b215cc419007a01ca159c2b90566039a94fc05b22ce04f294ac04d00f944fe3e985dea1cf12940b2854087e3016c1f8507985a20bda77dc29b254d34be14e90e488db0234048846c9a17023c048855899b3054c2824829a7be4fa207bc0f7016905ae076816a904720a428f882291271ae444946038c0619d249cc4a1099106961b88938819307241ca407f834a01fc77d80c898ef20cc0194c49a29e1dd2064d3dd06864f741aa807f034a19dc064827f042a453c94f4c45836e0e4a620c05b028122a645493c519b12f465e88c4898333abc03c48fd8b9223f25efc4b5077d0aa634b90e681bb4ba4697407f834a4f74154833517be4dd433b8799252e1a7c33686a101ba41e417b82f5229e04b4107872b00fe01e49fd905d03c523de47b834112752f7e9ee83430553181c154470785963b02154c7070a1603249ee81a50cee0aa461b92970d3e1a8462285b685530aa49ee81a50cee30dc3cc92970d3e19b4350907927f6453c03c872b00ff35c403f877285532df433b93750f3203249ee8bdf279e0aa25bed3dd15d52d1e31e93ef0c8d09c612d827095e7163c74647078c0e19dc9ba879927ba069463b8af303c644dc1ec93bf25ee494c5a3870695e731dc33b937501924f7494b86a127f64a52383caf3055331245978acd16fa306468582a903f61c1c92e4bdfa7ba4dd463b86770f322d1e35a92ef12d22d1c35c8c4117be29ec2e0862b04b6497489f861aa7fb1dcc03f872aa7f73abc6129060a7eb418403c52958cee1e6494a93f50c8d2bce35e8c4315e6))) (q (ReplayFast.packedGroup 6 0x1a5c281447f922a235c092890c82ef158c0bb43c3894a18621a2c98712560d144b242bd9db23ffa15ac2b52012115c7c042b588b2114c7bf40c3851230ba00ac2bb002a536c33d82bb06aa2adc06189d91d09030e15a8ab71b12030c0e684e5267236b42758e78856b030c15a42b9990e33f215ac6790cf650e2103c2bb06a9005633d82bb06aa081c00a80c30cf219ec15e82b5057646c464f83431c820f0c6d682b903ba0784417818b033206ec7428dd51ce614bc1ad84e51da90ae62d2803b1d0203cc15c8e8516da11d473c43c39c820234030847f037211c40ec818b03323a046ea8d3f01e6041c1e14ceda89e3b3a15cc5a50b663a2423b8ced0dae1e8493e82b899db3a240828703253a39e215cc6770cf2516c15c840907de39da55bc67b05760d0a42bc3cb093e4c9a103c2bb19da081c15e82bb04ce200c0c586790cf60d541a1813f10ae327a462c6bb1565215e0c691d71ba9081e00a803b0cee19e433d82bb04ce10241038d6d01d63adc2078ea707de11443fc86e7250a01c41278d56840f005415d80f3082633b4103803b0cf601c412783551cf1081e2098419081219dc33c82670db249a43fc845107de3a8a00ac207118a005455b841910ad2ade10382bb156e33b26bbc05d07ed2ade00a8207118a373c15d8267156e35dc22c867b1b3135de0799158956f03cc33b867900ba2ada00ac207118a373c33b867904ce0054a6f805d08120fdc2288d6d1ac303ac8ac4015802a23141038857081e3ada00ac2071ada099c0759159040e0aec00a8ced8cf60d541a18d60802b11441038dcf018619ec15d826719da00546bb84571b330d541a18e769aef19ec1aa83431cf9005635386790cf6197400a818b1005355e1aa8e8099db196c8d54015889240cc22680e3002a06042aa48c58576123633d8355068637d2103c645040d050e0298142840f355c13b8e01082611d46768ded057a0ad470a848d0dca381430a83af040e11444628494840f19dc33c83ef040e37843058199033e08dc6e58d7d1bd200e4083807325321b62372c0570cee19e4372448d84ee37b470a865b0c46355c700841308ea33b404682b5057637f41d68d771c0a12340368de90bde3732246c48d090e43926bbc453089e1854462c7a30b1a10ca246ce150cf638444628df9221a477c3f4848c918b19ec35888c5270d355e13b8e0899db09dc0798e0890af1024a6c88571d4d2ade914915893f30bfc40546ed80b6050a372c3b52935113e2299422840f19dc33c801b089d05d604694bb04fd030e33d82bb06aa19ec15d8343156e030c0798e808187008401381751c2e030c55b867b0cee4c2c6fa803b057a0aec133802f003211c433b86590cf219ec09f8d9903c2062c6b085a5012e3a0437687a90932102420c83f51ced05d607180c3021e04446ea867b0cee4c2c6fa8ab70042009c01682b5221a36b432b865f065a39cc11a8e210486079c37240c38042009c01686570cbe19ec32e82bd056a0aec1aa8343193e27e40908dad0186039c0ba81c1065a39cc11a94a506163882061c9f9156e0aec33d834306aa19dc9858df51d0203cc081802f003200b433c82b5040e0fd406149f9822e06e401080271c2e11c415d867b06860d546ea8ab71d0203cc0308103057a0ad40ec818b1c8234fc1e1cd771ce5030e23886770c8a183c1e180c30dae516c15c885788263a8a061c6770c1e11c4381878f10ae17ac32d865713f20bfc91280c30c6e1ad4676841324e533b633b867b18ce2a1c0ff8b4e90af17ac7588dcd1d850f0e2f58db4840f2adc01d8471020600bc00c802d0cee19e415a8267081201cc36b86d90dc21c0c8f287a9092a11441fb86450c1608dc1038dc71b72368c2f78db4840f081c7158e29253a114c71b84871c5d081e391803b00c219e412181e7040e33b475183cb0786215c3624ceda53a47b47588edb08a6121c7654c9f8cf60d541a18d8896db03cc6ab482f905e073255bc019057a0aeca71482f8cf219ec55b882f0a1a14545af482f956e19ec5b6882e956f19dc64f882f0a2233b40ff8ab6993f19dc33c850d0a2a327aa71d12d29b52db62888b6ca9c34aec24a54df8cee19e413f8dcf1155537654d827ea9b719ec1aa83431a51373e018801d1b9d536635386770cf20fbc02e846b076a0fd2a6bc0f328b60ae46fe54d5801e0ffaa69c36903820d92a68c1c30a9206120d2c1a512754dde9bb8936a99f19c44f54ee58b3e3b9407354cd898610344b854cb97622fe41b78c2897ff2ffc5db836f1859258e35c8962a99303fc04054c788c2151ca2854c589562cfa6c9c1370ada364aa61c49f0a22131a7dac25b0122023404780951f6a3e442158165110953062b583e708d952fe1f18bdaa97b023413f54bb802e00a410f53f38a564baa446c6b51119186621586190a7d3b9635080d901aa024404793f288bf025422f4ee3811a09f245ccee311723b841348ee4917309ac1368f0c916b15742ac488d911a22e4453886b116a2132794c0910c4d3c6678c86151e513c2e25585250a09395e0478e569dc73b8c785826f1e554a262b583e7251238eaa5cc5c5005e0b6c3118c1106d212240bf8446a96f02446084ff787da3fdaa5ac27b04fe03ec05954b38b92083471d54b18d6a3322a57c6b516a152b60ea94ab9cc225aaa54c0fd04bd) (q (ReplayFast.packedGroup 6 0xbfc6cc8e69045e3dbc9858f7106324602427c291189d053e7c0814f08ee385a0b8c7a90925053e7c08779029e3dc40d481b9036e06ec0b88f6a8ef303cc155462f80e600142004293881634720b8cf791eda3b24149830b02e1162607882ab801a3b7a13cc0f1073a0a242c482aa829f06e40a78f6a83e73dcc7b78f7504f209a451a414f83763de40de8f85036e3db4070814f046e08d44ec85eb05fe3e1c4ee870b0f96213a0a7c1bb1ef206dc7b6814f03e61de47b9414f801a053c0dc8f6a829f3b7c317814f1c2f06f47c2462f9dbe033c070823503da3dbc1268f750c5e3b7c1278f77049a0e9c7ba414f9efa13c40d482ff029e452c2018f8093b30384379477986d643ca2cdc56509c1079e278840482e3021c91c415185fe08d20a6d12d1dbd049e0808f74809f0a6454d823b1b323dba006cf7d009e3e1c0a889d91f0618d407e8db71ef605c47b8804f1f0e304c2cd91ef029a1e2c7b591bd024e0bfc00681e7045208fc0a8c6451ee900362258f6e801317ac7c08f7301120a647ba82a11f0e018c14180e501c203d423c86f925b21de48ca86330c6e18543588f7f1f0a168c29b85511eda3b241ad8172800f06c4031830b000e493c93d928d001a08ba003c0070012054270ac0f505060a7c7b88f73187e327c7b7925922ae15ea702cf6b1bab0c8c7bc4dcf88ea3df26e5c3a115c52b7e142826905562b7c9614dc789ca13c40af4205836606bc1024dbb88f23e02034c06901fe039a6dcc4131f0136d6044828f249d366612782431eee0c647b84d6d94de3b12038c06d1a9a352ca2580711ede00d40f6803d006629bc7bd4d57838e0562609c2851ee51f2611f81e7050e03d424584891f0a3dfc045847500ce1d4c6b6878b249646f49278229036606bc17f82059ed637147b640c38ea6019c7ba80f5049a00ec03a86d723c647940618f71050e079c56b82291f0e0bfc24584891f0a3dfc23e9401036606bc2728f6b1d523db2061c7531eea03d4126803b00ea1b843d486df242a1b5c8f18471040a17ac3918f87091612247c28f7f0116500427284f11ed652348ba83231eda3de40d680c28e473dd412680f505160ab42c4c2691ee5081623880f525223dfc2448f870017002c24c415f82be3daa0a6c1711ee20a1c07e806713b236dc7c18f7b075a0534225912f1ede00d40f3823f1f0211d407a91c70f2a1e143c5925b0e4646f4114830b040a3dca0a6c287048a0c147c091c70f121e2c8a591bd029a00341144171809e16247c3404f8c5205c47b587c9009e3dd23e4cdbb1ef6120c6ab89d91f0647bc3c591bd01fa095c040912d1ede006c3e482990c1608da3e4cd4d1a963dc497482950bde079c120822f1eee0c2c1d38f790a8f06ec971404f81fa44b407e8db71ef6355c241801d009e3dbc4ec80811f0610248f78f810f0a492c07a925b0f4a125424c8451056a169c7c290330c22304a0b8cf811f0e03f46db8f7b075a05c40dc8d57090635346a5875307fe1e243c587c9237a151c7ba92cf04ae049c7c18f6f05fe1a5c97183a5074e3de47bb829725f23dc419092d70cea13ec7c281b50d62446a2a3cf870906355c07e8db71ef60eb43a983ff24961e940dc89d901ea50247c18499056a16942d381db1f0a121c2cf89cf0a8e069a6b6d4011aaf13944ec8f8309d635b22cdc4e51aae166c6b6cf6b02e306e40b8459b89ca03f427584f11f063e1444184250b661ab42cd852d0ada39426abc4e501c6122c7c284e709e23e0c7b5842502b2343600c914e8fe703cc03a478f80a244ba3a9c4130822102c76f8f8311063dea2bdc269047e0ab2035cc3f1ee207b407a878f0f421de43a987f324961f2c24180670826126400585eb22763dcc14f913d1ef206c47b5806b04720c647bb406b84a20e74a1d400b8826120c3fd9291080a002c7bf857b00d63e123a0c2910e8133f6044926e993f08fc643cf6f1f0230fe56b844b1dbd2f662f7848324964a34200801123d92b5e07a8295048e104c5fb463588ea3e022d5cd4d1a961aa2035c4750b561fcc3c7924b0f421004a0483ab00220eb4228806b1ef516ae0d4828b01ea11d431986110b56100492587a52812126422885a52066273c0178f6d035a06ac7bc8f6b0646055a2d5cd4d1a960eac8199179228101ae2438091051611d4a2890330aa215343088f6d1b6606b40d58f6f1ef23dac0358f710bde08fc686406b80d606a407a829f0646039c4ef80fd1eee3b7c1288ad71ee5002e1d78f7f075a3dec002800b07560a2c07a847500ce1be495083fd0f521de439f8451093216ac31986350bd617bc7b88bd91f0a51442a68db31ede304e7558f7297b303d424c828b0b4e1ac47c18f7911060a7c76f913b185e09347b745ab88a20ebc7bf83ab0c2240cc2d58f8493bf1bc408b8f6d035a4bf47bc480ba99210246dd8f7b1efa3f242f783ad13be202c17f812697a317bc1d68483080d08160f48269040a4b0c71c92448d9b1b3428445fb8bf6463a5e5cbcb1eb6104c8804bcb8816103c7b24bc785ea46045cfc05902792e765cf8c1306de2f2a5c7cbc7187e0dbc6074b8997122e741bb8bd897130dcc1b88b8897172e7c1b9837117152ade0d2907712d906960d2894c92cb2e3c5e8492b965e2c8428d8b0a922b1ad446bc6bb164120be9bb89988c334f7c723450382aa) (ReplayFast.packedGroup 6 0x3e14150823d01ce0b5c09084bb096e4f2a0a8c1611efa03040108027005a053c0a8829f1d1208d417f82d7024212ec25b83b108e2120407393cb1f090ec60608f6b0356021c30181032471054674485eb1ef217f47c385f902a23df42418f73073b3df40608f6b010e06ac081860324f613ac7c184f11f0a018c950837f25b24654699837903160e6c31841519efa3e1c24180c11ed606ac04380630c06040c017802d029e0bfc0a88f750b1208d496c86f901ca3dcc8ca92dd06b605cc29b862325ca3dfc1d791cf080e05bc7c241e783ce3dd2153c2a700e90e3e12389f9054f000c1144151853200b40a841f3a4f6053617f823881833df4060839d1f0e0a847b883b11ee60064068829d1eea053421a82ff029e0574060839d1f0e0a847b88f7303d6180c00c80d1053a3dd40a68065022e3db41518f7906b6162408c836b071e021c08d8103005a35346a581f307a205cc38b91f90e7e0a9c40c848104ce3e1410e84fd18050f46060839d1f0e0a847b8829d1eea180c0328589071e045c7b6808707a218d496c43d18a6e03041ce8f87053a0a8c08c811706d63db47bc8f7306b600640688f7505423dc40a681f303d6180c8968edf01ca00bc016925b0efe206413282670c22087497285d70bce3dfc7bd83af0856103c01e83d0829b091c0a643b181820e747c382a11ee2019408b8f6d05463de47b9835b03d60a747ba8589071e03940438603020600bc394928d24b64654927826502e611ec30883b0873b03041ce8f7505323dc4032838f022e3db40438603085a36ec74492d8885b045c7b680c1073a3dd414d8f791ee60d6c14c8f7103d60e3c0728603020600bc92d919504ca05cc3088615076314dc9728f7e873b3df408b8f6d01820ec47b8829f1ef20e3c043842d1dbe0184241802d0232046c23e84851eee0e748d68f80890b046408d802d063239f411c447d9a9a352c1288f77063208e42ff944c885b03040688d4287630ec464f8f7c87630e3c08b8f6d010e0ec47c284851efa0ece2c485ef24c2321a1d8cdbb0b120aac1c78065022e3db40438603249e053c7be85ef17b212a420a82ff17023e0a1c7c0c101ca034408b8f6d0042009c0d781ad1f0a3de465c800d221a0a7c7c38edf1eea3dc47be822f95ae3e02060cf7d01823e1c1d980270042053c11780e70c023dc430180e9001a3b5c3a98bf71dbd03061d980270042053c11780e701d203047bc86011ee2019408b8f6d010e046c08c86031a9a352c216861108fa3dfc1c783070cea533c7b982ff03d610d4394928d24b61634927826502ce0ec21c7c14f022e0464060838f1ef111f630f838f0ce910b611780c11ef2046c08c8d4d1a9617ec9f543b39efa009c010814f045e039c0608f790c023dc41d98f87193e3dd40348edf04923ddc18b83a115dd0ece3008f710c8a3dd412382aa871f0c9c4f5422f81823de43008f7100ca045c7b681190c0611c4744822f1efa0e3c7c3848b09123e047c28f7f035e1d4c23e842c871f3dcc64f8f7510163b7c1248f7706d20e3a117cf7d1f0218047b88e891ee611c40608f7900ca045c7b680870c06040c0a7822f1f0e122c2448f851efe06bc15392a123f246f48e78d6b086908be0f58471022e3db4301801923da17bc3988cfd25ba06bc1178f85075e0c362438f7e845f11c406984010ff63b7c204807c8183045c7b68103045e0c348fc80c1091612241d98f84818308bc08d81191a9a352c2fd822f1d12045c7b686011ee20c1c060864287673dfc8e7835b1ee50ec63088437075e3df2060c0650c2203047b9430d9d12045c7b681ad0c023dc403280870c060a9c183cdcf1f0108be7448f87022e3db40d686011ee2019404386030de636ec950924f237a492c75484e51efa17bc5e89127080e3dec204801107660ec41178301061a0c1c96d86c91dbe201c20a869d13853aa608b8f6d010e180c0d686011ee201946dd92a1237a3aa4758c5ef1ef93aa63008f71029e3dcc8d382ff02b91bce0a786f30d261a540ae46f38bd63e1c08b8f6d035a0db43008f7100ca021c08d81190c06040c0178019005a35346a586750b96170c7b9836b03d60d6c379881904ca099c30a8f7f1b760a9c67e91f902e6087429b8f6f228207f47c286b1181d1bce043860324b636ec96c4601822e3db4043811b0232180c0a78d4d1a961bcc17f832306323de47bb81ad1efa019c71c86011f0e120c7b98e8925420dfc1bc839b073a4b8c7ba4e898ef23e0273ecd4b1a9a053c0ae8e178d265132301ce170c063e1a71cc02d046d385e1488f728de700b411a46039c2e0a0c01686f28c0318043014e179ee20a347b94cf98b4e11dc5b64cf7829e0562627c6151ee52e3616a8cf719f128d603984131ef907867bc81b51f0a04047bc81b11ed606b47b68117029e277c1d3831302b207841b2858f072527e612393e893b30e9c7bb4397829e079e1d08396809f013c0da8f79074a053c6a68d4b25c5013e20987790906019c1488089054e1f3c37c914b0dae4b744ec81e70bde3dc454d930f1ede0bfc01d8075009e3dac27894d51719079e0448291090627640338779254246f437c92dd0826053c92681e7080a3dac272804f1ee227e40ae49d980ce1de495091bd0df24b74209814f1a9a17ac92687fb03ce10140088f6b09ca05640ae82d70236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea400541e19efa0084152800d1dbe053c89d8f6f0076093415586df242a1c8c11b81e720bd013e142822480433dd47b98f7d047a003476f8f81009e3dfc948878b237a07840108f71051a469c92c82ad02160bfc1248f6b00d3277c7bb402183c23df411e800d1dbe3e040278f7f25221e142c68021029e01b496b829910f201a436186211d423e1c04782910c2a20447b6810b02ce22120f0c04f1efe3df40068edf1f02104c010814f03c23dc496b829920be01a436186210c1651747c341e1847a003476f92910f1646f43c2925b03d60a3492c810b049219147bb8f8703c2213c14d92ec82bf0bfc185815e855b11d40068edf08261de4030828d23fa09247bb83a11ef207841858db5251a469a027cf7d0c8a3e1c7c08d4d1a961aa40068edf1ee6013c7c284750ef208f4a638dcd1ef500867be823d001a3b7c23885ab00420d643228f871f020ab47b894dd0c16181c1cb8f7f090e3e140278f72872f003476f84130ef2053c948924b0f4a126422784950b4a3dec22883ef0ada077a156c26708e2003476f8f73009e07ac15643598576008611e8471001a3b7c3228c251f0e3e043bc841306b21b446e991ed1ee20c6c7b7803b1ba20aac36b91e325223dfc24380211f090d660068edf184a0d647b8831b1ede093c4ec4359801a3b7c12489d886372a6c9648607286d0c363038a9a855b1d047c286150619008627880211ed50aae20987f2854f10742d38d510fe508f611e8f710c8a3ac47c3423d9f0217ac7b9814f0c8a3e1c148829920be3df40068edf08e24b5c3bc8413009e3e1424386271efe0ebc30a823d29ba309211ec00d1dbe2a6c7b7803b053208dc0f2930f00c235346a5940f1d420aec11e8d99049e3dac7bb87950636153c7b6423d950a2954523860d23e108be0fa8236844b09a41564205800e33da0f9c47508162dfa061cf7d1ee207cc7b780c31f0e2b5c15541f3850e019c3bc847101a6001c0a78c3f1f0e12242458f7f1f0a022c1d7875303e64a843e7924f237a1b5c92583ff1b8e139c17f8f83054e368476f41f3800e053c0d98f6b001a008476f94010f164b748de86e1029a0a9a061c2a501ca053c3e480c31dbd079e7c384891efe122c7c28753075e022c0f280670ef211c4003814f044a07b47b78f73050a09a40f392a1249e4aa439f924b1d560ffc20086171b8e13bc27684f110ee3dac1ac8dd483cf08140d981b51c090626126812682df091c2c4928500ed053617f8156818317142f44069854217f482f4021800e053c68a400985323df411b85eb0bfa3e1c6dd8e891b99001e7be86351f0200247448f7d001a1d4c76f800725ba1b8403b40079efa1d4c0038f87047a3e140a6848b00d23db4017940107fe3dfc1d68551088e3dec23085aa8013001c7c380091ee208f47c28021004e00346978edf048e3dd2003c007047a3e1401080c11eea3e040a680091ee2180c7be85ef004e43943a98487224e3dfc3c587cb189e18ca060cf7d00123dc4006822f1dbd001e0a680091ee23df40608f6b0c063a240b78f870bde001c7bc829b1eea38547c0416f829a00247b880c11ed6180c08182a31ef23dcc0d8830b1acd05367448f7d01823dac2758f8309ca00247b8823d1f0a0084013814d03623de400685b3072e3b7c7c3816f1f022b5c7ba90e5074a47a20b7c0e5226905360048f711efa07cc7bc814d05360a8c7ba8f731f0e02240f585ef193e480a0a6c4e502de03047b580091ee206241828f7705fe07cc7bc8f7d09d63e0c0318603029e493c94283b10766079c930824702990ece0048f710c0633f47b943b1844e0fec03b82aa831303047b58603020606220f9c0c11ed600247b8860302060c2c0c4c263247105360a68f6e82df08f47c280691eda0084013814f01163dfc24385512796039a004c16f01823dac1d8829f1ef206c40348f6d023e04746a68d4b1c2e00220b7c23d1f0a0ec47b982a11f0e022430182991eea16240608f6b00c60a7c7bc81b10df206241d980e5020600b40a7816f03e50ece0348f6d1efa14dc2a888111efd0ec60348f6d023e00bc00c8021004e00b46a68d4b046a08dc2fc8ba2873b121ca0642d98b4a124a14ec5eb046d08f61318e890479098e0448f72847b03047b5860303663df427881031d8d05466f586af080d01a6034823c829b1b2c76f406982a23e1c0a68f7101823dac0d580871efa180c0818027029e0a7474482d900d23b7c7c0826308ea3ddc89292391f0a0bfc1858dcb1ef10b660a88f8701823dac0d580871efa018c30184710912122c37c8f7f1f0a3e0496e83af09e21d4c1ff423d81823dac0a68f71073a0c2c7bc82ff1eea08f40b0802f00320084013814f07320b644f5439d9efa18d47ba858907610e5e2459134847b16240a88f87029a3dc40608f6b1efa0a8c7bc8f73061618d41ce4151829a3dc40608f6b0356021c7be8483072e05440a68f7101823dac14d8f7906163a2411e41519d123df4241814d1ee203047b581ab010e05441cbc3b31ee905460608f6b029a3dc411e83051eee0c2c7bc8151072d08f67be8483076105467be848301823dac0d580870c06040c17f8e89247105360168151029a16249698f74829b05840a8823d005a0f4414f8f731ef205341ce43d182a238e211ecf7d01820084013802d029e11c424184811f0e) (ReplayFast.packedGroup 6 0x1cc602b83b508c60fca14ac551228108b614a822c8e5b199497f4127824e2f2c20a8411081a3d62093c1270e5a106c20b8f5e8e5b43f420e8f56824f049c87f47299e8a43a237ec5bb0a221bf2391c56d17b51bf637e91688e2f08c40fb47078b7617d237fc3cb273e1bf68c687b0824f049c88144cb824a132a2f7c5db108218f2241c4a302ad08b624185ef04591be6a3b86748de7183403f46db8db6145c4c546db92e214444b946d58ad6136a368c4ad0fee14942c793168d87170c59f46b18a0a043c5a046af84760a7c1b2463d858e0ba2117c32d065e0a7c11746378b7610ea31ac4ab1c86136c02d83f3005e0ee41da84ff0a0a071c8dc815725c201e4826463385962bd2318c2c90ffd187e02183cf0f02026230dc2010c2f1f4c3ab86038fc6176a038c0710cde50ba300c27d043517fe38486268b5713dc8ba4589891637cc9f54549858e2e82286c5c500e113be2fe942a83c3121c0f044ed8302061c0e18552892b2284812444f889e125454744a9803600b409e44959502113c1e28a82890b04cc09685cc88fb016c673446185e63b42227ca7f150110de07c80b6886b04949b1442d820e1bf2202c2ab08ea487a200c3cb264d0fa608a938a87a352e4695928a861f0c3c36a85f486bb186c3b5835c87670b2c38393a88763387c10985e8872f04440c1438f82224d6a1acc0f9064b014c059432183fe287218ecea1181503360668e6505f50c1e33d93e5151619d2156cb85172d0a764548cfa8533195c33086a88523174c0384279805a006410e4265963a094a131c63d1a3108f674d873284574f9417d422987d24b32112d435281d081616582f51c8e08440a9803283e707fc7c641e78596503c1a6941107520cac02c914883c30ed497241a58a52141a036c09100da0a849e3419b8122121c8244189996e15e466b416f836e51ea0b3c15f136a265c28689a282bf057c9bd898e82bf146c9ab414f8cca19cc196414d81c208da094c2bb0751049e5e584191ec101a6036806882170b1c100948704b64c8c0c682e8819b0f6c1f684d926cd030e1ee945e814b1bfc09440778782177a038c4410c4d013e108813905f500d633886630655008623b81b50f9d003615190ee8017118c50940098222501a003c1a5156e0dcc1bb894e8007015c82e40018002002c0808c131ee90006183800b019a032c0068edf000e35346a5800100063dc40108035062a0c741928f7704a2093c7ba8f6f03da01a40048f7a806b002c0068edf233606247b7402180ee1b7c90a86d723c600040018f71006a3dd4010831d064a3df40388f6f1ee6002c074804e80e3002c76b80d1019a032c0038d4d1a9607b40348f7b053a07ca010c00b00ee1b5c39b800100063dc401a8f7501d203440068edf029e3dcc010919b1edd00860f48ade800701c400580e9006a3dd4001839b0db601c403b4003806a3dd4038800100423dac005800d1dbe098c00181b31f0a3b5c03b86d723ca3df456b8f8715c60bfc21a8f7280ef002c76b80e9001a3b7c03b87531ef9000e01a8f7500e200847b5800b01d2003476f80610f9e493c90092770dae4a34001807704560fec7be40718016003476f8247024d000600080351ee90006000800d1dbe0294126824700e23dbc0f68f70814b002c074800d1dbe00847b58f79036202949218f70814b00040068edf014a00ec7b781ed0016034411a40a580423dac7bc81b1001a3b7c030800b01d2098c9004071801603440068edf048e08d47b8406b8b660e72034c1ed1ad9000617f80211ed63de40d8800b01d2003476f80611f02098c3e792390dae000451a40358202002a010c00b02023df410284e5006a1b5c8f180691eea00847b88287001a3b7c12391e5000e053c7c0847507fe00440a6822880d300346dc8ede806b001c0a78157001a3b7c7ba80211ee2091c10284e5001603a417f80351f0a13dc7c1841500ed00d6143800d1dbe091c00584811dae1d4c155838f000a360c39840219eea081400580e90196003476f8007029e055c34b831906423ddc12880210dae01c2010cf7d1eea053c00381570642081434b84e51a9a352c01a85eb0bf2008433a84fb1f0900d60a7800702ae0c647bb83231ef2002c068913b1ede003413c8ede804312048f1800b001a3b7c20284131dad002e7be8f811ee6002c7b8800d1dbe0084123828708ea162420991fd0bd62b5c7c380c303d600d47bc82a300d201ac7b58d63011e02447b68f7f075e4fac0b786110e761e4c1328167086d01ae003814f1a9a352c0d581b31eda3e14354819b0a92060a034c00b1ee2022423a800d1dbe104c0108287048e162403091fe806b002c7b881eb011211d40068edf0826008414382470b120184003814f006a493c5cd928d09ca057c114403588ea003476f84130042002c7b88287048e001c0a781b11ed600d4114873123ca1b5c4fc800502b213946c1403583623dac0058f7105fe0c04034400b8042002c150872c80173e04010800d1dbe053c6a68d4b1efa11d40f085eb0bfa17fc2fc8f870516002c01a824d04a23dbc7bb806b23f64c7c18c86370c663de41888f6b0c221ac433a81b11f0a042c7bf84870a9a029201ac589001a3b7c1558035000a00f401d87fb1ef63dbc3c585e703da48545dc821c801711d40068edf0826162436b86e123c6)) (q (ReplayFast.packedGroup 6 0x12b433a50eb9196253a1c6c6791d862e8a1c5c38b071a039a874c49b04fd1f8e00e87e2a1cb0bdc7e48bc694fb1ad435e8a7ca1c70b2c18b8159021e0bda870c51711fd404e09c90129f0309ec7c0827ca18719bc2844a8f8ffe2a3a83bd46509b941963ff8525151f0fcc547505d934a14444cc5049934a14544db500986564024197503f83ae039a81bc111030d40b61a6942096ff1a7c5bf5025978e12a40a98cb69087163c4215013826231da804c38902b13f26087832e8f171e2c5f14fc38712039a7e0c4b51e193efe088813c9f770e0c6314fb7837646740ed4f8b8aca3e2a7d3c525151d3e2e29285b698af15e42bb858118ad3d6609b8f5925d53e1e35a8f858d7a30725f5c6b517d52efe2b78bbe976f2edc8194f8385923de612d8f789f03015410f410b8b7a042c2ed4f7f8d7625da7bec5650cf237ca3e1c165094a1f0a7bdc2c524253de621584a502ca4e442a24f7780ba3b0a7bacf4506d106460c885448f871f0c30e493d927a0d0447c4f738fa21f949b44f7189563c327b7c121045231da7b6c2ed1ad912c62708d83096212bc108820b18ed3dae2fe85f728fd3d86163935888af115c7b0845508a63efa7b0d0e108b23f02622d143043d115e7e190eb08ae438a0d3cc45034d34ae2708d2b095614ca7acc1370ce646fa494c92911b93d5e25482fa9e8b060c1cb82791c9920ce07d80b68beb18a42fa4829906620a265bc833196d12e641984b8806720cc01942a990660aa25bfc83316fd1cde4198736931b20cc4c645ff906617fa115c83304550ec641983b0833720cc0cd4205906608121f4c83307d1173641985cc9e1b20cc832448590661212066c83301990c1e4198306876720cc1d942639066098a001c833000535b64198d6c9e0720cc8bb400d9066003230cc8330c312e8e4198ba29c3f20cc70f4ee590663b920e9c83303a53bee419941498c720cc63142b390660aca697c8331a5d3b7e419905c9db720cc7db4633906618ca1c1c8330705328e4198ca29db320cc9f24ed790664d9a76ac83327bd3b4641993308fc720cc3f14ecb90664392764c8332219379e4198de69c2720cc7094cb9906632e2763c83322dd3b16419911881cf20cc0734ec39066442a75ec7df0be924a609289289d630b248e14ea9816e03ec3234e9b8cf637ca744c317285136966d28556963f16f431847ab8f562c7a73ec33b12792efe0578fa7034e10a45df4e719a46183a732c647002a4442138c27122c53946057827e84e309c43ed47f185921a143f84e39885639ea718c1250dda000270dc833285e05fc71a84410bfe189465c80a125352b6656c86269c2f0fb48b884e098cf31445958c669c2b1c2433a4e058abe20941de870990661c226f5c3d70da9151e1d285469bb320cc09993e09bab043c0ac4dd3881e42aa1e7c3ad079d37462b285309b9f084c1404dcd8ace457a6c1cd8305f5372e09b8e0b0ce64c526e3c1371c1619cc26e4dbb847e347a6d3cda705f536e609e82fa9b6b3c0c1858f5484eb025413a47d58faa1c6a6d3c67325d5368609b93149b3315746f94d878abe39426c1c67309c135ae05782809acf04dc98a8d638ce60bda6a8c2451e1935361e586fc9a9715942db4d43849a3c9a085c7d10fb61d943a4875f021534ee25689449a5715b42714d198c7e51a268ac4550ff133f635a85a899f735d46e44cf78c2a430a677c0cb00f909c63a482708a9b025400043bb8a9a121c1dd4ce986ca0e4a66bc0d51cae0e5265bc6970a0a49543358673055119fe341867e993f11cc22a84932576026a450c52b0aca138a414d10b09c10aa6154882889731a8433a8033897612e40194495914212547c584592059321e23c84988ddb4bc437685e898c3119c6f04c5d8c4e12243114c55852637646d34a5b810e296a627c413260530ee61d8cee987f15dc2ba8c5a9827460c34e48118fd22042601c45b14b22fde0fe81ff15a52f6e02883f692871ad44d249419282252c288894297b345340a54bd181120a149274bcb96f225e2432c9d91d7a500221dc3cb10ca10ea2a7c54f2412534426e4bb988d64b442344bb79c0e4cca5d0c5c50c1d2e5e24491d8971f16ec81b4b89896204ea08fc18726fa047c2844b81838606125bfd3df0066174c8264b3f802e515a281c5970a052bd677d839495e70a8c1ca4ae3827e1ffc09d4adf8ce219bc56bc153024115060b284a106bf15041af429f829e0a7c396498d81ae4f7c4c64ab7a2ce1bb24c6c697234a1862496c98d024a24b2547c4ab1d212a16906917a9507265c4758125126907ce16381f295034d245794a7f97122e3a276c4ed0ab1295608e81868cff1a1433f8bb6946b22a46744a1d8cf253124efc55d284d05e6016817882d706b40b549d988f648b24c5c56705310a4e23a829292e715ac9d3494f84fa4ff2442c0eb288521e615d827a909f0a6c8ef481989ce500a408c55f1c350d660cf8358871f065c1c7480b810a4cea3ffc4ab28cd1fee046948a8fe706fc8da47e38056404a3e5c4b31a751f260338d868f2b121c7dd478b85ae39c23c0c48b24ad05e600c817888b70b7422d47798cf64c6a3b5c6a1207d037633f80dc8db71a5c718450f8db6143a2bccc5518c215e462e45878b0e12423a9c0f91bc11d0607c92b28e6f01648bf414b8356052a399c26b28a9) (q (ReplayFast.packedGroup 6 0x466a67bd0511f5609b48434223844609141238f2c8447088c85a8cf7218d088e1248222a03b407479284111e41407620a841d215d1e7e3cf8dd39ba609141248f3a9ba73c9c12890928607413c793430186060c049f7901c86030c14180901e86070c0c8534a1b907e003470149ab81e2091c50d49959ba64a0a4c2c995137626ac9518984a3374e6c1fa50ffa592466c1d450b1805e007409e504fa15a103c858500f81a203840ed4f3fa5c20b2c9b24f2b85961a54195838905961a5487f4c579e060ed410783f4987f09441278249209d15e662b8579187e319230ad00f22c5088e1118f3f0c2a3caa854c3ef22be119c13e5091929e1aa2842c2491ba7374c20c84132151374e6e990ae9dd300e401b80009dcf3b9c775840b1dd135a68428d6921213c8e799840b1e693c6678c8f22a0571064207902aa723253c1d4538b80b6017417e53879f6e0ea2309c34d1cae184a91dd22329524b6c6c150df8f221ddc20587828e531ca486f923b1e91144e4da851313453b5e1a68ed71c9a184a9bdd22329520bf29bbd22329524b6c17d867309bd46be964895d05ea46bc17e53698ce20efa9b3d01305ed437e86f840b1e8549c60729270a6cb0bd417b805922513d363508f4ca6c7387c76a904c998353041f38cc0a6bb1ad454a535b96024b928b5d28929820f9c2b593f908de015441494b30162034c972916a97df159c618858317dd30c661888aea6af12b447183b50ab14cee76085cd17450a9e23b82a699e33a7c6784bbfa2f64abc0918bbea41f49243ad4f4d8cee483a288cca90a2233227a3d3f91b060fb476b4f2d9e8e3d3430a8f2c8457082c11552418b7a527a77ec3e71b0d0e5e1b494d3072d238e2568efd24812386470851111c50ec610983e307611306260903a92fb25f428b896e91bb238c28b88dca66307fc43340df81be01fa993c2e30c9a1a7298dc667247314d491c530f87b63b62981c135025e387a97fd30f2856191a8bfc24722fd4bf6350855d22bd430612390c0a5f348c476f8cb2a5db096c31593688c63128431852e98d6a308a973c667247147ee34984ab0a4a47ea971c67b252d49462958b31966222828d3ce3b2982469c94443b1a02a0ec42f48671009d430e33190c2a4131a848bc4c8781ea321a399c0eb0e650c6e15d831a9f43364c9044d679b26359a782c69f1b99371e2b68dc682f300bc0bc4973895e25ca0d3d25100324cdc35286a30d42012c02681a69737019c5cd430f8d1e0c3a03dc06500f50c861a38320876719ec1d94bc785962f1a153c0f3054d0d9e1b683668f9719bc3e54405882610122bdc2850af5074e29481d29327264c4e143b19e0a0ec2631cfa118c54b86a16907902b5255609b929292a7254c2888954a5af02b402d846ea4fb19cc177927ca2333a0c03c4145a2021124071814522314b4e53792d180b60fda885c0e322154b0e33d804f25cd4ace34992b2a57715ac8af52b38956149c5a052a1a4ee211a94cc51d13314a4635a905c97db0f241e38bec9e1b19ec25587f70ffe04c478649438a2e250a926cd931b97372c9268e0aa51b395c166928102623dc266bc0d719ad456e350915b09663c3261ac1f905e630d42ef528b80f207860f08508a4fb25cc167901304523b6293bc3e507aa404c76193f2a4e7136c27184af20252efe1e08bbe996b45ec65a49b1a76a26c292cc56d24b1482609b8dcb262a085c9044f598a5607547ac4ea584ee3a92527c52b1cfe3a2c4ef920107aa112228dca530a36293a937c5271c8946763ba8d8ea2ff0a1c4f84cbd87ca01642714c3ba2f6530c65e47598eb230ea5ced17f10f12e2e5c58b9c9d9b05947664bb38d022eca660c66f233a387a0c4c1890aee330292cc137272d495e656851b19e93dd61668f749b7300c4017801d043a36e26b3c1371ace0bdc926c3e507aa3b62921d36511e10dbe5d68c2306de2fca91cc67305a22d02916cbc30a362ec2914c2f505fa04cc76c4dd99bb23b6417b5225868225325cfc2f505ee09e45cf4f57859e3d5a5d9c6830d0a2eca90fc6bb19e148368bf827a90e704944395209841e3b0a901c3ed07b631da900d1011cb547fe0918194a3fb165c7c54f718cf23dc28fdc6b10fed47c609f8000a3df049400051ed870a4cd28f4c55d09d9479635a86bb1785477e35d8ab8a3af1ad45344d57821e355a8e7c4df1052470e2b2853295db1af435d8aec8227044c09e51bf814e11aa8dec4b719b10e361ed838ca36b3b0c26d51ad81a602c28d5c6b51215469e2e385c92025460e33186710cd219bc33b822f021e056407081c523050e362e183ed0719140e25585250a0546968758078a33b04bc98a51738cee1a7c2e29172a31f4f6c311518d8c7647628c1c5c9046e00d266cc69719b107060e08af2a2ff4afc13e5177a81e50440988ec4a1e71a5c25590f2a2df0fb470f516986aa0cba8acc1590659268635e935c9307239c4c180951239264e4d08992a2af1a8c6e649a18a2226828a6c9b10a362642651c3d5194545262ae86a8a27b00c400e821ca24f1ad4892c6bb19e9446e2558508987730ec66a5119a482121c880510da5de0ca2885cd87287e4902881c2cb069a503ca1b832aa20312b42af84ed0222156287fd0e3065d32165148b25012a321287ed4a3126143ce33c86750d4a1372877c6790d42) (ReplayFast.packedGroup 6 0x36c9bb91c3247508b6807823481b708b4309830107420bcc26680db0a16144c2b292eb09c6346633584af00ba15e66cb83f2899b083c2f382170af1036e11683a105da0bcc309834d060219ec3078d3b00ba13346f980db041648ac15d915f1d864cdc0ad83d71ede191c7448d1882b7284c03c827d233e4afa06dc301045a0d3430983a11a7601743078279273a031c0ad85cd08a231fc6cb80db0e8a1d2c9108187240e1c9c3cb8739051a06ac29985a50f061e4433084750c0a1b3c32292050ee5133630786a50ad61334804939c9a77330c180822d07420bcc6c382ed0c260d3419a867b1ac61384258866b1b2e34ec6f9849d1b0626f45e589c71396252c4af89ad11d616f4344905a9b0719fc34e88090fa63bfc35a89bf12464f044c44d3b86d247b469d4d63860215947b1495d83da25724a1c38f25f50e861d08cc28f3b3cac6d543a1860208b433d8d631b0621e428985651be6424c28583a1246a1e721d0c6a107420ed45099141115d0e8675983a100f11e761e08d971f72250c49089bd11d6261c0fe80951dc210743ce4d839ac60c046c184d705f619b4780454382ca150a6c1cd63045a0c043cb8d971dae360c78ac75305c13b5e6cb801b00622f7476b84d92469360e6b18301202a08b430992030f2e457c116860f06021e5c6cb8d631f720d3426c82fb0cce19c46c1895d92ba13bc3234d838c0a19146a18f149ac70c041168d83003600c476b834d0cf6049c29984d51eb637cc6b1922b05c2457c2268325233e01e26b1c67b060208b46c1801b00623b5c09384d51be614cc7ad8d630d4211344658eb29ac7360c0188301045a006c76b8d63024d40262fd8e029e5717242f44d83860219ec79582e1024e14cc2b28f5b06b2360a795cf2b1ec714cc0934f2b845a0c043098dab0cf615946c181391eb602e47958d950e7a1ddc395874b04da2bf41e38b229eb7437c8884f2b8172365439e872b0e9609b48c94eff8d3a20243e98efe9b5717a433885c71b553c0618084d389a6457a77fc6b515822b2c59e8a949b57404c17d4d6386022de626a915e90033d442058f528af33b0c8e7422da6f608b21dfd38b01220ed482a422d877e1a7c180867b045a503c17a82fd0ce6199c3388df31ac61364060860f0c721812116c3bf060219ec6f9822d00ba136417b883705a20b3c76c8f0307b639c2116c301077e1a7c6ca867b1be614cc7ad813105e2133c400822d106e21f42bc86070d3115e69fb860e845b1a7c6ca85331eb604e4289922b07360bfc2cc8b79296e181c8bb8ec50756049c11685790c8a42fa5bcc0c71dfd200633d8df305761b1c40043bf86020efc5bc82f50aca19b48af4d638cf646bca4083a897273d8c78e4b799ac620dc18083bf0aca2de402e8b93215601749ce8dab10a23caa5c9c4d721520bdc336923496f30efc6b183010aca2de478092e11726330a49ec93d12f12e4e87f885120122654394908521c20c1436acb9320561b52870d1d714cd40262b29009227a437c91a500983c64024915844ca013232c6ca4f2ba45630c2780c301282204c416583bf0aca3c0491a86070cc23b148044f019ac650dc77fcf2b0c1d3b168cb8a9b07512c5658a8b2e9797268c4d6858113950efe18083bf05ea0bf43368bcb107b13648af46d59e023bfa1dfc3010a66144c3cb8d971ac643842f3922b1eb604c41df8ec5024e20f21dfc3010a66144c3cb90e1246a179c7ad84cf0bc61b541df422d8b32049c2bc90f1220a3da488390b3049208b2870c3010a66144c3cb8d971ac644f45e590cd80ba0fca5e5c533209d20f672b883c8a27144c5e550ab841e0f6c82a5085932a09148428f351f2a102c79950a980ba135c6d54d639ac621e2849d0e1121141a615d812903764f8c0ed4d639ac6024483482bb02524a940eb800d0c8d41a66b18301041608440489055076a3b0c29986d59cfe1b548a98eaea0ab3b649b34d6384160c0415d883f02523d946ca81d70cda483417b8d631ae93d960dd900f22a6379c13e4d6387ae404a5bccd6309c1144e5bc85129eb7358c26f4f259eb63bb422c8f649e3f3c7c792841b21553c7e20e84171e3d3d9e31c86469ec7426c209909e9ebb4d745494f3f9eba3d9c7b1489d8c461894048870886034cfc180431ba3822222180c89d06363d5ca07867b0a62143c3cb8301074e3cfc6a1850f198623bc7d180f90162015c0934f3f847208d4303900f198644448544301863614c4287889d1eae503c79f82fd10a20c047d183a9265e1e7c4774301a81e0e948d783009e2b3e8c8d14d439a86486c78a824720d1350e8498d4320a9420602d8112a0ff3c54840841320fd2be657c8af6a18f0bbc02d8db907e942d68d58908a14f016c1fa489d90f20c6ea54831b0a62183c2f3904e86370c6c32390a705da14c444e850f0f2e19ec30385fb04f236e425e9221215f330c854c3ef024d429e298889d06360ea40dd86470546429ca0892810731429e287805909523cb410e81270c0e465c3cf8862913b14c418d82130a1e1e5c44e504f824e330a18dc3a7074a0c6c79f83290a62143c180c3011732252a4d5cee9203e0a1c4d5501fa19a434a613c1271135227666190a9024d226e7bf8c2690fb01648a186750e6e171c10e486395121ad4543483d913a226443e8863107a3ed444d4f2d8bce)))) (q (q (ReplayFast.packedGroup 6 0x3b2c2844305848a0adc15f883701ce06e406d867b027204c41828ecb09561424283866709aa48d41d04305874a09161228535060a2de4a08430580f60ea41828fb6864728e44c0430580f6036c12285352502222402c84d5251a48d4307424580f60ea40dd81db0196454c06d867b048a503ca08822505961a5c1c08daf060a44a40a98323095651fc70291f2860b1a5c19781ed196d091603d83a90376403c122839886071c4483c8156848b01ec1d481bb22a6403c6f380db059a4a04444870f07d648d4a4185e7060a0c0c493855f0b3e113c122896f127a0dec64e424586623c7c12282471e92105c7a1444f8a2623e2181c79f06063d72182c1bb0a0e27ac2a89146860723e4479849506060c1481043eb80f60c1a1bdc97512f615dc4bb433186620dec20d841d21950dee79c84171e650cc680f8f3a860f2224940805901b619ec323860f0bee1a4c946811280f701ec0ea833106f601ec06d83eb0a6a04dc335931507ae389c33486610c260e8c1d38079254a0c1a1f5c955124e1e5a1bdc33124a601ea198c07b00fe01ec19883ef01b6138c29293ac866301ec82780db0662075429a43318956368203dc3a700f50af65a0802f28150786741802f089905ae2cb85951d8d04ae02e919a80f704ac03d82f3069a036c0b582170426179c0f0866b0cc21a941d182bd005e2a2c8d6846e857b1bc45a086cd250d078606d861300f60bb40b582f30256392c2f38213041e085c1a6867b1b9a0dec9439221201e454c32386430c220784898859d0a0d07861d19305124e4a1c27280cf01d203e42cf81270a0e371415e81e110c62be41238faf04d6422a0f0cef91e0e3c9c7978eed06623d520b5c16b19860e8c03c92a528d2437a0b5c12b0c1e01ec176834d01b619ec8888d970d5214d44ae844f096e1bc428381bd0f9504ae03d812b03ae4afc1d182f303c24cdc39387730e5e1c54395818d02d61d2a0f0c07b03c2179c095915f0b6a413a0f0c3a300f60bb406d867b03c20fac35093f487d7183c03d82ed0c26036c33d83eb00f604ac1a682790de2036c0eb867b22be167427ac5b50a0d12ce65c864686f7170c185412b825601ec176861301b619ec8079153096614d4493879706f6085c10785e30616134a1bdc79700f612cc17982ed0c260d3406d867b0c1e0dec1f5c20b0422380c2fb830a86f70fbc98f83a3073609e421b86f107d6330c181837b048e407a259c2f305da184c06d84b3042e083c2f185e710521a9450e84d38c86191a259c0db09560bcc176834d0cf6183c349844f274a1384961922b02b5113e35285fb0c8d04ae03d812b0a6a0bb406d867b03c2179c61343eb87d63c9a15ed0d32192434482182bd216d0fae7928db5127d0dee18189ab1e4a36d452f430ba3523f0463b41e18d3e183c3498d230b96504c37c412b8cf61a7c06d84ab00f60bb40f085c50cea084c10b80b9069a033498284bf05e6139416e85e7282639146c384f509f247046088447005e061c1d18ddb101604ac66142bd88ea1f22095c6d5132a0af4774830b020a04ac248430b9ff63ffc2079004857b3cfc77382bd020a0dec18580ed01de3ce21bdc48108ee3d7a185c37b1e460a1c93d830b10023d3a1bdcf951ea60a241bd42bd9dea3bda116c2b5057a3ff20f0c07b01b60bb430780cd8d3e172c50e407b81b601ec11680cd1e0a37348d392210cd61984334866d0bd20bec1f5813d021e0784a3840cd845a01ec06680db089e0bec33682ee889f149494f85e90cd20bbe2da9234819b08b403d8613069a036c26985e9019a4a7c22740cda3fa03346ca870f0cc23c2a116c07b0cf608b417791110cda330c17d90df04f6431a177c07b05de0bec339866705a20d3406d86f10d990bbe1778635045a01ec06d860f09663d9c1d185b306b216d46d78e8d05c236e4226807922bd12ce349834d07461c444a184b30d9918d611690ae87b302542158742845b01ec06d834d23f6183a03dc22d00f6469c7ab9221234e14d4309834d01b6134c2f483d907d63b6463b864705f6043c31a850689a719bc33886630d620bea03dc34d01b601ec17d8667045a184c93e923880f701ec02d84d3027a147e01783f489a701ec11683a322a651a46cb407b80f608d629a904e80f70bbc1168613069a036c80a81390746403c8a98711046a31fc6cb8daf0e4e1ddc545873d0ee61ce438a8745240e04241d58049047e0c2c03d422d869a036c11682fb0cda199c168851f0a6a1bc4269879c94731aec4c3479d9b0e191c88d8635837a48da066c0cd1e8d147e1a680db045a113e97382fa845b184c1a680db05de0e8c1168535267a135409c879d202a19ec1d04235846a08ec0188a8b1ee10e86255860f0d263dc48ad8df3223108b61ac834d0e220e8c1d089271eae4a7c1168d43089e373c7d18a3d148628ec6478a38889f350c22790f5205242b41858a630d76299a1d0d15307460e8480a86130272387c2f4946910790e8609c901501b60bbc30983a10c1d144e484851f12050e863498f710d4a18d206dc3a101b6074404044e389c60fbc59f8bdd026e371c7bb84dc899b170c8c143a187421332271c56d0ade0fba266c4cd01b6138c03f8513026e371c68c84dc8a27143c18044e3899a036c2b6856f00fe0fba266d04f0743036c0ea853286031e5c8af40db8602) (q (ReplayFast.packedGroup 6 0x3d124a8d1431b3508ae1158c76927f44f46bb48fb80aa3a92462c27920291f9e46f88fb10121efc3f388c5148e290c51d8a41085624fa4a3cf5900f524fe51f91091481247e74f89199d3a1c1a459c2c91165245e9688d7705f524464128e7f1016396a3cfc79f05da350a487c60b00f523ee47d869c920f16f42e08aba92072a7455e8a911586353455249018b7a4dd475e48f58d76298a348c04f05ea082c82a468d8d222ed43468bc88d231a3c3488cca91b71a7440487bf11ea236a3f8c69d1012201c3e9890112061fc451986c90b7a2c9a481c1fd22c62612480c90312022c1a481c9a909421b244dd85c11371240664c8c711422324c5fa8f79194923fe77e916a91f71aec4818341128d23d648a869d10121f4c0fe918b22c6487a473c921143a299c0fe8a3c8a2b26044d881fd1236145448b48df9206145447f48db8d762882462c8c50d762ad45468a710c3a2aaa11dd00f04750ae60fe82b913811fc657d87ab16051c6e49f89908dab1b5438d891d0fe2246448f8911121e129416492408fe327845898b0d15c246143ea903a8e371c6c46487d10fb21f9438f87f111ce23a446f861d11b5239e8c28195012a25423f8c8e515fe25fa38dc95b133e260c4dc8949135226ec47381950b8212943f8871a8dab23bc48288fb11ea240448386d51cea187215cd18b0571299e5338a48951f1aec5598a8d0f562a62533caaf159227545538a6714ea3e0c549489d84f222724d9c0e30301269e306807a90b7216c4de498193621aec4d991630fa21f944ac891b130218744d34a3d887e2ecc34e88090d761f4c3df8a2122c633c2510cc7d197e33ac66a8c09144205948064a39a02a4aca4a1d0b10952250a31ac635287a47a251ad3ab078e4f62227c44f18cd1ac63588cfe943b320c67f8c0d144e2f1466e8b231f06331a50dc1450f5e440242dc94b12be0b2442d49c18bba3cdc2dd8d0490b7252c4c389c31346265c34785bb093e216a4d5d4b5132b014c13f497788de014c058846901a64e02155c03b055525761ed901292ab447405849438baa44e2311c2630c4523e647c8f288bff31dc22285fe927f530c65a493d8192391a47cc66f1a1523ce24585b6915312ac6f59013247921f6295879d8aca1e72414c3dd282d202e1ea90129003122c2d147cb937a0f244cb47c98ad637ca3e1d0b1214d1e762c181d88e8704e428946f9827246d236ad03b244e2702366c3ed261d1ac6606825b164518d6509943122164cca2a1d2a313590c363399368855b1744186429d97fe0ab41bb8b8517a906260c4829c889f113c2a18ca68bf74ebc35c8af1012a30822fbd4cb172a0dc41b98b828a870f141e48c82889f0f1c1e48c72888725cc2af844f09da110c99945418b6a457a289cec3254113e6350914889eb43ec7aa841321f1138e34f8d96892b3e14637444f805e157c22284ec887f271c47589a3135a257c4de89870f8624821d0d2cb19bd0e164758bcb135a252c4cb854112bd0c3621f8626860f32442aa4303a1860c2a178c38525f506260c48ce30aea333214ec18919e90916454829d146a15d466941e78d6a41220f0c66d2952488c17d407ba67e4f7403d40dba452082c1088dd880f701ec0f081e70cda0bd406d824504260aec094827d039e0e1c3078de70c7e191a122c0db00f60bc40f340db80f6079c33682f70cc219ac0f080db0e221b320f3c1e100f6036c122940f0606079a182c5251f4e29bc54743038d2e0b2c6e6821306062f1c9b284b70d990c0e9618fa683cf078403d81e70752036c122869705960894a08940f0cf60c0c19781ed060a4fb42e18a1d02250c16122940f01b61a5c03d82cb03c20c0ca1b832e8607036ca0786970596089433d936509563e9c82691430bca08720f3c0db048a1a5c165940f03c201ec1d281cf0606079c7d38dcd04264b0a181c69705960894a08940f0cf62f1c0899365004e0cbc54d85c321860c142ca82b2848b078403d80db07420ea40eb81cf06060c341228a1b060e49c2186d2350b6a16c4283424583c201ec33d9111061a073c18180db273a3e9c12243eb937e26244b089af11da150c4e443a183c201ec06d82bb106e073c76383030b2a3e2c1d084f524690e861818245848a2e7a186c1e101b6073c03d830305ea091633986670d9907860f0807b048a0bc415d812904fa03e41c481da85e319b417b88512722478433682f50cc20cac186910283c301ec122866d05ea1a8c9c392b505ee036c35286a10cc21a7c33591a503c20af429a84d708dd0916122807b01b60bc4a088225074220fc6cb844e8743036c17882252822503c122807b0d2e0b2c33d84950cf612ac098914310fa530410e430585962e7a111c2231ad23ea41288f1885e30c14122807b01b6488417883a909c60e841f544e3a5ea191a178c30500f6036c17883ea8663179c30742f180f60c1427182f101b60afc33d859d0661138e06d931b05e90fae98d82f6860b4aec122c07b01b619ec12282bb060a503ca08822505961a5c1f584958a6a4d9492a8112889f0b2c33d853520490fae34b82cb0cf612ac826914317ad0c1612282bf22a20c121d0c71106f714d428343318a6a4d942834305848a20dc18280db056e0afc07381b90a6a3b2c2834305a2a6091403d80db09560afc41b82b701ce0c1417b86670372) (ReplayFast.packedGroup 6 0x14d475c85c5231e47246a194948e6b242c49b925d12c1152e06086770b8a13e4262d1c904ab3e3c31342398de608e4180924304aa08e4180885a84ab08e419d8301068223c211cc255098a08e435a8bb08473131412a8bfb15d61cd41708dc90576181c12a88fd04720c042a5473590e6131412a879b0c0e23f411c86b508761cd2439c79b098a181c12a88fd04722bac0608f151f721ad439acaa118ea2854585873519591f9e04a82271f2d1e6e1808255098a4f32325c6bb16091316262851d0f361ad43068ba8898b1f9c12a879b0c0e23f411c8aeb0602131415d82e11b92132c2a589d08997049426544c58fce1e6c30384c50c1a132c09289f5078a27ca265c64b24f21a72262c4c510121a74326868110e627da262c7570f5a132c26289d11782276a3f3c3010f361ad459c479b86021e6c619825506021e6c30388fd04722bac46f80c11e2a3ee435a87e714b1237e180879b11e20c04575879b04aa23f4303823911be0aec1708dc90a95237e21d86b50fcf2d6c5698b77012a089c1a88faa8f370954306849f0d6a1a1434e88090eae50944764735844e07ec04a8f9684ab183412a40ff81fe0a0212acaeb10f209522a5c35117a5117e34290950a9509563f3825508be0d1c19d88f488bf0c0446f8341166d106e1a08b3284ab1f9c35d891b0fce3dfc3f386b50d763204483890311ce1f9c35a86bb23ca07ec2a5875b0e6a1e6c5018607083609541138cf48837106c20e845e920f1f9c48a860711ce1f9c48186bb120e1a7440487570a964792483c6810d0a2ef2481c7e706024d3a473c7e72929237e35d8a528fcf18343f3830111b7490c1a0885b868e24923f8c0950e561aa23f3c56506020d4499f87d58eea48d23d7c6470b061c6e0eb82628dfb381c0a246d196de0cec5e146cd80ae09fa344c55f279d195634f91108bf719dc6cc45f78d2e19d4282831700f1161e03d8aea898f183494f449f8d6a0faa21dc0b723ce3aa21f5d29912f50f66867896c85731474957429d8d6a145414e83010d6a0ae44c48aeb2356514c03d86b5129a14042948f570d6a182c1c2c239138a23b4491822703fa02549868f9700de3ee421342b9853a0c0435a898915d61ad480a91ab0d7619ec15c89b700f628e433d85650da23e2c3fb8fa71be615cc09183c1070a0f6459489e71636489c3ea918487b307f41f5438593fa2b9c60383d9182d0ae69b98c85181e28a42b286d11f164d246f9843719be43b47668d00853b0a74161843b098e17dc15c86b712be127c4de89b50cf62424475898712420e140fe80951b32271c21b825b1f31127e3448377137a2ed45d58baf1282127c1e586550b7a16ec5e693f717910ae6263843b053a0b3c33982b900f64a8486242b98bee131c21d829d059e19cc15c85fb0d7230dc2c38c3d254228d22fbc43b0bee269c1c88353067a259430685310a1e436a2fbc29d0ce21b342f44587872225947ce8fb920e9131e4e5843b86022bac21d890f098e15c635a8515a44a242a263c67f28a61ad482e84b98d3a20243e984bd0f56262221dc29d15d601ec33982cf25424e3a180c9a715d50a7614e83010876006425c807b134e058c897860b084e142c42d44b9867a0d4c1c889651396006405c85fb1f7910fe0d9858688774f9c03d860b06020a7400c802f05f64f9c17a89a7024600b434c83350cfe19ec263843b087e175432984b90d6a41743f844c7866a19fc33d86b520ba1a7435d88090fa61eb425e8c3b2986366466244bd995a32a450e8aa08603405414ec29d0602243c1c8835315d6259419e8921137a41b41b7c1fd12110c06303829c85730ae435c8a7b13062bc215ccd0327aa2cba14ec67b0d320c0435082fb02460dbc3d7829d05ea3d5c85883350baa19d424e843f1212216c4de868d1326307c4a085bb12be3ac415c443f8d6a19fc82e869d10121eb42638bf9195232c458f8bb08877240c35a890720ba2a84560843b15290a7633d82fb0d320c041b786a10f5e4b4c14e813d009a01ec33d8d990a5e109a14ec2fb0d320c041b787af072251f409e84a906a6013411c829d12ca0cf483690971e82090c484429d867e08e41a98391053a41b484b8fbd1e82090c4d8826d21710dbe350867b027243bc3848a1a853b29fc2fb829d0d6a0f2c1b7429d94fe2e2c14e86fd0bed0c0617d84bd087e15c42978167027a0134180443f8f5e12f417d86990cf604e417a8335099e1c6c46f8515087d1c6e473867f11b61f9a267cdf3099e1b5634f8e14897b0beca3e81230d3219ec3d793e70daa04f4858804d00b612f44a1844d234912f603d82f5066a1a6433d869f097a109c285871b10b528768c58b0a8e3719fc34e88090f5a1f4c2dc86b50e3630ec2ed8aa103fa2c2a36ad3e700f61ebc17d81230cf615942958df316620f0436a843e8d6718ac35946d58cfe1b523d7c9a727cd12f633a84bd0f5e189a4b3c9050692259a1d9ca6f12a100ce01983b2822717e40894a11859641342e9901293c7183449349e18bc641324e0c67b174926ee16582fa937314ac30742578936095c13e49b1946e1af452448f7935a10ac4c3433f867e23da46fc8df121126a64ea8a93012a29224cfc9e31e4208fc79a4991935639324c2cc8319ba10ac67f498383fa30f24c0cf7322c525fe1e283fb1f8d256e166836929a6))) (q (ReplayFast.packedGroup 6 0x21cc0ad841b0bea12f40ad829d03f2147416286b51f1a32322fac29d0bea18e4701821a8beb056c20d84bd02b60a740fc851d058a484c35a8c888a3b1ad45d644bd82b61ad45ad415b95d61ad482986b5053a14740ad81f90d764794162886724261d6c67a87d70c16177c1e38c6482b70a7425e821b1efa0aec9158d950cd6056c3fe859a84432f7411044bd853a07e425e8bb115420b14a42921319624fdc656451d8d6a1aec5b7829d03f217d410d851d1efa24cc8b187d7101a3df414e82bb268e48ac34e8d950a1619ac0ad8e908a3b4d1c5b08b770f56182c28e45f5853a07e42dd8e9f0fa21f7410d82bb0c8e2ce42fa8a588a3b2d4428e8b60860b1a7c25587790ba20b2c34b867b060a2224065887c878716041e143d98d6a0f62446c3cb0991222634f8a110fed21ce35e92e890c30594a2445cb8b962e8a14ec29d15d5106e20d83470676297a42dd34f068e52522a4c3c70a9120ce35d8b6e8da31aec50193530da2132a411cdc91bc2109a14ec29d0476503c958441b8836293214ec29d04760cd4170835905fa236a14ec23b066a236c41b88890539134e34f84d28fcf1494421479b8abe4d5a3a1c55f11c5153e19c9330838b07142a74547a3c2151a28dc2470a351cd62578dea8e4b25cc7b7464d890e2eda325c6951ed518d615d8b9c8a9f438ca14451b88ea313a280c6b5105d131628e84ca897b0b741e585df0fb61d7c25e44b99a8239ac1268e0c88b7189c62e8446863b15942568a4f0dfa18d4325423b90f208ea18dc69f1d2908ee35a89890972153c11d86b508b60c6c46b86bb23be13143ed875f245e0c72262c6bb08b63a7c9e08cf50c163dfa18dc1d5008208eca07854f0d6a0c6c2b284b908b6248c30d8809098a1f6c3af82e305d61934091869d0a16137428093211b824f0c39a45018fee0fb2262d1631d3e177c2ed83c1078e19247d3869d0a162cc426293f718d512e635a823b281e24da18dc50103aa24dc4c4845b063612f43ad87d70bbe12e41e58aa0897b20bc17544b9919212e41e5860b09790c6e58589e707960494932423ba71e46ac28d831b0a361ad411d854f1246182c8fd867f07da1a74404861b16b61f4c30d93c116a1153e35a8041137d146e0ea823b121e1ad40208351027e26fc5fb879a89730f2c1e38c52870b14a441c42cf8796177a11dc2cf292a0b3c1c280410d6a12e403d88371b960a74726947d19fa235c89281fd0d7647949a8823b0fce320225cccfd06431aec8f28ae908be33d2167c38500821ad41908ac1158e29a4430845f14b201ec4a382ce88bf116c7bd4321870a0c6c02086b5070a0d440ea89bf17ee117c307850b264210dc7cd849f0a9e41c481a84b90a361c94091832124d616ec22c8c888e4b3f4c9f9818d093a27ec8e68a2c8a3727bc04a8b5a8973279c0c68b2915a616ec190431b80f6251c41b82cf8a56369c3a1829d059e0c6a22fc9b920e50e1635a85012356075425c86b508be01ec7ab8041137e142c4a68385131112e635a80411f6212e44df445f9046010428d88231f62010454788230d6a1aec8f28ae908be2c8228dc72519fa20cc28d86b524ae116c74f48338d6a495c5fb8e9e904707541a880410d6a26fc601813f0f3720bc7e94557811e02442ab474d8aba529a392c7db0ebe1ad4916892b15d24c649b9471782a608ba28bc0ef193d134ea5b80c122e60952262c6b519a2145c63640418d6a010456a449f8d46365221dc6b507db269428b897a87b71714262430ba31a40c2157c4a5277d09760729186812f19bc98193148083183403f8097057601049c7425587da0f6c9b14219a402396c73f83b50289047e35581688083086404b94c9060208e42b288330082142c33b811f11ba244c3f8897c812f01fc10c825504ba181c04b425d8432010412a823904ba208c21d85c3061617a212ec60704aa08642b293e30102134a10cc49f008301fc303938f0432010412a83a5055d086602082bb0472010410c825d11fa0adc2f48237074a00d212ec3a7008108669c791670e2e4d240208101074e0e9475c8255060220cc11c82ff0cee0adc27c8083046e284c35a88cb246a16d410c90bb21b6464c67b936b04ba41122aac8b52862155238bcea104710106303804086174b6c1f683db0d2a170c76a90ef14263acc185838c8c971bf46c344d38cee1aa427c8f4b1d650c2e16a871685df0c2c339850880831bcc020825505de025e21d82810cee3a543348096823f12ac7219077023d0bbe12a82ef0877403c8a984d285df0c0402085650cee095417793e301023acc35442efa54a4fc2157cd9524563d2c03c42098fee1ffc2558525023f336409d404180fe010204bc7530bd1010613d811f0a6a0c049588255073610ec180813f0bae3e8c23f80011fba3f9c7f6804103d20a1407682af0e9e1d3439292690412025c265864a823f1bcc13d885b05de08e42f48ea1060204fc43980190172453c3cd866315be06142cb811e90e7216c177823904aa3a84180813f0bd2171c2e4843b27c6020402f888d18ed216e33b84f88f3714c43cd42ef84aa01fc9f18de105c2095403f843b0cee13e418086ab156e4b6c75982ef0f370c047d1847f1fda3be47ee824d234109568e482548d1305944eb42558182171412a86890f36152c4f1479b8c1a181c06092db0a96) (q (ReplayFast.packedGroup 6 0x3df447a476392423a843b1490187b2242247ac3d927111d8e3b1895e85f30b2c17c9181029a082c6b742f9859623c425482f904f203865f1919722760cb4070815891e30b2c6b79181026604b40638be2895312a40a6c14d27da3f245f1414d865a0cac0a68dd491df41ac1288f169113072c1d481d1070e22221c4c38902aa0ca2120c241187e35447844241849609041278f1a91cf239c47781ff12191d8e4e3810b11d50d2e1a5876313b922260738263254a18923c5c13507ca4c52104c1d5041119ce33786730f150f261e48b528ed74dbc446410b8402042a34dd3fb185518865048c5f02ca2fa21ecc5d7066a22241ec8029002e08746b783430c4242f41ec462183aa214c14e43d98d360f622fad40b21d50f661ec88890bae4ac4165938f066a23c42eb888907b24e3c958876b281e089410e81f11d4250dc0fc8335089601eca0882cb0aca14ac3cb904d28fe4bbc33283291d221d841c38389078240fc2ef9321074a23cc3e884871ba61f9435a86210bea2a523b5d40f044a08740f89437066a01eca0882cb0cf61dac474852b11e307545cf48e9a5de277c1948387071240fa473c20126bd16062c090e691c7212c0878be291bf01ec1ec48dd8efa0f3a2e5c69f0b95236610582ad20a900ce350803291af12dc56b48a9931a0e540648e4891130cd49c792b107b201ec444860b00f607546b7820b042220fc289820491134ac419a938f07b201ec30586f690671a5419a82cb0cf64d94425832d0bfa151c32346f780f635bc1058211230219ec76282bb107e04a44448513039e51841c3926d0dee09f21dfcd6f0416460433d85030a4a3e9c2b28d9511520d641df905700f24b1413e47998d2e35bc1058211059619ec3078833065e0cac0a9815519ae2bd42898799178d2326165802701aa335c8ac4889859615a4096883785322f8a419d3db1536191a159c0e705665062102c69705960bd4105918121624d941029197065d20b666b85f90069202e293891109560b2c17a80591016406c8aa93788fbf04b497c47dd9b0a1f266878d7f0ea236023aac153127a4dc2321c0e101c6190a39bc395029d1b461c0931c8d0b328c77d46318ec22e24061451986422baa28ac3211871138e92f877289830e0c39b447f883e48c21c1c0312719000e5ee943d00050c869c781d502b50af610d823a82b71ad428a815a84a71a7c31c8e64847b214c33f415b95d61ad40ad86851299056e0ad823d064201ec35a82530d7647949108ab919b60aec70186290c1633d42dd89010e0e1f843ef84e3057a4d4c3188c0a857b380c31d883f07064cd2129c15b047a0c8403d867b0d6a159c23f88670cf63c1427c911300f637348d9898b0ace21f4701880d0c16479c34e850b20ba22bc47982bd197251a46ba423d89820c8403d86b50d7647943058b21157233d40fe85bb2316089c11e87d104a61f741528a250e0d1306190815b1e0a01ec33d9221222213040f1841f18611306336860b12aa014c02a82fa86431ad419084c10a321aec8f294851571146635a88330983056c260856b0cf20c8435a85191d2a415c27c87550da20b147c681f910f11b4633c8e95266e13e42b59057172227ec3688bba8eab4cdc4f78b3b16d61b460b283511bad146636884c106421ad40ad8c7f0a322b747b08b908da3056c26083210d6a2b4c63f8b3b04b629645fb8271163a2602260c4c126960c8435a8bb1290a2a82260d34b06421ad426086d113f5130635a894d058a1a142de942509961d6c3aa87d709821b22368d48513ad1466162948526b2292a190c15b064215ac33c847fa3ea1aa2190c32108fe1464960461d8d3e159c42986a90cbe196c30e45198d6a056c22f883f0cfe1f2435d93530da2474428c84a10c162ae48e692568f9327ec91684cb176119fe2b084412412197432d85531bc648cc0e191bf04c511fe190893315d2117e41f82651c050c8622f87e10d6a4fdc190445f88be056c23f88370ad61ad433f88af0b06075c5dc848703363b1c3d78647179e2cb432082c50402484c683467f8a16149433f869d1012186c491447f88be24cc33c87c902b5117e22f847f0d6a479446b86850c36202434e83210c16146223fd34f08bf11fc35a893713321314a50860b138a117c4a6447f91d2056c2b388370d6a27bc23f880911b21a1434e850b0b6e1ebc15b82bf03362ee223fc7570c3611fc41689da90fb0aec9244873839e3692433c3dd24a11c6e220862715b219bc70d461d86ca31741c1ceb50705056e2eb815a8a3b182c834415b82b64e3a15cc3c90571056e0ad86b5131109960e7871a82b72bac35a851502b601ec14e82650aca14ac65e851d041620fc289451d84ca056c35a8837053a159403d852b197a44f433d81f9264237cc0eb92510782177c3e887db0fca1d2428e895b0c3a248c04a82731392096c4b0461d9462287c4f3861d13f917d65258ab11596187453b451d843216447dd42658d6a2e640ad829d03f2099403d8e030c1618a428e8aa1123e32b228ec3cb0bbe271448c890a84cb056c03d829d227a35dc35a8b9903f2182c4e285bb1d3e08f43e887dd0a3a2a8411382650e0d14761e5829d260a288c491890b138a23b404a82271f5912f6166836908b6534c0178182872f4a041668396883720fc70181290c76075c006415b82b6) (ReplayFast.packedGroup 6 0x75c33b85670c1a020493f40c985ae235a036c24b028a01b40eb813f1506183428785310102402c8038ef9082625e2036c1450aca092c33b81d70c1a020418184370192424403640c98cee1aa434f86a1023d01b61258677028a15940e781d70c1a02041818437060a0cd49c1892100da13346ea9171065204ec96a802d0c4622e411b86fd049e09445e580e50b4641aa036c1450496075c3068081039e1594323806d1cb623cc2d18d4a80db075c0e783350aca4e0c2d9806d1976179c99c814f0b3501b60648241179601b44394305924227543f88a928607075c33b83e703c619544e688fe849700cc4de42239242261c09f8a83016e15344754205a862109a0f6ca89068e2d420a2c85b2711025e8b78096827307b48c74133803200bc0a984b711521862089c4e30e79017e02f8e1e819323bc127824b1e7900ce20d85d7006600a400b833507b235bc10e88d5107e224a019c14508360b2c33d83d90bae0cd4102869500660324a108d6f230215a40968133090a456c08980db096a4dfc9cc86db03aa0e4c12b874b0e4e04e4119832b0546181209cc569072a384c03c87150b2a10e41da836722c22cac3bb4113a30204cc6b78695059619ec10e80c710960cac0aa81d502261a8c1ca8d71254d044e0aa8b8d0546065c69f40c9806608140a2841b05960cd406491811ade084410583e902264d948588e47131a0e1403d81390d46408a09ccd6f0422460410583e905964d941c2807b216226345e3867b06061d5441c85af20ad044e6b7820b0422144c03d83be819300cc102814508360b2c2eb8335173e1a5416587f71e1a12ac3ff80cd0a4a1f9c95e8d6f227a031ca05832b10a243aa019c2050d2a106c1ec85d7066a088c06494211ade4604096813311e207e41058123006627fc4e387df0696265a064c2050d2a106c16583d9066a0c1409c9181049235bc119839f07024d9419681130d461a840648bcb1029044e19a841b05961a548c08d6f0422044c1244381883604e419a8d6f04220b2c102918104920e7c1188233060a0f640a2867b0d2204c42898ec30fc64e6401994490702261c1c48777078e18821c4c4d725de1e5c3c1869b09d61ce21c0c3d71aea078c21c92b70f1904e620d82cb0bae0cd409c8b9e86971dac4c341138cf6044a09cc20508360b2c2eb8335230235bc1248139018d0c16102814508360b2c19a822500f6504412482310a2620ca111d3f7040b051420d85d7066a088c18d8205284235bc8c0813302460c143cc869708360b2c33d83d90bae0cd4063832b138e265c1a586a3231235c4323434b8bae2e94888849d0802261a182c41b0696081619a841b04460b2c2eb8305040a2e7a182c33508360514111831b077e051418282230fce140c29287ff09561fdc19a841b06361a5c16585d71ade3dd489e89c1018e502c19592bd17ca2734875430584461a5c0a2841b0596175c19a8305173e19ec3fb813109561ffc36a430586360b2c1028d6f009e2364182431b8d2e0b2ca07807b1d8a0e24197832b03aa4d941c38565292240fa111c145083619ec1ec85d7066a088c18d942123020be40918661070244444e3898726c2215c34d438188360c6c1a5c1450ad23a6a18dc223028a0d2c18d83d90836048c165867b066a0e046b7820b029a198497e91111b2a27fc4e3898708024d821c0c41b0596175c19a8d6f173e016413c8565018e20da18dc69f0696088c0a2841b059619ec1ec85d7066a0c6c6b781f90422082c0a68663231e44446ca92fd26ca42c41cb832925a22f9489689870c1e109c2858543132d0c6e0a2841b059619ec2eb833506362e7a1a5c41b060f0b2c19a82f68447051420d83d9066a088c0ea833508360b2c2eb82bf8dee2e7a111c2cb281e3b14a08910d038a0cbc33e93c50e5a01ec1c0836d024607e495e867b284215942959321108e23a43b085730b120f04a28884f0bbe189c3e887d9102e1c7c15f8223145e30548c28ce4857f2b3456286b3159105160a28c3684931a5447141458836175c19a940f00f608640e581448433182c76241cb8d2e5044165867b0656072c10c819f0342476c3544219871201ec165869706560cbca07844b2822089433d821d227a07c476d82191b7a092422682bf033e43aa15fc2cb0cf613cc213424991120afc311421980f619ec2b791171be6067c2b7885908de107ca0541cb85961a5c197815306561b44a07844b282201ec112867b26ca133c29384ab1a42202c28e8219138251f401885f4828b106c03d860b066a106ca07844b28220e6c1ec85d705fe3b140a29421025a072c9db852f02ce0be40ac83810cca09242b18daf060d09262cc824507263da4859902f209609241a54145828a0aec7b28128828b503c225941100f60b2c33d85d7227a2e7c4288ea11052280c56d93c9012a13643f081451ca61664122844d08563f3226ccdf309aa1364213441b87b220c420d463d961204944f2441b88360f6449a45efa6260ea220dc8f506860f642eb83350bde0aec09481d5039e075c1c0838701ce380c20d863f091609f4307809326422a0c38e81ff12be271c907863c8e3b275456492490e3a06522f7c8f506860f6448081ff0ec6240c0ea8a830bde3a844af45ef932e175c31e85ef0eba193c2dd87b30992270c3e5860b12f11d8e0ea87629207))))) (q (q (q (ReplayFast.packedGroup 6 0x1574314820310e22da45ac8e39126609941a183550969080e4578d4b0b6e15a4000820d089e0fbc2ae820306860a9c0ff835520dd0a9e54f89d5155e049425087bd012609fc4d442038b6e15a46a581d7027e2a0c0408fd520063ffc8008ef303fe080c153423f87de138a106c8af1a9623f430393db000216dc2b4864512f213cc3a98ab70f1e0a0410684fb047e295c4f68ad11a86267c04a8411082a3baa11fc23f153e27544d491ee847f08346a1899f03f64074208863d047e3faa27dca9316b207ec57e44f3800225e4271d33f024d00064578d4b0b6e15a427184f30aba0004306813f053a109c54180fd1b9244b43228019003a0a047c9844702663f3c1168fdf09f63f62000c60d027e0a7431480d3091218ec580882305c22a0c322822d000204cc6418afd19163f44135898089f714ec63d44f3915e16dc2ae8b970ad21d4c6a5813f09c60a7420485a50c8a1834140878f150604cc7eb8fd11fb63f747ef8eef1fb2120407884e717ce5002271c6450b6e15a4457860d0412086a1a3c3471669137e19c834116c90cee553833b14a113662a8941e899f135c62044cd811234da25bc41d082a43da25ac13f07de0a742278a831fe112a609f8c9b105e3fd224ad29b226e4552242c0331cfa25e21fdc07b092a01ec4b1437787f604a219bc33718b50d761bb835c887320240fc91ba866f1ad462c4237882610aa106d07f1e2610742088f1083db005c67741878c1a061c0208978830f07b43068677113603049d183368183179c306807f0c0e19dc106823709f2061c8fb80c083db18340f68beb17d107b621c85e703f2183430381ed0c1a25e20f6c6b503da31ac3408c1311360fae1f68fa707d510e630694af169d0dce19b83731d5e4724306807f04110f6e60d8c5f18de2d3c5048be902ca48621b9c0c1066e18342f380d307b6034c12f84391f0e00cc1b9443980664f641b9c3550e510cde04892ab089a111c2e283728183024406085e3066e4644226844706e7034c24243378c1a0fec19b812915d50cde060860d06e6034c22392ab07f604a419b85e70c1a52a421c43738182178c048837323221134223848581c6188a21cc72927b10dce060860d04be179c30383db069e0cdc3948ba718de2a1c60d8c6906e64f5a1edc60d00fe18d2060cf4b07b6030221bc3d91211061e2f18437087200bc0c18187019e4afc24292ad0fd11216818864504f910e622d844c886f464465d8cf3088d085610a820d18ed10ae77480728837056476d81568803272c1bb895e87f70d4c03d835087d303e495f433f80660cfc19e43d984822f4a1ebc05d0d990f0e31f8604877f1a7c6c743a18cf6415a18dc31b0eb233221cbc3e31f410e5633b9110872714ac06143859242096c4af438189f613f48a1434b81da2f42197c47308a6204a194c70323c613c424094d525390c6e3ac83a0860f19ec53789168607420c86a823f21650be652e8a6a85673d442088f52853f01ec0ee42998032147a124c49b01fe0202107cec309bd053e33d8f6c829b4a240204133a91e248208fc6650ce501b684d8481214500ce0368033012201e4065808d002e44b48754033806604cc0a6814f0c1201b40a68017019603540198133029e0b2c19a86951192170c33b8e691cae047c27988211ade44b42f3812710aa0d2444f414f859601b406c80d701aa032c013833520be335c251414d868604ce0368027066a04cc0a681d505662f1a0a6c06d217a22f2099c06d103a20c41a3881e806701b4019882a80db04cc303803305f204cc487806c8267053c306814f066a01b40a6918104921a8c4d38d6f041e1a94099807f178e257437c852503b909260368335029e05346b7918100b2083c14f8632829f05340368033066a0be4a07807b04320c6c0e5414d829a181c01982f900da504403d940f029a0b2c19a8219049105360a6814f0de60c0a0a7c06d029a00cc03d860d03aa4dca0a6c14d0c1a053a072cac515921704072414d866a01b40a7832906960a64511807b029a0c1c2f386b50d7a0cba183c14f00da0d2c19a832905320534511850f0a6224841c08986829b01b40a7834b060e0cd410782cb029a19846ca83888533053c306806d11be0cd4036814f060e0d2c107829907090e2603d8c36870b0b2c33d833509521984888938885330b2c2b5829902990e064bc89a3138623ac1fd80951f950d9ea078c36869701b419a8d6e865f30a46218c2d140a30745bd897f18450ca61098d6e860f0c1c036430595821ad455f414f829e0c0e01982f992ce26f215fc2f9230204c40708d6e838b289c6068cdd130a1ac40b29040829f01b41658335029e0afc19a806d281e053c76282cb282244340e2832f0cc20ace2b2915e829f00cc9b94145827e053a036c14500d9053e4c38a8304590516019860d029d01b60a2806d066a0c0c1a1807f0576075c0e782b3254a09f418285e710f10c1613d8d75257d0c0e019814e855312d45ef8509090e167a11bc23728660344906405f80be17a2064ced518ee0aa499b80c8853f19dc33786690b8e092a128c5011505093e10a80ad04fd092e34b8ed50e2e31da104c6c72419053e87e89bc823f0a7c39b406da5620d0c03686f3049501b60368607049503965538acd15262abc1e18ac880db01b40a28209027e2a0c12581d70446) (q (ReplayFast.packedGroup 6 0x427c25f801109ae42641918451079e12165158f1c879f121401e94970db21dfc1e7909a890b102c84d4323a13e0c8c26b909908b211b223cc5991e62428a236c3591f55113e03e8f1c886310541ec43f9829640e21ecc87f11090f160ec807b15c50e7e29a856d1a550dbe025830686b7014c0cf89d300f645721a5cdb71e390d16a5d84c0867b03bca708098866b4ce480b432788f211dc8528d2f21450c1e008912c8607116430f42c5802236dc84c917509ca109436592cf21363444828908d1f5609bc62a42ab8ce2199c26b908083cb220c85040118606079406580d300220344765908d01fa3c7417e82c6851711cc84e41e58022427c22a909d08b24264a6381579c42388c35440e9a11e1b8204dc4e52801004604d909b019e0344069909f2146379c7d580fd1e3a00dc080908d0b4e428417e8157213a03a422884590022426485283b5051607944f883d90bce107c86641e5858a4232074c0cf01a2034c6f38fab0202423416280cf01a2034c84f8de71f5603f478e847705fa03a4a7087f882af427c080908d019e03440698de71f5603f478e847705fa0ebc22a82c51a2a1b9c371924b0ef650042ba84308137428c84d80f91f5603f4080809b066a427204dc0fd1e3a0404846809b213e11dc17e80e90022124c3d19269058a1fe2008c101211a03f40428067213e11dc17e80e901a6033c0658e2108a211643f59099210e0ed48ec828508921844008873b24b61cfc94292d9238a0aac0d7901700ba40e408b841a802309ac14283b500ce098475581e50022414478184bb02ae0d2c0d781b32072045c80b4157a4960ffc27284f11b664bbc80b409ba14a0c1c0428067213e11dc17e80e901a6033c7108e23054a0a2c64387a50f461e8494292690f9e008452d80fd055606cc84b90391e3a0cd480b8037213a045c04d845108b2055c8ba9099064e51dc8a18f0285573c741ec82ab20a10cd678e8037211a427c17e82c50a2d0c1e080908c860703e47d542fd8812427c5c9909b08164b6c84c42d1a55a40e2163c2c51ac1026e04d82c584d6421a161c4f7202d0ad623a80f309261e9492592850c5d09c6019832114c90806163820122c6096c1388f8d0fa20a9419a876520fa0ea20f5d12f0ee9037e0198774801719a4350869f01be09fc2f4827b001605a206fc6a50bce11bc05380df256a1a942f3846d0cd23fe4133846905860ad4896924728921d2c3b987910f0648143a2888108ea07ac244800d0e2a0d6c0d692a88587037c95a8a24856b1b041cf8880856715b409b84b0845b37cc60c86a8838b05fc2ff41a59afa1aa2072c033129501be83185191505005e1168017047e000403d93d8802f191400b822d2955005e11680010b6e1574305860d00de005c2b48d4b115e18a40e781d7069a184c13184ef20c2069416182d105da0b3452a8157283a09ec0e289ff0d1a03943cf8c1f13260dbc74b41a58b6e22bc0e7800100de18341a6860b002e1a946a58427060e058c34c8157034901be00b80010b6e15a46a588af0c1a01bc17a82f700b204f40b1842680df191400082cd059601bc0e78b4b075101be00085b7045a157416582cd12ca0e4419e92e71796437200bc44b0b6e000499f92bd115e15a46e4806f045a15746a5862905fa0bec7268335225e19c416882cb14aa005c02885e90de24db4a0e82e1074e099483081c50c1613bc07282b3183e264c9a2894085673e8c58a8302847f352c4578409047e102411680010b6e15a46a588af056a4cfc204812705664a7c17d42b3881201ec16682cb0722259427a84b705650ad600084091a9652a410982171e5a049a116c8af0b6e15a414e83e90002352c3228aeb00f61834116815b28a508b603d860d069a0b2c13e8b9e8407190c9f181d8832b01ec7c340018c8a16dc2b488af032a0a74000820304ca2baa101c01701223b8c5724001868a191410182c5056a22bc2db8569032a0a741f480010aba4184116896e868b16dc2b48d4b027d0ba61aa8ff4840722bc2db8569032a0a740008d4b04050b162db80010ad222bc0ca829d1a96080c45785b70ad20654000829d2952049a15acd4b0b6e15a4000820d925225c2101c5e707dd065610181f9000216dc2ae85691a9622bc0ca85d7089e083415a88a5141631ec63984a1024a132443687b519161d7c132834505d50ad61068d4b115e00040ca85d7089e080c0fc85b70ad22a0c15a82c5111a193c9dc85dc858b31441e287db0ebe0bac1748033058a2eba1e2cf37171e32bc31c8caa856b1ec43da87d70ebe0fe2106c195040607e400085b70aba352c4578b6916b22d7c5a7820d094222343b587b112661f5c31c8b8f16e906561018001032a2dc45a794a90bce049a106cd4b0b6e15a454141959a96080c0fc80010b6e15742b488af041a2a0c6a58997115e352c2db8001096a080c0fc8569078a312c504813f090a0bac3ae871f032a024c22c82b51fe6061c271c3a306a90f1645784b5078a261a25ac5b70aba26b46a582030b6e15a454184b50f6a24e44cb44b583f21d7c153c2eb05d200cc162894a841b113c5138cdd194e128409284c90f6a1d7c17582e900660b145e24203800216dc2ae85691a9622bc106844f0406289c6418b7119ba329c25081250f7a4164049827f1645080e4578d4b0b6e15a4000820d089e) (ReplayFast.packedGroup 6 0x15c23183b50c1a0fda001c01108c6378420f807f0005050620f909f028205c478e414181de050484d8475000a3f8401f83b509ca100c039814923f21b5c36c86e123c649a43d483ff001e065c80b84f7214606ec81c81af031a4a3c8e98099097e14dc2288a1306160fba0ddc4e5076a426c0a080ef000a3f8401f80730dc21ea423a86d723c60ffc0078197202e06fc27b90a300ce0214048801103761224073800d0506008484b41bba13611d40028fe1007e03bc03986d700ce021485281bb212e0a5c01041bb800a3f8401f80ef00e61b843d492851c42151c8468c870dd615f44bd41978806452c23a814b253a40e4851932509b105ce2318de1252639ba0b8c0110105050684d841103ca2e4a071c0051fc2063408386d70db20434934816d000a3f840c681af035a428c84b84871d92038a08ac459213211440028fe12072063400885a5091e36dc78e880304ce06e4002801102b2076c00c8fc50ac611e2088c10509e2162c94e404d903241ec5c34009a92e4c441974005a136013484c817121420dd400285a5081a002425f856509b60454088901709d651143db91e30e060ca4a00814b21460b4484e4111800a00240268fa725dd00261ba80051c4605040888fab0012405c0878dcd0285002600881712142013484c840d09d600249968336801305c485084eb028e04447d5804d21320014283858f0b2e002481c8323213d05060088375064a3eac088d09f02e242840269099081a0dd400285a5002211d417880ef0282124c78e87a50fea492c8e3901681374284208909e809b427c84d817121420dd40088411009a1e949428173213a026c7d588850909026e2318324809b426c04d819702e24284208847500b60dd400285a5009a3c74079811109263eac228888507ee1b743dd85e7053a0e3c291419786ea42c20b9c17121421044925838f2801026e84d81712142104423a8375000a16940088197076a1cd484e8de11f5603bc22a817309263c743d281bb2496026a0cbc4bf213605c4850841106ea00140088e211c46065c0dd8f1d05161e9494288851f564444192428b81e605c4850841108ea00142d2811109263eac22883f88377426c0b890a108220f3c0d0c423066d065e26884bf213605c4850841108ea00142d284e50a421edc3dc91e30f4a500484e93170b1e121ca0f91dd08a23eac077849282e705c4850841d110a1b843d480eb000a16942498473213a02441638327211904461ba909f00220c940b890a1000a1694079841d022105c6008800514563c742d2909b02e6427c5c9847501e6050484c84d702e2114415a84930bd61e94942945b066241420b8c141213203cc1ba80050b4a00446f083f11f560ed4442909d0dc211540b84173a136427c0088a2b1e3a11d40dd814186ea00142d282f1292e4c44409411188a2118c145849281c7421c399908c808722140758d5a800b010c7108e230222426402d8307214606f4002810f22521c4497781970342050434b82cb1ade0e045378f03228a1612002d017213e05cc85083072146044484c80050812426c27584231e3a038c20185372296052c81c8551213a21941ec845108d90e3e27283ce860f0c1c1bace211c46353a183d09f02e642842d385730222426402d80432252405c274850713390446008838f060e428c0b990a1213e044480b84e90646426a088c01103721fd40884307a57a00440de909f02233c7408881da809b0134183432397b20a4a178c01108a211641928faa82e7427c00281730377107c84c417382e64af478e41738086004403080f3292e1b5c381810d02221ab409f81dd03b6428c0d481b9036e06ec23b901720720bc484b814b0212277452d837512b215d40b941118316067c191400580860044002909902224a5478e852d09ca427ca4b86d70837478c149909a871f40e40cb93408647357c7d54111a142010c49340058222010c0028c4d2141044600280430a590016021853509ca044484d8043002242841c78f1d082a10c4228841b2296427c23a80f3000a492c96e87a50dc2124c44285a71f56428c0cf91b1037a01ec0ef400588a2044484d805b00860044a0083ff213a0eac0028e6f1dbe429c0398fab0b921b641919269207202640a5818b2252405a218d09b00860fc41da909d086211b21c7c05b002201f2088d09b021e044480b9039071e13940a5914b0836488c78e441b8806427a1c7c043021e405c84d805b071e14b4850438f802213ac19b8415089d0c8e088819726aa01ec3764043a1360c8c850909f0822010c44d40e38806452c0a5838f2071010e19190a1213e12fc20480e30836426484d83cf00863eac84d841b2132102419190a1213e12fc14984270f121eec29085a7214606f40cf947a8837038c20483232142427c25f83dd07aa108c78e909b08da0fe61e788850dba1eec36b87030862148484e85a721464bbc26c83f9202d038e20483232142427c25f80111c421394690909b096204d409787231b6e0f5478e840322961eec29085a721460d640de81971f5640e4218814b213a405c04880e31c0a106a258c3232136348427284092142427c25f8011064a3eac021909908463c7420187bb0a42169c85181bd03b5010e149804308b223721e7c4e709d6428c6ab901681c7111c226941f01c62dfc38785068647))) (q (ReplayFast.packedGroup 6 0x3884711815d023e0112004c003213a00147f0803901e6002403990990dc21ea4249845108aa1d4c7d54045800a4bac85081b900063f8400881d902ba45d49e19411207222d454188e1133605944a94043807e139400981b9000642740028fe100224ce48ba80190236046435681db20720bdc851855b225e14ec5c9897511ca14ac496403f83163884711800f0099004e84d8011202e011c00984f109d6428c85086ad0316126c0078faa8027011c02180051fc2405c0828003213a426c1d7847b00ce022c025940100261c142c6926913b210cc29b8045214614ec81c806b031606647d5803f013a1b1412c908680d706dc2048d0d0305011684d8003213a0ebc23d90170086012c20380130e0a163421985c10c22276429b870b06fe49a48ca85eb280206f4035908700da01140499097013240e40c18b81003200bc6314099873618a4001909d0a7a0de4347830910ed024e24593ea80db421c0028fe1020a062c04990391a6601b484b81d525e9024e0c580051fc2023c0cc8d2f1f56423401f80ed013101b60de9087000a3f8408287131a660d5c579909680d7426c001909d075e11ec02180130e0a16347d48432809b2ab47d54045837a00440ef85b30135004e001909d2136405c021804b280210241d7847b008e00147f0810500ce022c008929d029652648519039212e097c8288045009a10cc3c9801303d2421a026c011011e32e40018fa8809700147f08105000642741d7847b00221e143c4858d229610cc94e814b2932428c81c9097011e32e47d440479e3a010c5c980051fc200e4001909d213611ec84f80f301d201ca021d09f08a2000c84e845508a63eac84c87530346055a001d09f2136000c84c80471e3a525c94280f300c2012c021804d202e45d40dc9039010e01ac0d790a3090e44d2035c47501220044927828301ce122485284cd210d013623a8043009601340019099008e3c74a4b86d70e064a14079806100224a7485185b3073a066c81c8283010e06ac927404d800a3f8408181050669012e001909900961b5ca4b80471e39012e272800308364262023c04706de3eaa023c003213200147f0804709ca012c84d909f001e03bc22c829308ea102c0c5818d249640e43d282d902dd012e02380931e3a03ac78e84e50006426402180051fc2426c7d9842b0dae478c3818d1d018a01b424882c2808f00147f08159008645d480b806b214600147f081050006426484f909b081611d494e84f10e1a4b7468e4003808600147f080031f56050484d909f001e03bc0c6903911063c745c9842b0dae45d480b832900d6428a001c003008704547d580a5009602c485190a1000a3f84008909b09ce010c059845108c6427c84c82930efa409a021c0b12146428484d84e7014a00147f080472072041c08a8fab0316013484c8149213e010c0d040a58162029485140b1816204547d5846502ad02c624380051fc2011c81c8107022a3eac85080110162426405d80b7016a03dc0c5801d1e3a2e1c21684470df602fc29b8c04817702c484c81151f56004413380bb003a012c02a90331e3a4144308819b0506421c0f482610e764a14a4b909e817702c484c83bb090e00147f080472072041c08a8fab214200447108e230166062c5c386fb021a068c05d8eaf02f20ef429b816d035606b480b909719c21bc205dce211be502c671094c71be650c2023c1151f5602440028011008e428c24385510386039c05d818b255a06140168019005e047494080b1052a0d9465c829b20623e0205dd09f214204547d580472146121c2a891dd213200147f080bb202e04145c386fb23c6471c84d40bb808e428c0e18551090e024400881170fe63524169838b0945011e08a8fab0332011c08a8fab213e029485085a70ae600147f08dc908c6119484c945f098616dc5074047822a3eac84f80a52142169c23b818b1b9211442319099082e011c24987a52496206484d4047a13e428408a8fab031610a40528dc908c6426420b80051fc2011c22885a708ee058405e80bb01ea423407192b5202e421c82884e903d210fc2538190822b00147f0811502b340e40c6800e822b045405290a30aa23c74850909b082a121c84f800f03164ffc8a38171202d0456850909b213e104408a4051a14200147f08011037201f400c805102b2426472294cc822b426c85080051fc2427c007818b031a40e4071901702e2273c85185a7022905c60028fe11c42169408a90a30aa24ab42d8802f1be6450208ac4eb08ea06cc19481110f6e1ad429140e3836e4ffc899811728d616da052d0a1000a3f8478e803919f2427a041c87f00e5010e208909a801f427c07780051fc200fc02190a10106426420b84c318020c0c373800f0149020e02190a1213e03bc0028fe1007e024c84d841108ea0cf42288455213a02441da8083298e13641dd94512072137429b81151e3a038c11b4115876a01449dd8bda8107427c84d84752142004485185a716da0d2a021d09b213e00147f0803f08ea010c84c845908160cf2021c043002210840414043a13e03bc0028fe1007e3c746af90991726221402186d70dc2114422a87a9213a02440a0909b08ea12642d2811521460e74a2890390a6e038a08ac0ef08ea126419490172672045c08a41498006118c0088de1000a4a4c008800502e6) (q (ReplayFast.packedGroup 6 0x404c8a280cb01aa035ca5e883f19ae417c17984831c8d05e63fb9411186d00162fc800482e7107c8de4171a45e25620b7c091011a115c394889882db36246c586a882d3370483b939509b90576100810282b3030c029863080cb0194a234145a60e1aba08dc5e71db902de0a28653016d00fe08d803f16c5046e0ff811a82af126c5038280829f4c2c230414b844e0ce40014149889213b20a2c3cb243a22320a0c6b7131d046e0fd8b1081c300cc15d827d257a0d643ba8d9681b3079c000945303ce1ad494886bd07da4c844b681bd07da4a442b285190bae0504990925110ce168c40083e507aa075414e80d91c063b54070866122be086a070c21b118a0d34a1b811b01c10506948843b0a1639fc1f194530a1639fc0a0879b02c20f04960903b0fb21c7c35a90490d6a142c72d81230d7a25b40c781d511d9050628592911d1610ea09cd27512b1047e1728932823b126c07e8db703c5046e06c85cd169904668b18932822f364c159411580660d1c5da410d814a1a12083c56524ee49ca081c95f0d6a258200fceaf003d04060058d9681f300cc929834d044a07aa07bd02d128d03a625680e881e709c41a140ed8d260bba075c55d0aa903a6017844281c7017462b40df8bce318417040c5898a263a060d30510f102fe1cf81dc817b395c351943d029d02ee68892db08dd02de0ff85df10820b9a05ac3c703fe498c2a740a5814a14ac9c440b39c760102058c03306420cfa052c6bb0a564ec204ecea1064102563838e9d244d0206150905e80e301eca55403591ee271a00cc05928b100462f3830d0429001e40086468003001c33b80010c1a00442b386a900fe002c03840118032000400885b50b62005c3238569006a02041aa40358032000400885b50b62005c3238569006a02061098a00806b006400085e70022001c2b483e90aba0d0c5808eaf08ae2bac4c34019802216d42d880170c8e00042b483e90aca1834a5485e70bc601ec70183a5074e04fc02584a9006a00645419018806b1ad41f5401180021834a548007002207540eb807b257e48d435086ab2349004604a80010b4a001c2f3860d29521914303943311f648d4350816923c237fc3bb87910e2a1d2c395874521da116445886d3011203bc03286ce8003000400883a706aa000400883a7020219dc9b6854709f21bcc58081d9140206f401a85b50a82002c1164035915e26aa008c001020219dc01a801126da0bd4905938b0de6349c33682ab0f3900460008677013a151c08080350de607640de833f0c1a02043ba86a91b2a004409f8a831fde272a04ec645000100d6306807b0096183403d80350bc200040808db70576075433b87750d520e546ca85b50022318455b8a8300323fd47f9841d1de100d600083a50cee13e415d81d50c0e001c2f4920b286619a42e38645006a0e546ca844d1d5208e40a240018c0e001c33b860d012a075c0008081013a004482b8647014a4fac93880df0d51029604a83a90003183403d80070cee0e8c27c8647000248d433480790bd2284c23192a51bbd02763238607012a18340eb8081013a50ac21b409d812a183403d800103ae020401987d4812b191c303860d000e01fc10140078cee1954003854b042e472433b809d0c8d00666258af71412025462880191c622d3a003c0070c1a02941fd4007816247243798647014a1714a09860d000e52dc7be80190dda02cc2988016816744d4132820d1942143c17440b1814a4724a5b864704ca17ec2a5821303f2472433b869f252e18342e28ca10162189c13e83d1018202cc1698aee81633e1c1ed40a58c1a001c0528dd1279d02968e493cf0b6208fc32340a1930e51044754019803200bc65d93bc800f40c40038677013b37cc000c5b50b620002003c60d013a152c30385c502721a7ca5b8633042e01ec2f391c907220cfc8a783530006028400390c11e8102861c882f91e82435c86c840f10c5027634f92e30b8a457c2b289a7013a393426385e8813b0b341b4869f0b8a52dc319821722be15949718fbf06a64a0204dc3e707ba183a04cc69700e5015602980551c99020e33b86c280e3179c303846f00aa2552036cc0315822c940fd8b7280d701c4350806b0ac2457c3f4843d052a230482b401391ce004a035c56108d601ac041806c80e3158422088f900e20a443138625038a05f433782630aa6028424a408382f623043e0407386aa0caa036c0f9177101ae2b086a10d5248d4910806b002a197c0ba827d06ca029c259406b8ac2155c03585610d42311c2a9406b8e3648843f44051950647c2026c0330ae1012e01988db168a24d2023c4a1177d01162bc88aa808752a412440098b8218ac004403f94a207f45674013923a24c40fd89048023159c2b4829c801f29245648a750266379452b400984b60b241ae400597461ba2001c2fd0012062c0078fab213e004c00180f3007d000e001909d0022426ca0092dd0dc200240c5800f1f56004c0028fe11e1e00fe3778f1c80130044009909b000642740028fe1213e00248998f1d172600e407980828013427c00880132136000c84e80051fc2388471185a5001200fc7d5800f01de115488f818d081240e41628050807f3724354846719f5002684f8003213a426c23d8f1d17260022008c0130372004401f81db008600fc27280130372) (ReplayFast.packedGroup 6 0x22c437885d0d3e0214044915f0aca22b407f874704e607f4070408b822e21a409a869f019a212406580870116021435484f90aca22dc38c88ac826b0214044867b0cf219dc43788ad118603fc3a39322822f033442480cb010a02247be88ad01fe1db408488870c3a045c27c867b11823564437817f028604946c0411791462124043808b010a22dc6f787c70e42064c43784bd132216e42e281f911860f2c22e4109819a032c043808501120d5c994836106c621bc1b682c90cf621ec27c834d1ade504481b83a9256a3e4207fc0cd1092032c043808b010a1c7c3e281931bde21bc97e88b681d3000406540e18002230a066c1d50197209c35b8834817f270c05f807b202102fe05f9251224e270a05fc0cb017e198441e40cb817e19944e194110c1e4fcc61c40bf85960afa04fc027005e1a4413c409b80661a7499386491089017e33c8535124e3a1202cc3871f85014e09c892e80930aec10440238956032402480230a4e0164029869700be1412041c1d506a9017e02e86970066054c89780ca80a7012433c80c900a6017c01180590d2e12ac30583b280b3149c34b84ab1f4e39fc27f9155140e109a011c0830092017c34b84ab0cf2008c8a1805904221ffc61b82bb1f0101660118d970cf2008c02984ab1d82017c8328389095619e4011805f0d2e311402440238092017c0648697006612ac33486a529521dd401183c3019a51b427040238066012425586a500be52a43ba802328da0c54a3484e0804700cc02484ab0d4a0324029805f004600bca54877500621a8433486970c0a19146ee827d0fee13843988781013e446a011c4ab0d4a008c33480330cf2026c06692f700b2149405f40cd8d4219a434b803301a6097c3ba83c3062a0c64945409b8d4a19a434b803309563e9c270805901a64a543ba946d07850166350869700662a2c97b92f326e2446ca54809e809352f4024809b0e460f54255878b00b204bc92c88790d2e00cc33c8c77019a07d41aa90e90ee90336024809b24b221e4029869722d2012404d805924b221e402981550d2e01cc0668369033a09fa066d2c504f5026e02480591a4226aa02cc5271a42017c02980c90d2e12ac33c939702f249bc879910f0d4a0f940b994bd1ee20162024c04904f60aec3fb8c368107017c3074049932a020c34b8049095619e490885048093020c076809b1f4e032417f84e50e7a1ddc39c804900c603341d5827f1aaa481c39391cb02121c1436281e90e95033635084ab019a05ec8a080790126232c32340cd80661dd434b85090d4219a434b914100f20c5497a860481371a5c25584d70a09020ea5e805f00a6032434b8033095619e40a9808309ae016c07680cb14de4cec04d83f281971a8404f83b52815027e3ba91b900f1020e041813501da045c04f820706b60a0204fc0332339020e4ca8082812f15ac96b40839f4e054c14f813a80bf014c065904d019a52f402f81530b8e4d8c3ff809702aa027c13f405f80a603340418e4f00be21e41aa408380a6032c826808324a9033602980cb13c1020e26a923480bf183406685650ada017c07081dc80bf014c065904d0b9212ac04185c70cf200cc34b822f02a603342b2856b01d2092c021821504aa15b40aa805f013f027c0ed40e983da52f42f2816e819b48d4065c0330cd21a947fb94bf18921a94a5f86691fee014c065800b229e03341ac91a48197032c352800b0d42032434b84ab089a3d2c50990ed27f2084c36590df0a124b7c0c340cd80661dd403c8e4f09c5032e35294bf0cd23fdc00586a100a6032401984ab0cf2136c50980bf8bee312202cc5d512a2006ca5a4053819603fc06685270ffe19c47fb83d700a609fc02c80bf057603a2029c053013e02a431a80be81ff12ac056822900b209fa066c4ab20ee15b41eb8e4512ae26aa065c2d705aa0b2c3368679019631dc06687f7252e381a066c0cd0cda363c0ee40cd8cda365c16a82cb019a363c10f94b481d30b541658f80819b19c406582d70cda09542f48d971b1e0fa441d40cb819620fc7c440cb8cda3652064c0e9019a0b5c06580c90d3e363c09d40e98192016409a80530ffe0b840ee40c9819a032433884ab04520074915845a8193033416a82d7019252f463b80e91dbe05e42698e7081db344407f807c81d3033416a82d7019252f463b817909a61fdc338869f095619e46c3820f262a03a40ee817d01da183a0bec155063e0c4c2f740e985ae0b54a5e8c770ce213dc34b81bd0551032606682d705aa19c433c817d1e520324074817987aa49ba074c0cd0ce20b5416b817d0fee0b4c065803318ee0ab40bc80e9030a2f7c243818b29524bcc0c6831106e506363948cc283170b5410f4185819a0b5416b80cb0d3e095410f417d895605f20bcc0cd05ae0b5433884ab02f205f698a8edf0c4d05e6066817b06260c7c0bc87f70bde30da0bdc697223505e62558e4881af0b8c49740cd81ae1a7c82685c50ba6032c0bc8e4528e6035c0bc8e4509561a5c33c94bd019a05cc1f286d482f3149c066c0cd0d3e2e8482640d782f21a5c065869f209a035c2e284ab0cf20d14a5e86d50ffe04d40ee417981ae1a5c065869f209a171434f84ab0cf20d14a5e86d500a60b8206bc69f209a054c92a867909aa37ca065c1790d3e12ac3bc85d10ba60b2c066804f0262)))) (q (q (ReplayFast.packedGroup 6 0x3603485e7012e017417982cb00f619ec10580a1017a50f46b685cd00f20c545f2825d001a1812050c2cb009e01ec39280a1062a365c351866903821812050c0791b2d025e03d809119ae2cfc03c92ba80d30b2c03d80970d2a212c1968cd705ea08c434a803325b61dd4165867b00d2046c165838d013d025e165833105e902263078301001101561e581ff016e01541a08008810f0f1c1e44071800230da02ac0e500aa00cc00091e480ab03941a48033127600cc07283211291013e0278ec280a301040558cc1016500d601a826d04de38f201acded04d637c2017c1cd1b1100968c88cbb0291007600e84df06750076019811514c100269c480550012021c01294ad012e00d4017892101420074541813f0446014406980fb1d5e3fa47ec82691fc90076000800900aa0094a5680970aca007401780a1006a261c04389c7137a04cc2de845d1f3e51f4044402f804a025c4d694ad11d6021c05a8070803b1134018802f003a12bc76840b58aca19e46ca9057266e040c0b287271b9209fa038c0cb132e52b40048025130e23ac02a89c7269a01c4506409780124d3400089bd00e200044de855d00124d34a5688eb004a261c02a89c7141a265c256831d102219342c78591116a44d40b44025810e39844b58055138e00249a68097016a248400089bd004a057205ac2bb1ad5025e2b3808700124d3405a809702061a8c1ca89bd20ae365c09f80c0812f025c49088eb0172032e00089bc817301544e3800902164d3204bc0b50ace021c004934d012e04fc05c86a109f248d406540b991d6021c004934d135a059405c92350d52032e4de80c180e235f205cd3371af5025e05a88eb010e219c6cb922b266e26b40b28d7b0e4e025c07640b591d6021c02a89c700124d340918a8311fe030c4de80b50206042c49091131b2e48ac11489ad01da218205ac00918fe2a0a043c1f900124d3405c87db0ebe021c05a80090d4652b46ca8a82817300044de81f900aa458c4e340b580aa271c00089bd03f200249a6932b054d02261e083c7114225e2043c103009648ba02ad3891cc225ac004934d106200044de80550ace021c85a804b01123a84081922f0eb61f5c05a89211efa0aec11e8253132e1ebc4d6860f0a1611fc5418a84816b462c9fb89c28113002402580871cc225ac02a856700021a7c22f8351043637d43544087800226f4004934d00e307fc4844055800226f44c38e6112d600249a6805500663a8485a810303fe48bc3ad87d72742270c305854919850156004934d129601544e192ff216a0d440a540559296261c00089bd00124d3430590b5016a330a004c9cb293a002448789c2801302e44de8055020642d42f585bb010e503c4a5840100120b8415d80c10936090418786291c05002605c89bd00aa021ca07894b139642d408182c90d0e01c433d8921011207f400489971d2e271c25086b71be626b42ae89b4810f02e44de8071130e015408189cb106207e474f87d10fb61f943a480871242206c97688eb0d6e271c13a89b5054a09943234087817226f40388987216a07e474f8087132e0f2c3ec87b30b76272c343805502061adc4da92fd135a380c25089390c5222cc09194111295021e03880b900f6272c4188089014a082c08390c480e301ec02a8103139619ec91089ad0c1a26f403880870ade032c4cb8df30942271c07c85bd070a252c345876928c501c603d9221135a23ac0388d21019a252c04a940e819b34844cb84a100aa040c0b289cb08021adc1af89b50ae614a4457409580f60b2c1a6869704324392038d221135a015408188eb02ca272c33d89a3179645b43e3876f163203944a5834d281e504422590372892411c888859880ab272c02a91572189015605c89bd216a01c449081fd019a265c4c383cb059a272c35c896b00f6206c02a80a1173e0d344a5860b138605141138f97127e3eb2038c0cd132e261c05c89bd0796272c85a80710d7225ac15d86470c1618a44e18ea1012a252a066c3a10aca4e2205cc9cb00024312044c0b90111032e4e580cd12d64e2408e80ca819b0aec7f140cb815e19ec888915723b6040c1b88714810f04dc06589cb010e01eca4e408790621bcc2b6924d014a021c65e941b011209e489e870908b5032e03880c3814a030a043d24d1ace0bb404340b993963df48624089937a42d449081fd1396261c4e385bd2712022447580a10d7225ac03d80a524a20f0479b845d0fb200d438f91ff1cb502264e580f72939021e0278e0b0416043202ac0550171021604286bd010a03a407f8085010e042406686b5119d021e08480cb022e021404380890d3e04ec190809d00661ad4445917d10ea0d34a08915f01c204d2084c0e9010a032c08481f90196021435a940f027604e443a413b810a1ad407488c6827307fc04286b510bd04d609a8084822f04e40658085010e022409d80330d6a21d442f86bb117e000408b81ff22fa0274445413b81d2021408480ca8273032c09c89a7022d04e606580850d6a0214190940f03f20334467867b1b3204d635d88be822f03fc0424109864203fe35a88c681c3021c0448569206e40f2066d1631cea37da065c0850d6a225a042c08511221ae4469408b83923b92042c0cb01c2021446680cb1bee1fbc3f6876f021203fc443849f1159021608b88690196) (q (ReplayFast.packedGroup 6 0x202440687ad0f7e49246688e35008e26ba066c67b003a030400a86770cf23b4c6a28e6d1d7e38dc143841308ea091c28d940515462a9c54b85f10f55013e00a86470cf619dc009821b04ce1bd40608679009e3b4c6a28e6d1d7e38dc143841308ea091c28d9405019e17b406686ff153d033e33b86790cf603cc341869d10121f4c35a8aa10c6e2b02027c063036613c401fc0151d6e397c69a8e2b018e11dc1438247009d004e00a86770cf600fc13d80131c2213c470040cd8cee0c1201fc0150c8e00fc2fe80bd019500fe01f80cba6122a9a01fc0150cee183c03180c104f6032c20f803f1a3638247088df11bda38046fe9385036611dc5e8924b052500fe33b867b007d032e00a84b8818f00549c280f51a490306353850b0b6e195c33c865d09fe059a05ec0bd0182346c1238de8818309346dd40bd802a34946f882431c3902ee33b867b002502e61408012806b005401a8d5d1aa609a46ac40b7839a361205ac5311a81012e059867b06a2012a059c67b0cee03cc004404b8d4e19dc33c867b027e012a055c9650a2a29fa037c1331af9012e037816c802b012c00a86770cf6086c009848c8097002400a867b009619dc10d82b7015644ac6fa40ab802a19dc33d809481433a042098e78813719dc307407d8eae01ae35d80d6803323fc00c80b30ad605341f3897680b303cc15e404982e224ba021c123008500962af84ad232232ec01289b30e85010e35d8052805701ac3ca87e8802301c4005c0010cee20fc04d80110c1a1bcc024800b0086016411680df0055010e008860d000201f4015c043005501f606780d10092179c6f382e080173ad433b800b0d52183412781010de6000403e80df0469012615d80110c1a1bcc000867701a64834005824f0d5201f406f802b8056413a008c6f30092026c15d86770c1a09f400586470c0e1aa42328c110c861bcc050818310f220fc1bb8011054627aa050c2bb0cee183413e800b0c8e000404d86070d5211946088643246e040443c85e30de60ddc151839905b60da49be89450cea0dec34c409b9e9a19dc35091790091025635a806c802f1ad45fc400d95d6021408180330d6a026c9c78095107e008c050812903aa073c1c381d701ce165470180170a5216d40069371078a20bc0b640a181420aec0ea820881430d3415d80230002159c32381d5027e20bc0e7811d0e5e1aa46878d8504f64c2c37a8181150235fc6bc89af048e1a2204ad38f0002026c01986b5012a1494294800d057a01b410d81d50ace02ec39e813f105e069204ac0330d6a0214081809b271e02ac0008697016e075474380b5053a028411280950956270205bc00100660d3415e806d0436383c70691108157000427280330a1602ac1a682bd00da086c45781d5023a075c39e859d1b2e073444a40ab8a16000401981d5016a0a74055869f057a365404a40ab8a1602d405581d5108626bc05b884d11a221ac7da88a6816f142c05a800103aa0a7405c80b7053a0004019816b2642025415e40b9801a08841f540b78a161a5c32380170dea0cac0eb8cb8816b214c457816b03ae191c65c83a8815719b432f911105960004050c0330579026e35d86b5136e1ad4055803301421ad434e868301ba243c5b3809b03fe2aa2055c0d91efa4172050c00128a502167508aea80cb0214032409f810a2e6a010c0850041025e0428c2e81130214930407f810a448a034c08507f9017604287ce80b70214927404f810a499a022c085242d00be0178e84805714cc0118534801b001403d93d9032a001633d802b000a1f341c44005801a01ec00294a9244651d2002c005024d00ae0f0800521bd003600280330e5252a46b740058056022434a92db000a0b2c03d867b0066003402287751c7e016c087847d09a219d4416933a808b0014044800d05961a5433d83170632013c537804505960014044800d0d2a0c5c18c804f107a0bea022d0a705f5003634a8045062e0c64006804f8cd20f0ca34400d8d2a0b2c33d8a6f0019011602e869525b60b2c33d80330eea29bc08d864b013e2e3404b8c768057000403f829e801b017402240058112001403482cb00f61a540069475009e52241188607297a00ac13f873100f100ae33d8a6f0055013e03d94750d2a0b2c18a807b19ae181c02786050c8a35cc140404f8cf619a42e783b90057404c23e400d8d2a001403482cb00f619ec006805b0056382c096804f184a0b042e686070c8a339c302831528d1013e0068069000a00ac09682cb1c16016c34a92db0cf6013c303847c809f0b2c3358113009e5222015d2db00f600ac05086070f85028602d8695059619ec09884d1009e0ccc66b81132675013e34a82cb0cf608c42fc8edf28e219d2015c05b0d2a0b2c03d867b184a0b0430386450f8604c426885cd267618148909468801b26ec002c0050d2a0cc2002c33100ba01a417992db059601ec33d82ff0bd6179c002829907ea04ac67380e300560edc9cc87830e721cbc03c91a50f0e2f9408282770c8e32e44028814800b179c034805d05e64b6ca3782cb0cf6025c05082670416013c0068f030e620ed4a1e81210b96114414a80ab291208cc002872f15161c54395879108e21224369930101de10ba055c07b1b2e4b1c13e40a180ba0b2c33d80c7043a4e7419985cf0ad6181415191d50d51) (ReplayFast.packedGroup 6 0x4a144fc8d9d007237e40a78d8c8063007400780150cee19e433d80310a52524c32384270ff600ec10d8383261635dc30080a7015e46c4131801d001e14a427280370e9a195c33c867b0cba2d045f782ff0736094400d87c88063007400780070cb6195c00d8013002a1a9c33b865f0cb219ec0188033066601cc0e384f702a600d421391b707c20f4c3238c7709161614372860103ed00d600a800f002613dc0e3801d000e1a9c33b865b0cb219e401a94130b0a167c222803d009635dc213404b802a09ea01ac00f002613dc0e380150c8e001c00e80130d4e196424582050b0900c632f800706d6005433d93b30061003e353865d000e00d42ac800e806b003c04880150c8e0074003801b0c16004c33b865f0cf6230401a82a30392024c65c89eb15ea110417f8033073600f413d81d10ffa1f7433c867b04a100f633b867b057a002201ac007002a191c00e801b001e10a431480130cee19ec32e804b007a50bc2d9842707821b9413e8601017a00d45228e7b148d012e00980150c8e122c2d0403d802a191c00e801b001e0244009848b0cee19e433d8593007a03442d98e1303ae109c02581631c5900f6009800f0b260054323801d0122122c003865d04c603ac89a8426801f004c00a8647091618b2003c013002a070c0078551000e003c02786e50026007401e8426809f013c009800f0aa2070c00a8006809f004c0078551090e023c00e865b0cae1974027850527fe273c0e98b471bbd013e009800f003a00f629489ce8077006c027400f8026070c00e865b0c16005435386770cbe19ec32e8627008e024c1b2800f0076086c985827d19d20664276403b802a346c13d80ba806f005405b8e6a801f00f400e865b0c16004c31380470126070c00a805504f6003c05d8df0801f004c0e1865f06ca00dc0078056806f00e401b803b1aa646646be400f850e005413d801b017a00749c28161081219dc33d80750dbe4854158839b06861af40074057803602f400e84091c4a38641448de9007609a44f840558cbe0d9400a86a70cee19e433d865d0706086c98586011aee02bc2768ce8807b018432f801d0cb6006c30580130c4e011c04983650386102400a803d270a109c02a80571c5638a47198e251c5e11d4144845300d206c42d58da280af007420486770cf6091c143917f13f2099c36f821b242a0ac41cd80bb0919015600e84270cb6006c30580130c4e011c0498409002a399c72f8e5d1cb238f47318e1d08ea0a342298069036216ac6d4403d807200f401b8d9123323592023c0150c8d00c633b80aa8037007420480150cee19e4323860b0dea4f6c97f827b003600c401980bb1a3638246f88e0120ce37b46fa806108ea0a1418c83151b3e37e40d88bd100d24a1422883f729ad00fe151808a80430d3c739401d803a330c0108415083a3ada010c01d198634f42088d34803b007469a8cc3004234c42058d3c8043026c33b8679003a19ec0108b5d002a19dc33d80b91a3500862f586770cf2005469280130cf6015c37286471a7a0fd469c848b0c8217f406384730706347c68d80890352379a00ec01d1d7619e429a85b300250076661801308263b3c2d986791986104c29a8ece8027007400980b31a51004e00e803f0026344c69a80671a7a351423b80c709ca19ec0108d310526492c1a88317063201546964021818200746a080131a2634f46a28477018e19dc33c841f0a6a0fbc14c85a508a246e424b87011a5a1e8468f81b500c9007601f80c1002a191c33b86570cf219740309385257202cc023805d0812104c20c801d07de0a6422884ff01423afc72f8535237211dc2d28e930042125a02eccc30166139400a86570cba13fc20f805d1cf239dc72a83ad007a101412682471bea1bd4001405d802a19ec1a88317063201747518e5d1d5a3a3c7148475051206d4123809e80bb005401e805d1d7e397c7498e2b08ee06d41448247012d017601e8061002a11d414983ad2496101402d80551cda091c71b405b802a38941238e5880ab00540da807f00b60a2470e4047816600549c284e50cf63b3c7698e811d6e12040238cc3083e0d4475383170632347474c8e33249601fa023ced3090202cc74080151cce4e1433b86790812103c75382990e0246e47198e99048e0a1c0da81510bd6183a01fc6a7007e16dc9d6403f81660054023938500c200fc20480130cf219ec29785a500aa36b46d48dbf1b860d5423b83a3093236c4010c7a10512008202ac0150c16191c33b867b267200b498593db009f02f485a4047802a00fc2048013018219e46928d3d1a8a344c6a080c708ee34d403380b30a5e45d469485a51a2e3a2424c81af1a5a1e84144805c807f030433c80b5198619e42988cec803b3a8c75384131a61004e0a392b900c6030400a86470c5219dc33d801303f252ec10d930b0dea099c027801d019a06cc01f80cb008e015431c860f0812028c33b8cc70cf62d9433c8c9503f200549788a17024a10d46878d851afe0f348bf40a3802a191c31d865b168e1974709824502ee028c13140558cee331c33d8b65002a1a9c32f865d199e07cc30a8bfd08522304a69855304fa060c05785f2808f19ec00e86772962011c35a8679090206cc33d8c9716ce1aec0888054808f19e433d86b516ce31e428c800d192e132c50c80150cba))) (q (ReplayFast.packedGroup 6 0x1628c800526c2003440487d3002a07e400282cf0d7a004c97440158006004c00a82cb05f60a740cf827e802b000c009829d000a005401b83550eea126c0d391650501005661c8005802608ec00688090eae004c0fc8005002a1ad404e8fa4802b000c15d8014800b07e400182bb0026001400ad41106b209f2002c013001a20240028cc3227e0f2c3ab87d3013a182c74f8bf1245e2d5a002c00d10121d5c0098409000a08ec0fc809d227e021c9178bec8027000c28c801305ba00546618029002e1a8c169802f006a00ac6598020805f31fc00bc0170ac21a8401740178052004c28c800d10121efc3b38757100e0bfc2288003000e005c01d8031008e12942de85bf0d6a1af4518816522da37ec92285450afe06d4147837d086616343b8403180621ad428c800300462692018c519001a20243ab8013002e48bc0ff87ad002a330c00382b917f5005e00b81230a32004c0068809247e07fc35a8a76802f14640068809002600a43e9803303fe00c4009803303fe005c01492cd14e616f400981ff0a32000c0118a6d093a004c16e8519001a20243ab88070d061b2416f86bb2226014a019c519001a202401487d322c61ad460b4031878240ec53940178a32003440487ad002a330c00382b9002d00a628c800d1012004c01481f90c2d00a601480150006175c61c82530c1d00a634f80150006175c170802f08ca39c2013c1ff14f9005600180270026146400688090eae00ec35a86bd002a00c400f8be0804f00b40098519001a2024013923f03fe46aa013c2dd0a01004e28c800d10121f4c00180330b0e0b2c0168013004e00a402590b1282225a2025c3d3246100a68b181f905f63944858402780661464001800d10121f4c013916303f240ec1e08e510026503c014922126b500a66ba8c36804f00cc02a92fd0066161c02a8567000600b428c8013004e00a402580ad009e11a4972848900ae4ad43234057a81e2c02027c0070b0e003440487ad00060f0402780d9255e4f4202ac0130fc1012e00980030a3209fc02581e30fc1012e0fc800d10121f4c03b402981b60d344b440278b0e00b4001800d10121f4c0468091297a214c6a381f9234a458c45d86bf111e504492990888027004c01380330b0e000c34f8035005a14bc014869f006a0d9c28c402984ae109a009c03300061a7c01a85190bae004c61b40278066161c001869f006a14641f0804b00aa00a401380d51dc64be4989405587a60f84016804f0ade3a6a027c173027a08aa025c0330b0e1a7c01a802d02be488428c83c1001a20243d68007255e00cc2c3802d0d3e00d49a9403380661a7c01a934e80671464006880d000624cc43e934280071ad45758321001a20243ab80330bae000c04e8ae7009601b49178ad28097012c5758003165a0c8400688090fa6175ca07822503f2227431c8e9f1651000e0258aeb0642003440487d30bae4eb40278587281e08940fc913d043a3a7c0f880030c16341a001cf050006116a027caeb0642012c019800d1012186c3e985d700da24cc74f93f716ed012e5758321001a20243e985d722c607e4a078094808f1a0c1574045800e2c5c2bb8b0e807f180c08c403d8042330a00fc879089600f415d877500661a84003869f0d4607541d4894f24e202a4057874125e6007a01ec39b07461c5403c83a70f06019c350869f04ce1dcc14492051fc63abc87684710da6011201dd22f03f2394201cc3970b0d000e0018d98806f000c94b403580064442018c003222900be00186a8805b18340168867005e14549b9402f90ce48ac2b58d21006216641228829005e457a018c829014a05641ee80310726067c0f14031905200b49158d210b32363c01782450a2a1bcc18d402f89362052016c3dd005e20a4018849b084e14ac0568011005a087c43c8c36805b00c4017882907ba02b4918802d272619ac6cb4031805e20a424d83dd1a42182c213852b076248842cc856b006220548af4031848a062418d800d10121f4c74f81f906cd00be41488510185008635d8ae9018a4d4200dc01b00024e3a00dc01b15d500764d0801b8d6a0c844df4015800607ba009d40f069a01ec15d8ee30432072a007d4b722e61714255856b1c2e2dfa003c0090d6a26ba001c047000e19dc33d800304ae086a001c01b000e10940078015039a139400980030cf219ec54181670cf6020a00ac013000e005433b867b1c1a04cc24d8280801f001c95e8015001e0a0400986770cf601ba00dd33f000d004e003800301fa001c00a86a70cee19ec0ab849b1b6e0d542378058801f126c00340038166000c00780070cae19e433d865d084a3a140b384e50a0a00bc0879438801f017c001ce79000e000c2128cc31d02102c4418e7680073a0400386a70b063a142db80fd0916390473c8411001e330c001860b0101003e00380fd002a395474080f50b4a11d420884990f4e4854503857b1be9001e00a86790cf6004c00e800f09ca00840e480070a521654323842705461fec0e9903f027e0d0c1aa802e800f0054323801300420724003801b002a1a9c32f848b007e0a8c46089eb17ca0bfc019839b006234a472a80030ea23902018c3a3004300c4007801b0cbe19ec01a80990686008201ac0150062396400d8e25050e34b4078805b003a102433b86790cf60e6c1d482b10e9e) (q (ReplayFast.packedGroup 5 0x140268003001a03244048757000e0a740fc906305d5001e0028001019200a40ba800320c6003440487ad01921a7c001867f006a001c2d4914d22f60502005c02900064f4c35a802900021af40058b48800300a4000800f00064f4a000c029001e0004574400f805246ac007821b002600540fd8029009a000c09f906305d63f4c3af8351101e003200ac00f00062472009c029001e086c14e802d0026183a007c001002a46ac00781fb0052013400d8017001900560388ea10035003e000800f053a07e400a8029009a006c0068ea1002f20243ab8016801f001402680010036003440482ad0eae1efc00c856b07ce003c608850d07be0114214853f000d0066014860d198600040268020802b00045764013a7ee0016026801b000a007c009803900a207e400a800d10121d5c00b8005003e3424009c01b15d63a845758005001600a400f8019003600344048757002a0014026801300860532009c01f104a1a8400d8015000a32ec8c88539004a4d8c0094019804e00a400a801b001a20243ab8005009a006402081f9002d0066011801f00320012014c3010009009e042801a80472bac0058004803f00141808005002a0134379860d0079005e35d8048802b00040024013805a12b42999478800b514c001c0b10026001400a866f095e12b422d80030a32003440487d30026008c14e81f922c625a2001c519001a20243e9801300460a740028003002e146400688090fa6004c011829d03f2176c3288757000a007c7be806a803f146400688090fa6004c011829d03f2007a011c0150cd6363c00240158a320054002800d10121f4c2c380230052004c14e81f90bbe0f044238c38804715b49268c352841005600688090eae1f4c0028013005e0a740188033024600548f583c12076008c2ec4015806200a40158027000a00c4009802f053a00cc014812f099e003440487d3002a24cc59e8cc3108e2d0a019c03100560014009802f053a00a400688090fa64c541e0903b126607fc35e8a7880630014009802f077e0a72017c00d10121f4c00a800503f2177c1e083c71986211c9d6402b802a003440487d30bbe0f0400283c71986211c8b185ad0053003440487d3002608ec0028003002e004c002823b002a003440487d303f2177c1e083c71986211c2ed865100f9008e328811e803f1d5c01f401580261af4974809d0d7a00140098003002a4ba400f8d8e802b056c009829d001a20243e9800500061af4974922b002e005435a8bf2802b001c0ad800d10121efc00280030046004c00a8b5b16aa16044f4401783f2008c2eb834d121e3a7c05f40158026056c14e84390019) (ReplayFast.packedGroup 1 0x122df400180110001000e003800b000a1a7c02680030d6a33f45148d951952144426540078006007401480010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40215 : (runProg 6 (evenMask 217) (s40215,get4 s40215 0) p40215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h85 h94 h99 h104 h116 h118 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s40215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7148,(R u1 Z5 1)⟩,⟨Z882,Z4985,Z882,Z882⟩,⟨Z1788,Z5559,Z1788,Z1788⟩,⟨Z2652,(R Z6374 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4392,(R Z7557 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5128 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5737 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6550 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7808 u104 104),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1346,Z5268,Z1346,Z1346⟩,⟨(R Z2237 u99 99),(R Z5859 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3417,(R Z6759 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z646,(R (R Z4852 u12 12) u76 76),Z646,Z646⟩,⟨Z1580,Z5420,Z1580,Z1580⟩,⟨Z2413,(R Z6122 u85 85),Z2413,Z2413⟩,⟨Z3641,(R Z6896 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4000 u12 12) u76 76),Z7262,(R u65 Z25 65)⟩,⟨Z915,Z5036,Z915,Z915⟩,⟨Z1859,(R Z5606 u124 124),Z1859,Z1859⟩,⟨(R Z2766 u118 118),Z6410,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z286,Z4524,Z7593,Z286⟩,⟨(R u71 Z1174 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5772 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4782 u12 12) u76 76) u124 124),Z436,Z436⟩,⟨Z1381,(R Z5297 u127 127),Z1381,Z1381⟩,⟨(R Z2264 u12 12),Z5980,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3458,(R Z6811 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4871 u12 12) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1637,Z5439,Z1637,Z1637⟩,⟨(R Z2452 u127 127),Z6180,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3689,(R Z6954 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R Z7337 u85 85),(R u1 Z41 1)⟩,⟨Z972,(R Z5065 u84 84),Z972,Z972⟩,⟨Z1905,(R Z5645 u124 124),Z1905,Z1905⟩,⟨(R u120 Z2858 120),(R Z6454 u85 85),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4686 u124 124),Z7688,(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R (R Z5182 u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2138,Z5797,Z2138,Z2138⟩,⟨Z3317,(R Z6644 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4803 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1403,Z5344,Z1403,Z1403⟩,⟨(R (R Z2318 u46 46) u61 61),Z6014,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,Z6839,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4894 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5492 u124 124),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z6216 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z6995,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4188 u84 84) u127 127),Z7512,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5093 u84 84),Z1046,Z1046⟩,⟨Z1955,(R Z5686 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2954 121),(R Z6508 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4741 u12 12) u76 76),Z7742,(R u71 Z330 71)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨Z2187,Z5828,Z2187,Z2187⟩,⟨Z3359,Z6717,Z3359,Z3359⟩⟩,⟨⟨Z599,(R (R (R Z4825 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5381 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6062,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,(R Z6865 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4928,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1751,(R Z5520 u127 127),Z1751,Z1751⟩,⟨(R u116 Z2589 116),(R Z6276 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3787,Z7097,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7158 u104 104),(R u1 Z13 1)⟩,⟨Z889,(R Z5000 u124 124),Z889,Z889⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨(R u116 Z2695 116),(R Z6382 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4418 u127 127),(R Z7572 u85 85),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5746 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6558,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R Z5275 u124 124),Z1353,Z1353⟩,⟨(R Z2241 u99 99),(R (R Z5868 u124 124) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3427,Z6793,Z3427,Z3427⟩⟩,⟨⟨Z651,(R (R (R Z4858 u12 12) u76 76) u127 127),Z651,Z651⟩,⟨Z1585,Z5425,Z1585,Z1585⟩,⟨Z2425,Z6130,Z2425,Z2425⟩,⟨Z3647,Z6909,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4024 u12 12) u76 76),Z7268,(R u65 Z29 65)⟩,⟨Z938,(R Z5046 u127 127),Z938,Z938⟩,⟨Z1871,(R Z5616 u127 127),Z1871,Z1871⟩,⟨Z2825,Z6418,Z2825,Z2825⟩⟩,⟨⟨Z290,Z4566,(R Z7605 u99 99),Z290⟩,⟨Z1193,(R (R Z5164 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u57 Z2102 57),(R Z5778 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6612 u104 104),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4787 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,(R Z5306 u127 127),Z1388,Z1388⟩,⟨Z2273,Z5990,Z2273,Z2273⟩,⟨Z3500,Z6817,Z3500,Z3500⟩⟩,⟨⟨Z705,(R (R Z4877 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5453 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u64 Z2460 64),Z6190,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3696,(R Z6959 u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4115 u124 124),Z7367,(R u1 Z45 1)⟩,⟨Z978,(R (R Z5071 u84 84) u124 124),Z978,Z978⟩,⟨Z1920,(R (R Z5652 u124 124) u127 127),Z1920,Z1920⟩,⟨(R u57 Z2939 57),(R (R Z6468 u85 85) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4692 u127 127),Z7701,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5188 u84 84) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5806 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4807 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1412,(R Z5351 u127 127),Z1412,Z1412⟩,⟨Z2325,Z6028,Z2325,Z2325⟩,⟨Z3534,(R Z6843 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5501 u124 124),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,(R (R Z7017 u99 99) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4247 u124 124),Z7518,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R Z5101 u84 84) u127 127),Z1077,Z1077⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5700 u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R Z6516 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R (R Z4747 u12 12) u76 76),(R (R Z7749 u99 99) u104 104),Z334⟩,⟨(R (R Z1313 u30 30) u58 58),Z5237,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,(R (R Z5837 u124 124) u127 127),Z2196,Z2196⟩,⟨Z3376,(R Z6724 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z618,(R (R Z4834 u12 12) u76 76),Z618,Z618⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5395 u124 124),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u126 Z2390 126),(R Z6076 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3593,Z6878,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z4941,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5530 u124 124),Z1756,Z1756⟩,⟨(R Z2611 u118 118),Z6350,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3805,Z7122,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7179,(R u1 Z17 1)⟩,⟨Z907,Z5015,Z907,Z907⟩,⟨Z1823,Z5577,Z1823,Z1823⟩,⟨Z2719,Z6390,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4463 u124 124),Z7582,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5144 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2051 u56 56),Z5754,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3034 57),Z6572,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4770 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5279,Z1369,Z1369⟩,⟨Z2245,Z5960,Z2245,Z2245⟩,⟨Z3443,(R Z6799 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4862 u12 12) u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),(R Z5430 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2429,Z6138,Z2429,Z2429⟩,⟨Z3663,(R Z6920 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4044 u12 12) u76 76) u124 124),(R Z7308 u85 85),(R u65 Z33 65)⟩,⟨Z958,(R Z5053 u127 127),Z958,Z958⟩,⟨Z1893,(R Z5630 u124 124),Z1893,Z1893⟩,⟨Z2842,Z6428,Z2842,Z2842⟩⟩,⟨⟨Z294,(R Z4619 u127 127),(R Z7614 u99 99),Z294⟩,⟨(R Z1207 u56 56),(R (R Z5171 u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2119 121),(R Z5785 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6626,Z3231,Z3231⟩⟩,⟨⟨Z476,(R (R Z4793 u12 12) u76 76),Z476,Z476⟩,⟨Z1392,Z5314,Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u124 124),Z5998,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3506,Z6829,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4883 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5472 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2484 80),Z6198,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3712,Z6970,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4124 u84 84),Z7491,(R u65 Z65 65)⟩,⟨Z987,(R Z5079 u84 84),Z987,Z987⟩,⟨Z1924,(R Z5670 u124 124),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6484 u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4720 u127 127),(R Z7714 u99 99),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z5206 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R Z5813 u127 127),Z2171,Z2171⟩,⟨Z3326,(R Z6676 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4815 u12 12) u76 76),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5362 u127 127),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3550,(R Z6849 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z798 80),(R Z4906 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1735,(R (R Z5508 u124 124) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2550 121),(R Z6248 u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3775,Z7084,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4308 u124 124),(R Z7526 u104 104),(R Z162 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5108 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4752 u12 12) u76 76) u84 84),Z7763,(R u7 Z340 7)⟩,⟨Z1322,(R Z5245 u124 124),Z1322,Z1322⟩,⟨Z2207,Z5843,Z2207,Z2207⟩,⟨Z3384,Z6738,Z3384,Z3384⟩⟩,⟨⟨Z624,(R (R Z4839 u12 12) u76 76),Z624,Z624⟩,⟨Z1557,(R Z5406 u124 124),Z1557,Z1557⟩,⟨Z2396,Z6088,Z2396,Z2396⟩,⟨Z3608,Z6888,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),Z4953,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨Z2633,Z6358,Z2633,Z2633⟩,⟨Z3818,Z7129,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7223,(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R Z5028 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1831,(R (R Z5586 u124 124) u127 127),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6402 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4472,Z7589,Z269⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z5762,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z6582 u104 104),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4776 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5290 u124 124),Z1375,Z1375⟩,⟨Z2253,Z5968,Z2253,Z2253⟩,⟨Z3451,(R Z6806 u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1605 u127 127),Z5435,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2448 u127 127),Z6160,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3674,(R Z6947 u85 85),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u84 84),Z7322,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5061 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R Z5637 u127 127),Z1898,Z1898⟩,⟨(R u120 Z2852 120),Z6440,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z298,(R Z4648 u127 127),(R Z7643 u85 85),Z298⟩,⟨Z1222,(R (R Z5177 u84 84) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6636 u99 99) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z486,(R (R Z4799 u12 12) u76 76),Z486,Z486⟩,⟨Z1396,(R Z5326 u127 127),Z1396,Z1396⟩,⟨Z2308,Z6006,Z2308,Z2308⟩,⟨Z3519,(R Z6834 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4889 u12 12) u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6206 u99 99),Z2507,Z2507⟩,⟨Z3727,Z6983,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u84 84),(R Z7503 u85 85),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z5087 u84 84) u127 127),Z1030,Z1030⟩,⟨Z1937,(R Z5678 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6498,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4736 u12 12) u76 76),(R Z7734 u99 99),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5215,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5821 u124 124),Z2180,Z2180⟩,⟨Z3352,Z6700,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4819 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1458,(R Z5371 u124 124),Z1458,Z1458⟩,⟨Z2346,(R Z6054 u85 85),Z2346,Z2346⟩,⟨Z3566,(R Z6858 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4921,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1744,Z5515,Z1744,Z1744⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6260,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7089,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4348,Z7543,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5123 u84 84),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u7 Z1987 7),(R Z5724 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7778 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1338,(R Z5257 u127 127),Z1338,Z1338⟩,⟨Z2225,(R Z5849 u127 127),Z2225,Z2225⟩,⟨Z3390,Z6744,Z3390,Z3390⟩⟩,⟨⟨Z632,(R (R (R Z4847 u12 12) u76 76) u124 124),Z632,Z632⟩,⟨Z1574,(R Z5413 u124 124),Z1574,Z1574⟩,⟨Z2407,Z6106,Z2407,Z2407⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z4964 u124 124),Z864,Z864⟩,⟨Z1764,(R Z5550 u127 127),Z1764,Z1764⟩,⟨(R u116 Z2643 116),Z6366,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3825,Z7136,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,Z7149,(R u1 Z6 1)⟩,⟨Z884,(R Z4989 u124 124),Z884,Z884⟩,⟨Z1789,Z5561,Z1789,Z1789⟩,⟨Z2657,(R Z6376 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4402,Z7561,(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z5132 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5741 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6552 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z7823 u99 99) u104 104),Z387⟩,⟨Z1347,Z5269,Z1347,Z1347⟩,⟨Z2238,(R (R Z5862 u124 124) u127 127),Z2238,Z2238⟩,⟨Z3422,Z6760,Z3422,Z3422⟩⟩,⟨⟨Z647,(R (R Z4853 u12 12) u76 76),Z647,Z647⟩,⟨Z1581,Z5421,Z1581,Z1581⟩,⟨Z2415,(R Z6124 u85 85),Z2415,Z2415⟩,⟨Z3642,Z6897,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u12 12) u76 76),(R Z7265 u99 99),(R u65 Z26 65)⟩,⟨(R Z916 u84 84),(R Z5040 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5607 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2767 u85 85) u118 118),Z6412,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩⟩,⟨⟨Z287,(R Z4547 u124 124),Z7594,Z287⟩,⟨(R u71 Z1175 71),(R Z5159 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R Z5773 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4783 u12 12) u76 76) u127 127),Z440,Z440⟩,⟨Z1384,(R Z5301 u124 124),Z1384,Z1384⟩,⟨(R Z2267 u12 12),(R Z5984 u85 85),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3489,Z6812,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4874 u12 12) u76 76) u124 124),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1638 80),(R Z5441 u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2453 u127 127),Z6182,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3690,Z6955,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,Z7349,(R u1 Z42 1)⟩,⟨Z973,(R Z5066 u84 84),Z973,Z973⟩,⟨Z1908,(R Z5646 u127 127),Z1908,Z1908⟩,⟨(R Z2877 u127 127),(R Z6456 u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4687 u124 124),Z7691,(R u7 Z314 7)⟩,⟨Z1235,(R Z5183 u84 84),Z1235,Z1235⟩,⟨Z2151,(R Z5800 u124 124),Z2151,Z2151⟩,⟨Z3318,(R Z6650 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z491,(R (R Z4804 u12 12) u76 76),Z491,Z491⟩,⟨Z1405,Z5345,Z1405,Z1405⟩,⟨(R (R Z2319 u46 46) u61 61),Z6016,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3530,Z6840,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1718,(R Z5493 u127 127),Z1718,Z1718⟩,⟨(R u121 Z2535 121),Z6222,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z6996 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,Z7513,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5095 u84 84),Z1047,Z1047⟩,⟨Z1957,(R Z5691 u124 124),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6510,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4742 u12 12) u76 76),(R Z7743 u104 104),(R u71 Z331 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5227,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2188,(R Z5831 u127 127),Z2188,Z2188⟩,⟨Z3372,(R Z6719 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z602,(R (R Z4826 u12 12) u76 76),Z602,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),Z5384,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6068,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3581,(R Z6866 u99 99),Z3581,Z3581⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4931,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨(R u116 Z2590 116),Z6280,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3792,(R Z7107 u85 85),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7163 u104 104),(R u1 Z14 1)⟩,⟨Z895,(R Z5010 u124 124),Z895,Z895⟩,⟨Z1819,(R Z5571 u127 127),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6384 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4419 u127 127),(R Z7574 u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5138 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5748 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z6560,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5276 u127 127),Z1358,Z1358⟩,⟨Z2242,(R (R Z5871 u124 124) u127 127),Z2242,Z2242⟩,⟨Z3428,(R Z6794 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R Z4859 u12 12) u76 76),Z652,Z652⟩,⟨Z1590,Z5426,Z1590,Z1590⟩,⟨Z2426,Z6132,Z2426,Z2426⟩,⟨Z3649,Z6911,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4028 u12 12) u76 76),(R (R Z7273 u99 99) u104 104),(R u65 Z30 65)⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨Z1879,(R Z5623 u124 124),Z1879,Z1879⟩,⟨Z2836,(R Z6422 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z291,(R Z4582 u124 124),(R Z7607 u104 104),Z291⟩,⟨Z1203,(R Z5165 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2112 121),(R Z5781 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3219 64),Z6616,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4788 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1389,(R Z5308 u124 124),Z1389,Z1389⟩,⟨Z2279,Z5992,Z2279,Z2279⟩,⟨Z3501,(R Z6818 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4879 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5462 u124 124),Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z6192,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3707,Z6961,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4118 u127 127),Z7392,(R u65 Z62 65)⟩,⟨Z981,(R (R Z5072 u84 84) u127 127),Z981,Z981⟩,⟨Z1921,(R Z5661 u124 124),Z1921,Z1921⟩,⟨(R u57 Z2940 57),(R Z6472 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4707 u127 127),(R Z7707 u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R Z5189 u84 84) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5809 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z6670,Z3322,Z3322⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4811 u12 12) u76 76) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1419 u12 12),Z5353,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3545,Z6844,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1729,(R Z5502 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6238,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,(R Z7018 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u127 127),Z7519,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5102 u84 84),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5701 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6518,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4749 u12 12) u76 76) u124 124),(R Z7754 u104 104),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5239,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,Z5839,Z2198,Z2198⟩,⟨Z3378,(R Z6726 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z620,(R (R (R Z4836 u12 12) u76 76) u124 124),Z620,Z620⟩,⟨(R Z1499 u85 85),(R Z5396 u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3594,Z6884,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),Z4946,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5531 u127 127),Z1757,Z1757⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3806,(R Z7123 u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7185,(R u1 Z18 1)⟩,⟨Z908,(R Z5019 u124 124),Z908,Z908⟩,⟨Z1825,(R Z5580 u127 127),Z1825,Z1825⟩,⟨Z2731,Z6392,Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z4464 u124 124),Z7584,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z5755,Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z6574 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5281,Z1370,Z1370⟩,⟨Z2247,Z5962,Z2247,Z2247⟩,⟨Z3445,(R Z6801 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4863 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u127 127),Z5432,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2431,(R Z6144 u99 99),Z2431,Z2431⟩,⟨Z3665,Z6921,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7309,(R u65 Z34 65)⟩,⟨Z961,(R (R Z5056 u124 124) u127 127),Z961,Z961⟩,⟨Z1894,(R Z5631 u127 127),Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z6430 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z295,Z4628,Z7627,Z295⟩,⟨Z1210,(R Z5172 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R (R Z5788 u124 124) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3237 u61 61),Z6628,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z483,(R (R Z4795 u12 12) u76 76),Z483,Z483⟩,⟨Z1393,Z5316,Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u124 124),Z6000,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3509,Z6831,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4885 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5476,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2487 80),Z6200,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3713,(R Z6971 u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u84 84),(R Z7494 u99 99),(R u65 Z66 65)⟩,⟨(R Z992 u52 52),(R Z5081 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1925,(R Z5671 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z6492 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4731 u124 124) u127 127),(R Z7723 u104 104),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5207 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,(R (R Z5816 u124 124) u127 127),Z2173,Z2173⟩,⟨Z3328,(R Z6678 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z535,(R (R Z4816 u12 12) u76 76),Z535,Z535⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5363,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2342,Z6046,Z2342,Z2342⟩,⟨Z3551,(R Z6851 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z799 80),(R Z4915 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1739,Z5511,Z1739,Z1739⟩,⟨(R u121 Z2551 121),Z6252,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3776,Z7085,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4310 u127 127),Z7527,(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5111 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5715 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6534,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4753 u12 12) u76 76) u84 84),Z7765,(R u7 Z341 7)⟩,⟨Z1328,(R Z5246 u127 127),Z1328,Z1328⟩,⟨Z2219,(R Z5845 u124 124),Z2219,Z2219⟩,⟨Z3385,Z6740,Z3385,Z3385⟩⟩,⟨⟨Z625,(R (R Z4840 u12 12) u76 76),Z625,Z625⟩,⟨Z1560,(R Z5407 u127 127),Z1560,Z1560⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3609,(R Z6889 u85 85),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5541 u127 127),Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z6360,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3821,(R Z7132 u104 104),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3976 u12 12) u76 76),(R Z7232 u85 85),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z5032,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1833,(R Z5596 u124 124),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6404 u85 85),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4484,(R Z7590 u99 99),Z270⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2056 u56 56),(R Z5766 u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3090 64),(R Z6584 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4777 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5291 u127 127),Z1376,Z1376⟩,⟨Z2254,Z5974,Z2254,Z2254⟩,⟨Z3454,Z6807,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4868 u12 12) u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨Z2449,Z6168,Z2449,Z2449⟩,⟨Z3675,Z6949,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R Z7332 u85 85),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z5062 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5639,Z1899,Z1899⟩,⟨(R u120 Z2854 120),Z6448,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4660,(R Z7648 u85 85),(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),(R Z5178 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),(R Z5794 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6638 u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4800 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1398,(R Z5339 u127 127),Z1398,Z1398⟩,⟨Z2310,Z6008,Z2310,Z2310⟩,⟨Z3521,Z6835,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4890 u12 12) u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5487 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z6208 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,Z6988,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u84 84),(R Z7506 u85 85),(R u65 Z70 65)⟩,⟨Z1032,(R Z5088 u84 84),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5679 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6500,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4737 u12 12) u76 76),Z7737,(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5220 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R Z5822 u127 127),Z2183,Z2183⟩,⟨Z3353,Z6706,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4820 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,(R Z5372 u127 127),Z1461,Z1461⟩,⟨Z2347,(R Z6056 u85 85),Z2347,Z2347⟩,⟨Z3568,Z6859,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4922,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1746,Z5516,Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6264,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7090 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4363 u124 124),Z7545,(R Z189 u76 76)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R Z5125 u84 84) u124 124),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5730 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6544 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7787 u104 104),(R u71 Z363 71)⟩,⟨(R Z1339 u94 94),Z5260,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2228,(R (R Z5852 u124 124) u127 127),Z2228,Z2228⟩,⟨Z3412,Z6748,Z3412,Z3412⟩⟩,⟨⟨Z635,(R (R (R Z4848 u12 12) u76 76) u127 127),Z635,Z635⟩,⟨Z1577,(R Z5414 u127 127),Z1577,Z1577⟩,⟨Z2408,Z6108,Z2408,Z2408⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩,⟨⟨Z875,(R Z4965 u127 127),Z875,Z875⟩,⟨Z1773,Z5551,Z1773,Z1773⟩,⟨(R u116 Z2644 116),Z6368,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3830,(R Z7145 u99 99),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R (R Z7153 u99 99) u104 104),(R u1 Z7 1)⟩,⟨Z885,(R Z4990 u127 127),Z885,Z885⟩,⟨Z1790,Z5562,Z1790,Z1790⟩,⟨(R Z2665 u99 99),Z6378,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4408,(R Z7567 u85 85),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5134 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5742 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6554,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7827 u99 99),(R u1 Z389 1)⟩,⟨Z1349,Z5270,Z1349,Z1349⟩,⟨(R Z2239 u99 99),(R Z5864 u124 124),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3424,(R Z6767 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z649,(R (R Z4855 u12 12) u76 76),Z649,Z649⟩,⟨Z1582,Z5422,Z1582,Z1582⟩,⟨Z2417,Z6126,Z2417,Z2417⟩,⟨Z3644,Z6898,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4012 u12 12) u76 76),Z7266,(R u65 Z27 65)⟩,⟨Z917,(R Z5041 u127 127),Z917,Z917⟩,⟨(R u116 Z1864 116),Z5611,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2769 u85 85) u118 118),Z6414,(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩⟩,⟨⟨Z288,(R Z4548 u124 124),Z7596,Z288⟩,⟨Z1182,(R Z5161 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),(R Z6604 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,(R (R Z4784 u12 12) u76 76),Z459,Z459⟩,⟨Z1385,(R Z5302 u127 127),Z1385,Z1385⟩,⟨Z2269,Z5986,Z2269,Z2269⟩,⟨Z3491,(R Z6813 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z696,(R (R (R Z4875 u12 12) u76 76) u127 127),Z696,Z696⟩,⟨(R u80 Z1640 80),(R Z5442 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3691,Z6956,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,Z7358,(R u1 Z43 1)⟩,⟨Z975,(R Z5067 u84 84),Z975,Z975⟩,⟨Z1914,(R Z5648 u124 124),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6460 u85 85),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4690 u127 127),Z7693,(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R (R Z5185 u84 84) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z6652 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4805 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1407,Z5348,Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),Z6018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R Z6841 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z5497 u124 124),Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z6224,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3739,Z6998,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4214,(R Z7515 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5096 u84 84),Z1049,Z1049⟩,⟨Z1959,(R Z5692 u127 127),Z1959,Z1959⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4743 u12 12) u76 76),Z7744,(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5231,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,(R Z5833 u124 124),Z2189,Z2189⟩,⟨Z3373,Z6720,Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R Z4827 u12 12) u76 76),Z609,Z609⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5388 u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3589,(R Z6874 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z4935 u124 124),Z811,Z811⟩,⟨Z1753,Z5524,Z1753,Z1753⟩,⟨Z2596,Z6284,Z2596,Z2596⟩,⟨Z3801,(R Z7112 u85 85),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7174,(R u1 Z15 1)⟩,⟨Z897,(R Z5011 u127 127),Z897,Z897⟩,⟨Z1820,(R Z5575 u124 124),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6386,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),Z7578,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5141 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5749 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3032 57),Z6568,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4768 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,Z5277,Z1359,Z1359⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨Z3430,Z6795,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4860 u12 12) u76 76),Z657,Z657⟩,⟨Z1591,Z5427,Z1591,Z1591⟩,⟨Z2427,Z6134,Z2427,Z2427⟩,⟨Z3651,(R Z6912 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u12 12) u76 76),(R Z7278 u104 104),(R u65 Z31 65)⟩,⟨Z942,(R Z5050 u127 127),Z942,Z942⟩,⟨Z1885,(R Z5624 u127 127),Z1885,Z1885⟩,⟨Z2837,(R Z6424 u99 99),Z2837,Z2837⟩⟩,⟨⟨Z292,(R Z4583 u124 124),Z7608,Z292⟩,⟨(R Z1205 u56 56),(R Z5168 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2115 121),(R Z5782 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3220 64),Z6618,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z472,(R (R Z4791 u12 12) u76 76),Z472,Z472⟩,⟨Z1390,(R Z5309 u127 127),Z1390,Z1390⟩,⟨(R Z2290 u76 76),Z5994,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3503,(R Z6819 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5463 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),Z6194,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3708,Z6963,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u127 127),(R Z7489 u85 85),(R u65 Z63 65)⟩,⟨Z982,(R Z5077 u84 84),Z982,Z982⟩,⟨Z1922,Z5665,Z1922,Z1922⟩,⟨(R u57 Z2941 57),(R (R Z6476 u85 85) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4715 u124 124),Z7708,(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2167,(R Z5810 u127 127),Z2167,Z2167⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1421,Z5356,Z1421,Z1421⟩,⟨Z2332,Z6032,Z2332,Z2332⟩,⟨Z3546,Z6847,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z788 80),(R Z4904 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1732,(R Z5504 u124 124),Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,Z7024,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,Z7522,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5106 u84 84),Z1082,Z1082⟩,⟨(R Z1975 u118 118),(R Z5704 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2960 121),Z6522,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4750 u12 12) u76 76) u127 127),Z7756,(R u7 Z337 7)⟩,⟨Z1316,Z5240,Z1316,Z1316⟩,⟨Z2200,(R Z5841 u124 124),Z2200,Z2200⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩,⟨⟨Z621,(R (R (R Z4837 u12 12) u76 76) u127 127),Z621,Z621⟩,⟨Z1553,(R Z5401 u124 124),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6082 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3595,Z6885,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R Z4950 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z5532,Z1758,Z1758⟩,⟨Z2629,(R Z6354 u85 85),Z2629,Z2629⟩,⟨Z3808,Z7124,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7203 u85 85),(R u65 Z19 65)⟩,⟨Z909,(R Z5020 u127 127),Z909,Z909⟩,⟨Z1827,(R Z5582 u124 124),Z1827,Z1827⟩,⟨Z2735,Z6398,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4466 u127 127),Z7587,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z5759 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6576 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4774 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5283 u124 124),Z1372,Z1372⟩,⟨Z2248,Z5964,Z2248,Z2248⟩,⟨Z3446,Z6802,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4864 u12 12) u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z5433,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2432,Z6148,Z2432,Z2432⟩,⟨Z3666,Z6926,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4047 u12 12) u76 76) u127 127),Z7310,Z35⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,Z5634,Z1895,Z1895⟩,⟨(R Z2849 u56 56),(R Z6432 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z296,Z4636,(R Z7633 u85 85),Z296⟩,⟨(R u120 Z1212 120),(R Z5174 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6632 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z484,(R (R (R Z4797 u12 12) u76 76) u124 124),Z484,Z484⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6002 u99 99),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3512,(R Z6832 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5479 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2493 80),Z6202,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3715,(R Z6976 u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4144 u84 84),Z7497,(R u65 Z67 65)⟩,⟨(R Z994 u52 52),(R Z5084 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1928,Z5672,Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6494,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4732 u124 124) u127 127),Z7727,(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,Z5817,Z2175,Z2175⟩,⟨Z3339,(R Z6680 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z538,(R (R Z4817 u12 12) u76 76),Z538,Z538⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5364,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2344,Z6048,Z2344,Z2344⟩,⟨Z3563,Z6852,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4919 u84 84) u124 124),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1740,Z5512,Z1740,Z1740⟩,⟨Z2556,Z6254,Z2556,Z2556⟩,⟨Z3778,Z7087,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,(R Z4311 u127 127),Z7531,Z164⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5113 u84 84) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5716 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6536,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4754 u12 12) u76 76) u84 84),Z7772,(R u7 Z344 7)⟩,⟨(R Z1336 u94 94),Z5248,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2221,(R Z5846 u127 127),Z2221,Z2221⟩,⟨Z3386,(R Z6741 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z626,(R (R Z4841 u12 12) u76 76),Z626,Z626⟩,⟨Z1564,(R Z5410 u124 124),Z1564,Z1564⟩,⟨Z2402,Z6100,Z2402,Z2402⟩,⟨Z3610,Z6890,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),Z4955,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z6362,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,Z7133,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7253,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5034 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z5597 u127 127),Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),Z6406,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4500,Z7591,Z272⟩,⟨(R u71 Z1165 71),(R Z5153 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5767 u127 127),Z2083,Z2083⟩,⟨(R (R Z3095 u52 52) u58 58),Z6588,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4778 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨Z2256,Z5976,Z2256,Z2256⟩,⟨Z3455,Z6808,Z3455,Z3455⟩⟩,⟨⟨Z683,(R (R Z4869 u12 12) u76 76),Z683,Z683⟩,⟨Z1611,Z5437,Z1611,Z1611⟩,⟨(R Z2450 u127 127),Z6172,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3677,Z6950,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,(R Z7333 u85 85),(R u1 Z39 1)⟩,⟨Z969,(R Z5063 u84 84),Z969,Z969⟩,⟨Z1902,(R Z5641 u124 124),Z1902,Z1902⟩,⟨(R u120 Z2855 120),(R Z6450 u85 85),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4668 u124 124),(R Z7654 u85 85),(R u7 Z303 7)⟩,⟨(R u120 Z1224 120),(R Z5179 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2131,(R Z5795 u127 127),Z2131,Z2131⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6640 u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4801 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1399,Z5341,Z1399,Z1399⟩,⟨Z2313,(R Z6010 u104 104),Z2313,Z2313⟩,⟨Z3522,Z6836,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z5489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,Z6992,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4183 u84 84) u124 124),(R Z7508 u85 85),(R u65 Z71 65)⟩,⟨Z1038,(R Z5089 u84 84),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z5680,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6502,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4739 u12 12) u76 76),Z7738,(R u71 Z328 71)⟩,⟨Z1288,(R Z5221 u127 127),Z1288,Z1288⟩,⟨Z2185,(R Z5826 u124 124),Z2185,Z2185⟩,⟨Z3355,Z6708,Z3355,Z3355⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4822 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5375,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6058,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3569,Z6860,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4923,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1749,Z5517,Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6268 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,Z7091,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4376,(R (R Z7547 u99 99) u104 104),(R Z190 u84 84)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5126 u84 84) u127 127),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7798 u99 99) u104 104),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1340 u94 94),(R Z5266 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2234,(R Z5855 u124 124),Z2234,Z2234⟩,⟨Z3413,Z6756,Z3413,Z3413⟩⟩,⟨⟨Z641,(R (R Z4850 u12 12) u76 76),Z641,Z641⟩,⟨Z1578,(R (R Z5417 u124 124) u127 127),Z1578,Z1578⟩,⟨Z2411,Z6114,Z2411,Z2411⟩,⟨Z3632,(R Z6894 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z877,(R Z4978 u127 127),Z877,Z877⟩,⟨Z1779,(R Z5557 u124 124),Z1779,Z1779⟩,⟨(R u116 Z2646 116),Z6370,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3833,Z7146,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7154 u99 99),(R u1 Z12 1)⟩,⟨Z887,Z4998,Z887,Z887⟩,⟨Z1791,(R Z5565 u127 127),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6380,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4415 u124 124),(R Z7568 u85 85),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5136 u84 84) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5745 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6556,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4764 u12 12) u76 76) u84 84),Z7850,(R u1 Z392 1)⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨(R Z2240 u99 99),(R Z5865 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3425,Z6775,Z3425,Z3425⟩⟩,⟨⟨Z650,(R (R (R Z4857 u12 12) u76 76) u124 124),Z650,Z650⟩,⟨Z1584,Z5423,Z1584,Z1584⟩,⟨Z2423,Z6128,Z2423,Z2423⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4023 u12 12) u76 76),(R Z7267 u104 104),(R u65 Z28 65)⟩,⟨Z926,(R Z5045 u124 124),Z926,Z926⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5615 u124 124),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R Z2770 u85 85) u118 118),Z6416,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩⟩,⟨⟨Z289,(R Z4552 u127 127),Z7601,Z289⟩,⟨Z1183,(R (R Z5163 u84 84) u124 124),Z1183,Z1183⟩,⟨(R u57 Z2100 57),(R Z5777 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),(R Z6610 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4786 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1386,Z5303,Z1386,Z1386⟩,⟨Z2270,Z5988,Z2270,Z2270⟩,⟨Z3498,Z6814,Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4876 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u80 Z1649 80),(R Z5452 u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2459,(R Z6188 u85 85),Z2459,Z2459⟩,⟨Z3694,Z6958,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4108,Z7359,(R u1 Z44 1)⟩,⟨Z976,(R Z5069 u84 84),Z976,Z976⟩,⟨Z1919,(R Z5649 u127 127),Z1919,Z1919⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6464 u85 85),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4691 u127 127),Z7696,(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R Z5186 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5805 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R Z6656 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z493,(R (R Z4806 u12 12) u76 76),Z493,Z493⟩,⟨Z1409,(R Z5350 u124 124),Z1409,Z1409⟩,⟨Z2323,Z6020,Z2323,Z2323⟩,⟨Z3533,Z6842,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5498 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6230,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3741,(R Z7009 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4246 u124 124),(R Z7517 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R Z5100 u84 84) u124 124),Z1076,Z1076⟩,⟨Z1968,(R Z5696 u124 124),Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z6514 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4745 u12 12) u76 76),Z7745,(R u71 Z333 71)⟩,⟨(R Z1312 u58 58),(R Z5234 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2194,(R Z5834 u127 127),Z2194,Z2194⟩,⟨Z3375,Z6723,Z3375,Z3375⟩⟩,⟨⟨Z615,(R (R Z4832 u12 12) u76 76),Z615,Z615⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5389 u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u126 Z2388 126),Z6072,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3591,(R Z6875 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z4936 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5527,Z1755,Z1755⟩,⟨(R u116 Z2602 116),Z6292,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3803,(R Z7114 u85 85),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R Z7176 u85 85),(R u1 Z16 1)⟩,⟨Z899,Z5014,Z899,Z899⟩,⟨Z1822,(R Z5576 u127 127),Z1822,Z1822⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z6388,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4456,(R Z7581 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5142 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R (R Z5752 u124 124) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z6570,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4769 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z5278,Z1363,Z1363⟩,⟨Z2244,Z5958,Z2244,Z2244⟩,⟨Z3441,Z6796,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4861 u12 12) u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1600,(R Z5429 u124 124),Z1600,Z1600⟩,⟨Z2428,Z6136,Z2428,Z2428⟩,⟨Z3661,Z6918,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4042 u12 12) u76 76) u124 124),Z7287,(R u65 Z32 65)⟩,⟨Z943,(R Z5052 u124 124),Z943,Z943⟩,⟨Z1888,Z5628,Z1888,Z1888⟩,⟨Z2839,Z6426,Z2839,Z2839⟩⟩,⟨⟨Z293,(R Z4586 u127 127),(R (R Z7613 u99 99) u104 104),Z293⟩,⟨(R Z1206 u56 56),(R (R Z5170 u84 84) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),(R Z5784 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3221 64),Z6620,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z473,(R (R Z4792 u12 12) u76 76),Z473,Z473⟩,⟨Z1391,(R (R Z5312 u124 124) u127 127),Z1391,Z1391⟩,⟨(R (R Z2291 u76 76) u124 124),Z5996,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3505,(R Z6825 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5471 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2481,Z6196,Z2481,Z2481⟩,⟨Z3710,Z6967,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4121 u84 84),Z7490,(R u65 Z64 65)⟩,⟨Z984,(R Z5078 u84 84),Z984,Z984⟩,⟨Z1923,Z5668,Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z6480 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4719 u127 127),(R (R Z7713 u99 99) u104 104),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z5199,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,(R Z5812 u124 124),Z2169,Z2169⟩,⟨Z3325,(R Z6674 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4813 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5361 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2334,Z6036,Z2334,Z2334⟩,⟨Z3547,Z6848,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z794 80),(R Z4905 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1734,(R Z5505 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,Z7054,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4307 u124 124),Z7523,Z141⟩,⟨Z1088,(R Z5107 u84 84),Z1088,Z1088⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5707 u124 124) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7759 u104 104),(R u7 Z338 7)⟩,⟨Z1317,Z5243,Z1317,Z1317⟩,⟨Z2206,(R Z5842 u127 127),Z2206,Z2206⟩,⟨Z3382,Z6734,Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R Z4838 u12 12) u76 76),Z623,Z623⟩,⟨Z1554,(R Z5402 u127 127),Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z6084 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,Z6887,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z4951 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z5534,Z1759,Z1759⟩,⟨Z2632,(R Z6356 u85 85),Z2632,Z2632⟩,⟨Z3809,Z7128,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7217,(R u65 Z20 65)⟩,⟨Z910,(R Z5027 u124 124),Z910,Z910⟩,⟨Z1829,(R Z5583 u127 127),Z1829,Z1829⟩,⟨Z2738,Z6400,Z2738,Z2738⟩⟩,⟨⟨Z268,(R Z4467 u127 127),Z7588,Z268⟩,⟨(R u7 Z1149 7),(R Z5148 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R Z5760 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),Z6580,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4775 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5284 u127 127),Z1373,Z1373⟩,⟨Z2250,Z5966,Z2250,Z2250⟩,⟨Z3447,Z6803,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1604 u127 127),Z5434,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,(R Z6152 u104 104),Z2434,Z2434⟩,⟨Z3670,Z6946,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7320 u85 85),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5060 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z5636 u124 124),Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z6438,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z297,(R Z4643 u124 124),(R Z7639 u85 85),Z297⟩,⟨(R u120 Z1217 120),(R (R Z5176 u84 84) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2125 121),Z5791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6634 u99 99) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z485,(R (R (R Z4798 u12 12) u76 76) u127 127),Z485,Z485⟩,⟨Z1395,Z5320,Z1395,Z1395⟩,⟨Z2295,(R Z6004 u99 99),Z2295,Z2295⟩,⟨Z3517,Z6833,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),(R Z5480 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6204,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3725,(R Z6978 u85 85),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u84 84),(R Z7501 u85 85),(R u65 Z68 65)⟩,⟨Z1027,(R (R Z5086 u84 84) u124 124),Z1027,Z1027⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6496,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4734 u12 12) u76 76),Z7733,(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5818,Z2177,Z2177⟩,⟨Z3351,(R Z6688 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4818 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨Z3564,(R Z6856 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4920 u84 84) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1743,Z5513,Z1743,Z1743⟩,⟨Z2560,Z6256,Z2560,Z2560⟩,⟨Z3780,(R Z7088 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4319,(R Z7541 u104 104),(R Z166 u12 12)⟩,⟨Z1114,(R (R Z5114 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5723 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6538,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7777 u99 99) u104 104),(R u71 Z361 71)⟩,⟨(R Z1337 u94 94),(R Z5256 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2222,(R Z5848 u124 124),Z2222,Z2222⟩,⟨Z3388,(R Z6743 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z629,(R (R Z4842 u12 12) u76 76),Z629,Z629⟩,⟨Z1566,(R Z5411 u127 127),Z1566,Z1566⟩,⟨Z2404,Z6104,Z2404,Z2404⟩,⟨Z3611,Z6891,Z3611,Z3611⟩⟩,⟨⟨(R Z859 u85 85),Z4961,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1763,(R Z5549 u124 124),Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z6364,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3824,Z7134,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u12 12) u76 76),Z7261,(R u65 Z24 65)⟩,⟨(R Z914 u84 84),(R Z5035 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 Z1858 116),Z5600,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2757,Z6408,Z2757,Z2757⟩⟩,⟨⟨Z285,(R Z4508 u124 124),(R Z7592 u104 104),Z285⟩,⟨(R u71 Z1172 71),(R (R Z5155 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6592,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4780 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5296 u124 124),Z1379,Z1379⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨Z3456,Z6810,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4870 u12 12) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u64 Z1615 64),Z5438,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2451 u127 127),Z6178,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3679,Z6953,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R Z7334 u85 85),(R u1 Z40 1)⟩,⟨Z971,(R Z5064 u84 84),Z971,Z971⟩,⟨Z1903,(R Z5642 u127 127),Z1903,Z1903⟩,⟨(R u120 Z2857 120),(R Z6452 u85 85),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4671 u127 127),(R Z7682 u85 85),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R (R Z5181 u84 84) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6642 u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4802 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1401,Z5342,Z1401,Z1401⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6012 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z6838,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),Z5490,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2515 57),(R Z6214 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3735,Z6993,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4187 u84 84) u127 127),(R Z7511 u85 85),Z87⟩,⟨Z1044,(R Z5091 u84 84),Z1044,Z1044⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5685 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6506 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4740 u12 12) u76 76),(R Z7741 u99 99),(R u71 Z329 71)⟩,⟨Z1296,Z5224,Z1296,Z1296⟩,⟨Z2186,(R Z5827 u127 127),Z2186,Z2186⟩,⟨Z3357,Z6713,Z3357,Z3357⟩⟩,⟨⟨Z545,(R (R (R Z4824 u12 12) u76 76) u124 124),Z545,Z545⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5380 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6060,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,(R (R Z6864 u99 99) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z808 80),Z4926,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1750,(R Z5519 u124 124),Z1750,Z1750⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6272,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3786,Z7092,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4390,(R Z7548 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5127 u84 84),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5736 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z6548,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7799 u99 99),(R u71 Z366 71)⟩,⟨Z1341,(R Z5267 u127 127),Z1341,Z1341⟩,⟨(R Z2236 u99 99),(R Z5858 u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3415,(R Z6757 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z644,(R (R Z4851 u12 12) u76 76),Z644,Z644⟩,⟨Z1579,Z5418,Z1579,Z1579⟩,⟨Z2412,Z6118,Z2412,Z2412⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩,⟨⟨Z879,Z4980,Z879,Z879⟩,⟨Z1787,(R Z5558 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2648 116),Z6372,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3835,(R Z7147 u104 104),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40215 ok40215)
