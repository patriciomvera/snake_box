import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422878792) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 9150566944242804670516) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 828739301008474124) (lf 58829979623499) (lf 58829979623499)) (lf 7584211049)) (node (node (lf 13490069641) (lf 119855223881739) (lf 13490069641) (lf 13490069641)) (node (lf 11745452199) (lf 1008916274808094792) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1071939182068498454) (lf 48933972254741) (lf 48933972254741)) (lf 925793)) (node (node (lf 3422724115) (lf 9150611967044938924060) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 9150593984532266614870) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 111057654333472) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244337)) (node (node (lf 85232590831888008332066826) (lf 14362329174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 675614717875765256) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 101162049650744) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359067))) (node (node (node (lf 1335429) (lf 94567329153068) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 8265060179407863906358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 7969759128750899150860) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 81000833945388945089052676) (lf 136348502573176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 9150539935839179931724) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 882787995034877974) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 10182981046450943836164) (lf 119858847760436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 119855224012890) (lf 1515703) (lf 1515703)) (node (lf 1745053) (lf 6789194543922755797030) (lf 1745053) (lf 1745053)) (lf 3440955)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 792708305905909768) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 7969903274725300846660) (lf 131407143526567) (lf 131407143526567)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 900822189384204346) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 6272586620770541846548) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1080976069211586636) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 972862187813208090) (lf 53332287348821) (lf 53332287348821)) (lf 3326229)) (node (node (lf 10256632915856606773254) (lf 123157785346106) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 1080987064327864416) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265145767599913156766) (lf 999890383721447462) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975)) (node (node (lf 12819095707) (lf 837764097147093036) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1071931485487415304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 999917871512141912) (lf 66527500738633) (lf 66527500738633)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 1008918473160097803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768634421388) (lf 1116994970625966138) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 7969759133148945661972) (lf 6107603027) (lf 6107603027)) (lf 8120901689)) (node (node (lf 2214731789) (lf 8855337961075482624028) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 1026937271729553492) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 91266444738592) (lf 136903762043081) (lf 136903762043081)) (lf 3211553)) (node (node (lf 12416376969) (lf 125358016593996) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 136347898544234) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 7969849220534656024624) (lf 1859683) (lf 1859683)) (lf 3260753)) (node (node (lf 12013838499) (lf 94566456573996) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 666609715362562060) (lf 5973286981) (lf 5973286981)) (lf 69826572574823) (lf 1105931)))) (node (node (node (node (lf 548869) (lf 15033491552) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 8855446060660679245876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 972854491231813644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 925801)) (node (node (lf 221195) (lf 1026943867054456843) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 7453250300183650320406) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3219847)) (node (node (lf 10403094675) (lf 1116978477548781596) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1117010363385987158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698504347) (lf 6789149506826970382372) (lf 14698504347) (lf 14698504347)) (lf 3391797)) (node (node (lf 6862900449933387776138) (lf 14630764634) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021443) (lf 693629114103578632) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909249589412) (lf 8781623057767711047736) (lf 125909249589412) (lf 125909249589412)) (lf 3539291))) (node (node (node (lf 1597575) (lf 1008905281906409524) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8781478918390379118604) (lf 1695823) (lf 1695823)) (lf 2023635)) (node (node (lf 7526974222789667537028) (lf 98966515908636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 963882478899740748) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 7969903249436533407766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260685)) (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 7453313359374526644262) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 1302559) (lf 16643981418) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 8191183105831576469512) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704486) (lf 111057654333510) (lf 130857387704486) (lf 130857387704486)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 918844284475113544) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 900822188511789114) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583948873) (lf 693635711173345300) (lf 7583948873) (lf 7583948873)) (lf 7986667575)) (node (node (lf 1302667) (lf 8264952078723155656732) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869924) (lf 8855401042256591503444) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769431) (lf 7453250302382673575962) (lf 66526963769431) (lf 66526963769431)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 116561655005256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 1117018059967381604) (lf 102816283967642) (lf 102816283967642)) (node (lf 1004422578034032798) (lf 7453313361573549899818) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162443)) (node (node (lf 14966841503) (lf 918828890439909420) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 999873891047030792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13282160193960349040712) (lf 3539315))) (node (node (node (lf 319495) (lf 1008922874092453972) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 7896161336625625464904) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 828743702276407316) (lf 6107586579) (lf 6107586579)) (lf 136905708208312)) (node (node (lf 3288473609) (lf 918820094346887196) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1080980466318524500) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 101159767834656) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 14563844233) (lf 13691240524) (lf 14563844233) (lf 14563844233)) (node (lf 12819308721) (lf 630578716770140168) (lf 12819308721) (lf 12819308721)) (node (lf 6913024035) (lf 972874282441424944) (lf 6913024035) (lf 6913024035)) (lf 3391829)) (node (node (lf 15235080355) (lf 9150404814656219037748) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 666609717644263436) (lf 57729259970569) (lf 57729259970569)) (lf 110621361578709332567834702) (lf 819740903416971292)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 1116991671688314932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 738667311682322444) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175186096)) (node (node (lf 1269899) (lf 1117015860944044043) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 1035937873914544200) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 972894631594852500) (lf 8191147084731138834454) (lf 972894631594852500) (lf 972894631594852500)) (lf 3318163)) (node (node (lf 12013723795) (lf 1116978477951549468) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1117010363788755030) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843419) (lf 7453367401470543560740) (lf 1843419) (lf 1843419)) (lf 3522869)) (node (node (lf 8043618172539877081226) (lf 131956428636256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 74771488571400) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273482311) (lf 104460584534078) (lf 57731273482311) (lf 57731273482311)) (lf 3342687))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 981884782781349942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 76972793839628) (lf 909391) (lf 909391)) (lf 1728691)) (node (node (lf 385041) (lf 112160655638556) (lf 385041) (lf 385041)) (node (lf 3691405347) (lf 1008918473831350348) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 999881587628425238) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 12147925125) (lf 116560447045686) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 1035951066711900256) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 8781478932684030279718) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 6375612447) (lf 16644030584) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 882780298453483528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1071975465952673862) (lf 62129454243941) (lf 62129454243941)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 1008916274136809483) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 954865384040333370) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7584096329) (lf 765693303332274196) (lf 7584096329) (lf 7584096329)) (lf 16577781975)) (node (node (lf 1433735) (lf 8855256896282189807644) (lf 1433735) (lf 1433735)) (node (lf 101716973740197) (lf 9150566961834990714964) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865737) (lf 8191183115727181119514) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 14429708439) (lf 125357748158536) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705591) (lf 1117018060370149476) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 7453367404769078444074) (lf 794719) (lf 794719)) (lf 3375437)) (node (node (lf 1297089471455674384) (lf 963864886713696300) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57729259987013) (lf 666609712812425228) (lf 57729259987013) (lf 57729259987013)) (lf 1630363545429098570) (lf 3473785))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 954873080621727816) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 972858890352525332) (lf 14698602707) (lf 14698602707)) (lf 8523604031)) (node (node (lf 401425) (lf 8265105201110486532124) (lf 401425) (lf 401425)) (node (lf 105015777091735) (lf 1080980467258097748) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 104458302767136) (lf 16711950553) (lf 16711950553)) (lf 3309863)) (node (node (lf 118757323341960) (lf 14227947604) (lf 118757323341960) (lf 118757323341960)) (node (lf 12752191664) (lf 666607513789169672) (lf 12752191664) (lf 12752191664)) (node (lf 15369789603) (lf 8781560002974881234992) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 55528894275619) (lf 900818889976905780) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502109321) (lf 6125012663782550487052) (lf 119310502109321) (lf 119310502109321)) (lf 132507192058031) (lf 1008892084880637963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1116991672091082804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 8781397853597086302220) (lf 42336231399437) (lf 42336231399437)) (lf 974947)) (node (node (lf 42333143965709) (lf 126452897923174) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849709) (lf 9150666034429723279432) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 828744801788035094) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 11543756844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171531867463732) (lf 9150593986731289870426) (lf 171531867463732) (lf 171531867463732)) (node (lf 1843413) (lf 8191264186018032074788) (lf 1843413) (lf 1843413)) (lf 3277113)) (node (node (lf 15944730714125) (lf 131956697071716) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 747672309632122888) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 8781623061066245931070) (lf 61029808365639) (lf 61029808365639)) (lf 3424613))) (node (node (node (lf 1089541) (lf 100064887128118) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 9150593966940080570422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1071933684510949388) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 828746997589868570) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178773)) (node (node (lf 7822230220957683957892) (lf 131953610063926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 1080987063388291168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162911) (lf 91266445000742) (lf 123710025162911) (lf 123710025162911)) (lf 3260741)) (node (node (lf 4228112407) (lf 8264961094718503436332) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 909801896486158344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 8191327257303536304202) (lf 62129454243913) (lf 62129454243913)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 109960223506504) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1008908579568877626) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716463577138528272) (lf 81368558338068) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 2039929)) (node (node (lf 1695919) (lf 9150422815860589019164) (lf 1695919) (lf 1695919)) (node (lf 101167217918100) (lf 8855446078252865290324) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564384981) (lf 84669375234074) (lf 14564384981) (lf 14564384981)) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 136352864600136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732696719070564040734) (lf 1080990362862747750) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510288929) (lf 909820590197129258) (lf 6510288929) (lf 6510288929)) (lf 3539277)) (node (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 6493920523659648335884) (lf 4899528713) (lf 4899528713)) (lf 13355938164155175485482) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 117657073336406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 9150548940839411433544) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8781343815899115896854) (lf 14698569875) (lf 14698569875)) (lf 1040497)) (node (node (lf 96766755176584) (lf 1008892085552283676) (lf 96766755176584) (lf 96766755176584)) (node (lf 100617327796375) (lf 981902374967394390) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 107759119400992) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 118759605043336) (lf 123159664394326) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 675614713043927048) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 882806686732550200) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)) (node (node (lf 125906229436579) (lf 8265096207105371308084) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746287240) (lf 7231817308207136849932) (lf 118760746287240) (lf 118760746287240)) (lf 131957436039342) (lf 85771236130844))))) (node (node (node (node (node (lf 90117) (lf 13691347020) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 981883683269722164) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99739700883462732043010058) (lf 855760899175350284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913457)) (node (node (lf 900799099506311300) (lf 119856096591962) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 8855446071655795523656) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 7231862349700968775702) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162371)) (node (node (lf 5570207763) (lf 1026906485403975708) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1008923972731666518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070931) (lf 118754235842592) (lf 14967070931) (lf 14967070931)) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 123159932829786) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 693629111553441800) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1071957873766481976) (lf 125909316706469) (lf 125909316706469)) (lf 3440987))) (node (node (node (lf 1597573) (lf 900818886352863243) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 9150503894947532996662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 8781442889593360089100) (lf 13758980237) (lf 13758980237)) (lf 679987)) (node (node (lf 81000834017446539126980612) (lf 136347898544139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 954875279644983372) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 972859988790263830) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 9150666044325327929434) (lf 16711622839) (lf 16711622839)) (node (lf 1679517) (lf 7010591501604692099110) (lf 1679517) (lf 1679517)) (lf 3506491)) (node (node (lf 10537361557) (lf 136354877866086) (lf 10537361557) (lf 10537361557)) (node (lf 117111747322053) (lf 7231952413996934955016) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 972885278631592004) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 102263910383674) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1080963974583681078) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 6789095454835348815892) (lf 16040845519) (lf 16040845519)) (lf 8523800631)) (node (node (lf 1302673) (lf 10470015004) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 1117004866230616140) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603593) (lf 84669374922778) (lf 48934106603593) (lf 48934106603593)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 136351925076026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 1117015861346893920) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973726) (lf 1071947978162110502) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260743)) (node (node (lf 14966579355) (lf 900814491930394668) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 909801898499457032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 1071975465952804952) (lf 66528037642313) (lf 66528037642313)) (lf 3391859))) (node (node (node (lf 1105927) (lf 1008918476045942860) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8265060189303468556360) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 765693307493105684) (lf 6107619411) (lf 6107619411)) (lf 13872496543862660726840)) (node (node (lf 3288473613) (lf 9150485866255372320796) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 1035944469642133588) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 96761721258016) (lf 14564384969) (lf 14564384969)) (lf 3244321)) (node (node (lf 14563860617) (lf 13691076684) (lf 14563860617) (lf 14563860617)) (node (lf 12819292319) (lf 1117024657439916144) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 8191210149419573297200) (lf 6913040483) (lf 6913040483)) (lf 3293521)) (node (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 7047028805) (lf 7453151215494289850380) (lf 7047028805) (lf 7047028805)) (lf 62129856897071) (lf 112159246352395)))) (node (node (node (node (lf 155655) (lf 15033524320) (lf 155655) (lf 155655)) (node (lf 1026919682631049348) (lf 9150593965840568942644) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 927853687049044106) (lf 1071933684510359564) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584161841)) (node (node (lf 352267) (lf 1035951068658057312) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1026930674659786824) (lf 16040583343) (lf 16040583343)) (node (lf 14564368581) (lf 765694407004733462) (lf 14564368581) (lf 14564368581)) (lf 3227907)) (node (node (lf 12013707411) (lf 85770363551772) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 117656200757334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 7231871364596804927524) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 8043492070650799079562) (lf 125359358771296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 693629116385280008) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 999900279326097464) (lf 125909249589412) (lf 125909249589412)) (lf 3162463))) (node (node (node (lf 1204363) (lf 1116991672963498036) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 9150548930943806783542) (lf 58827831877675) (lf 58827831877675)) (node (lf 647243) (lf 882782497476739084) (lf 647243) (lf 647243)) (lf 2023603)) (node (node (lf 7527046280383705464964) (lf 100066027552796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8265123241897275113548) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 909809595080851478) (lf 122610110882003) (lf 122610110882003)) (lf 3326221)) (node (node (lf 10537312389) (lf 12080627764) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 1026943867457142880) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 7969822193439333613606) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 2214846491) (lf 1032298) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 828737105206640648) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255434215590) (lf 1071967769371164742) (lf 135255434215590) (lf 135255434215590)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 963880280480464968) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 9150503897146556252218) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510190665) (lf 7969687075554907602964) (lf 6510190665) (lf 6510190665)) (lf 16712130791)) (node (node (lf 1433739) (lf 9150395794262824747036) (lf 1433739) (lf 1433739)) (node (lf 1387139475112869908) (lf 9150548947436481200212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882121) (lf 765696606027989018) (lf 66526426882121) (lf 66526426882121)) (lf 3293463)) (node (node (lf 12282159251) (lf 117661166649416) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 125352782151780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 828755796904312874) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 1297054836638056464) (lf 8265096202707324796972) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1646665) (lf 1071931485487693832) (lf 1646665) (lf 1646665)) (lf 13282196226605860044872) (lf 3252619))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8265096218100487585864) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 855765300040679444) (lf 14430150867) (lf 14430150867)) (lf 136905708208312)) (node (node (lf 139273) (lf 8265096193911231774748) (lf 139273) (lf 139273)) (node (lf 93696104730989123407855638) (lf 1117009263874359380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 999900278654697504) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 14564139157) (lf 117661971955796) (lf 14564139157) (lf 14564139157)) (node (lf 12752191664) (lf 630578719320277000) (lf 12752191664) (lf 12752191664)) (node (lf 7181459491) (lf 96764003139632) (lf 7181459491) (lf 7181459491)) (lf 3424597)) (node (node (lf 12013887651) (lf 819754096684089396) (lf 12013887651) (lf 12013887651)) (node (lf 7047159881) (lf 8781316788803793485836) (lf 7047159881) (lf 7047159881)) (lf 110620845065368920025317422) (lf 900805696709787676)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 98964503085108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 8781388846397831544844) (lf 1679437) (lf 1679437)) (lf 16175186096)) (node (node (lf 1400971) (lf 123154363039840) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 1080973869248757832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 792716004769005590) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 171527639580724) (lf 8412724223781565628506) (lf 171527639580724) (lf 171527639580724)) (node (lf 1794261) (lf 8191237164420267802660) (lf 1794261) (lf 1794261)) (lf 3359031)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 74773770272776) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 7969903271426765963326) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1008906381149601846) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8412724203990356328502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1071933684510670860) (lf 5302214727) (lf 5302214727)) (lf 135255098540210)) (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (node (lf 3959840787) (lf 8855446073854818779212) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068439) (lf 1071939182069088278) (lf 135804653068439) (lf 135804653068439)) (lf 3260687)) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 8855473106447699329120) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 882796791127900198) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821)) (node (node (lf 2080595991) (lf 8264952087519248678956) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 7969876220142187741192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 122052770775110) (lf 66527500755045) (lf 66527500755045)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 1008916277022687304) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 9150548933142830039098) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510157841) (lf 828743699054985236) (lf 6510157841) (lf 6510157841)) (lf 16577781943)) (node (node (lf 1695879) (lf 9150404801462079504412) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 981901275455766612) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 828747000811290650) (lf 66526963769417) (lf 66526963769417)) (lf 3244315)) (node (node (lf 14429905047) (lf 126457259802696) (lf 14429905047) (lf 14429905047)) (node (lf 11732412989545260630046) (lf 1117019159479009382) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338081) (lf 972870983906541610) (lf 6510338081) (lf 6510338081)) (lf 3440973)) (node (node (lf 1297089471455658000) (lf 8265123224305089069100) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545429098538) (lf 3539321))) (node (node (node (lf 1122313) (lf 1008923970718318603) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 8265105225299742343240) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1071938082557460500) (lf 14430134467) (lf 14430134467)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 8855401011470265925660) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1117009264277127252) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 972881979022753824) (lf 16711885001) (lf 16711885001)) (lf 3326247)) (node (node (lf 118759605059732) (lf 131955623329876) (lf 118759605059732) (lf 118759605059732)) (node (lf 1507504) (lf 7231790284410349322248) (lf 1507504) (lf 1507504)) (node (lf 15504007363) (lf 972874283515314224) (lf 15504007363) (lf 15504007363)) (lf 3359063)) (node (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 14497161412) (lf 6272586616372495335436) (lf 14497161412) (lf 14497161412)) (lf 131957436235982) (lf 85771235967004)))) (node (node (node (node (lf 1106053) (lf 1138814) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 9150422830154240180278) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167947789) (lf 7231889365801174908940) (lf 5167947789) (lf 5167947789)) (lf 974931)) (node (node (lf 42333143932933) (lf 9329164394) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 1080973870188331080) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470535) (lf 8781478923887937257494) (lf 52232641470535) (lf 52232641470535)) (lf 3227913)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1008926171754922074) (lf 12416639157) (lf 12416639157)) (node (lf 1843405) (lf 909817291662245924) (lf 1843405) (lf 1843405)) (lf 3309881)) (node (node (lf 18143888187405) (lf 136354743648356) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 747672311913824264) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 972885277557702724) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1008906380545622070) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 5682272796012252938260) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1026932873683042380) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101206) (lf 855768595756744730) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3195157)) (node (node (lf 1237015) (lf 12214845494) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1117015860944126048) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 909818391173873702) (lf 122610245099727) (lf 122610245099727)) (lf 3342661)) (node (node (lf 6375596055) (lf 9150404810258172526636) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 972852292208869384) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 972888577166475338) (lf 66527500755017) (lf 66527500755017)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 109959619084299) (lf 11074183301) (lf 11074183301)) (node (lf 96768634470564) (lf 9150611983537613340730) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716473472877428752) (lf 972858889278324756) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 8121147481)) (node (node (lf 7600842271574581133446) (lf 837755301054070812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517749035156) (lf 9150593983432754987092) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509769) (lf 972862188887408666) (lf 123709622509769) (lf 123709622509769)) (lf 3490077)) (node (node (lf 10134659209) (lf 13422805064) (lf 10134659209) (lf 10134659209)) (node (lf 12819325111) (lf 1117019159881777254) (lf 12819325111) (lf 12819325111)) (node (lf 794657) (lf 972870984980430890) (lf 794657) (lf 794657)) (lf 3178833)) (node (node (lf 2886000675) (lf 1008900882987483180) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 6789068428839538032652) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 3359103))) (node (node (node (lf 1188989884648439812) (lf 1008926172358901850) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702695) (lf 963880279876485192) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 792716001010778134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040481)) (node (node (lf 1204243) (lf 8855446047466539712540) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8412724221582542372950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 118753161953312) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457325)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 6272568599774962565128) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 882806689014251576) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227993)) (node (node (lf 125906229502117) (lf 954862085505450036) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497161352) (lf 693631313126834188) (lf 14497161352) (lf 14497161352)) (lf 1080995317645164718) (lf 12214919222))))) (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8412724202890844700724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 882782497342226444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925807)) (node (node (lf 1138699) (lf 1026943867054456839) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 9150593976835685220424) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 6789149499130388987926) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3187075)) (node (node (lf 1812127763) (lf 8855473069064303984668) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1026938371241181270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070875) (lf 1071975465952673824) (lf 14967070875) (lf 14967070875)) (lf 3326257)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 6272586614173472079880) (lf 15235375299) (lf 15235375299)) (node (lf 15369781444) (lf 909828286778523704) (lf 15369781444) (lf 15369781444)) (lf 3473755))) (node (node (node (lf 1204359) (lf 954862082686615563) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 918834387998048310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 8191183108030599725068) (lf 13758931085) (lf 13758931085)) (lf 1666396739890462770)) (node (node (lf 81000834017453136398098442) (lf 136348771008632) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1080961229026328720) (lf 8265105227498765598796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 999881586957139990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 14295408787) (lf 12080463924) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1080983765792981082) (lf 16711622839) (lf 16711622839)) (node (lf 1008926177527169180) (lf 7231952430489609371686) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3522875)) (node (node (lf 10537312397) (lf 15436071014) (lf 10537312397) (lf 10537312397)) (node (lf 125907840344261) (lf 828737102924939272) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255904018658) (lf 972888576092618822) (lf 135255904018658) (lf 135255904018658)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 1116994971229945914) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1116992771602710582) (lf 26941055131661) (lf 26941055131661)) (node (lf 130856783569098) (lf 7010456383720266088468) (lf 130856783569098) (lf 130856783569098)) (lf 7986798679)) (node (node (lf 1433745) (lf 8264916049926136627228) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 8265105231896812109908) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1071941381091754010) (lf 66526426882133) (lf 66526426882133)) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 12483280954) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454618) (lf 1035953265735155812) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926708908190) (lf 792726999885283370) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511)) (node (node (lf 12819095703) (lf 8265060173910305767468) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 8191327221019652587528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 1071978764487688286) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424627))) (node (node (node (lf 73735) (lf 963886874261880843) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 9150503904843137646664) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 792714905257377812) (lf 5839151123) (lf 5839151123)) (lf 16712122584)) (node (node (lf 139277) (lf 900805695837372444) (lf 139277) (lf 139277)) (node (lf 34638441930775) (lf 8855473099850629562452) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 972874282441244704) (lf 16711885015) (lf 16711885015)) (lf 3277089)) (node (node (lf 14564139159) (lf 131955086458956) (lf 14564139159) (lf 14564139159)) (node (lf 105015911309471) (lf 5460866824533992112136) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 8781505959779352690736) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 4899512329) (lf 7969660049559096819724) (lf 4899512329) (lf 4899512329)) (lf 69826572574767) (lf 123154362793995)))) (node (node (node (node (lf 155659) (lf 15436144742) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008905281033994292) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 7969732107153134878732) (lf 981897982156300426) (lf 981897982156300426)) (lf 7584161841)) (node (node (lf 614411) (lf 123154631311456) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1035937872572366920) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 7010555464011580047382) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 14161191059) (lf 9150666010240467468316) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9150666042126304673878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 7231952429390097743908) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 8043618172539944263818) (lf 126458870415456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 747672307484590088) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369535652) (lf 8781650079365475319864) (lf 15369535652) (lf 15369535652)) (lf 3244383))) (node (node (node (lf 1335435) (lf 98964502642699) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 8265123229802647207990) (lf 58827831894059) (lf 58827831894059)) (node (lf 647239) (lf 7969876222341210996748) (lf 647239) (lf 647239)) (lf 1859795)) (node (node (lf 7527046286980976582794) (lf 102265050841116) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187619) (lf 981896877409255500) (lf 3557187619) (lf 3557187619)) (node (lf 135804653084887) (lf 972859989864153110) (lf 135804653084887) (lf 135804653084887)) (lf 3162383)) (node (node (lf 12147990677) (lf 102266795671606) (lf 12147990677) (lf 12147990677)) (node (lf 2039993) (lf 9150612004428334268512) (lf 2039993) (lf 2039993)) (node (lf 69825364451415) (lf 8191183122324250886182) (lf 69825364451415) (lf 69825364451415)) (lf 3309887)) (node (node (lf 2214846487) (lf 136355548954736) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 8781478916191355863048) (lf 125907840311429) (lf 125907840311429)) (node (lf 135255904018598) (lf 999917870841004102) (lf 135255904018598) (lf 135255904018598)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 981894679258415176) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 918836587021303866) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7583932489) (lf 693635713455046676) (lf 7583932489) (lf 7583932489)) (lf 16712130775)) (node (node (lf 1695883) (lf 810733703289798684) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 963886876946251860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 792718203792261146) (lf 53332287332425) (lf 53332287332425)) (lf 3326231)) (node (node (lf 14429642899) (lf 119860189937736) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 7453340383171314171946) (lf 6510338137) (lf 6510338137)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 954857687458938924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 5534689831825006821388) (lf 4899528773) (lf 4899528773)) (lf 61030076604459) (lf 3408249))) (node (node (node (lf 1122439) (lf 116556688949259) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 954873079279550536) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 882786895523250196) (lf 14295916739) (lf 14295916739)) (lf 16711876792)) (node (node (lf 3288604689) (lf 8855392004271011168284) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 116556689129556) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 101162049536032) (lf 136904298930377) (lf 136904298930377)) (lf 3227943)) (node (node (lf 14564139145) (lf 123159530176596) (lf 14564139145) (lf 14564139145)) (node (lf 1556664) (lf 630578721601978376) (lf 1556664) (lf 1556664)) (node (lf 15504023779) (lf 1071953475719970864) (lf 15504023779) (lf 15504023779)) (lf 3473749)) (node (node (lf 15235113123) (lf 9150422829054728552500) (lf 15235113123) (lf 15235113123)) (node (lf 5973286921) (lf 5682272791614206427148) (lf 5973286921) (lf 5973286921)) (lf 110621361578709332299202606) (lf 918820095219302428)))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 9150666023434607001652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996997) (lf 6789149493632830849036) (lf 5167996997) (lf 5167996997)) (lf 16175186096)) (node (node (lf 1663115) (lf 123153758814219) (lf 1663115) (lf 1663115)) (node (lf 1369155862660497424) (lf 1117002666804592712) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232775721031) (lf 8781442895090918227990) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262908980) (lf 1008926170412744794) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1794253) (lf 882795693897973796) (lf 1794253) (lf 1794253)) (lf 3178809)) (node (node (lf 18143888236565) (lf 15033417824) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 6789149491433807593480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 909831585313407038) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 1597603) (lf 1008906378532012043) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1008906379203444790) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 7969903243938975268876) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 385035) (lf 119857237147676) (lf 385035) (lf 385035)) (node (lf 12282405043) (lf 9150593979034708475980) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 747682203089240090) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3293455)) (node (node (lf 14295670933) (lf 123157516910646) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629418) (lf 9150621011627589025888) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 909818389160575014) (lf 123710025195735) (lf 123710025195735)) (lf 3195205)) (node (node (lf 4228112411) (lf 9150395803058917769260) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 8191237149027105013768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1071978764487606342) (lf 57731273498697) (lf 57731273498697)) (lf 3539307))) (node (node (node (lf 10000375941) (lf 109960491778120) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 963872583295090746) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473472877428808) (lf 855765297221861396) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 16577650871)) (node (node (lf 1433759) (lf 819740902544556060) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 8412724220483030745172) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438565960) (lf 882790194058133530) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277083)) (node (node (lf 100615985488019) (lf 13422641224) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070832541726) (lf 126452293779558) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 794713) (lf 93465468256298) (lf 794713) (lf 794713)) (lf 3457357)) (node (node (lf 1335331) (lf 8412724198492798189612) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 6124985642184786214924) (lf 5973286983) (lf 5973286983)) (lf 1630363545428901930) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 1008923973604081750) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468967) (lf 963880278534307912) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 693636808134836246) (lf 14430134419) (lf 14430134419)) (lf 14093884494345342271550)) (node (node (lf 11879456909) (lf 9150548916650155622428) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8265123247394833252438) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187843240136) (lf 104460584468512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3195179)) (node (node (lf 972878684649324680) (lf 136353669906516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 666607516339306504) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8781623053369664536624) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 99517413499043) (lf 9150503893848021368884) (lf 99517413499043) (lf 99517413499043)) (node (lf 118760746287240) (lf 6789095450437302304780) (lf 118760746287240) (lf 118760746287240)) (lf 131957436235950) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 900814492802809900) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9150485880549023481910) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 765688907164893196) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974899)) (node (node (lf 42334217805837) (lf 1117024658312331376) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1117002667207360584) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 7969849206241004863510) (lf 47834326425623) (lf 47834326425623)) (lf 3260681)) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9150612001129799385178) (lf 12416639157) (lf 12416639157)) (node (lf 1843357) (lf 6789167522324991524902) (lf 1843357) (lf 1843357)) (lf 3326265)) (node (node (lf 1279039888305635348) (lf 15301853284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907571876035) (lf 765686708141637640) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 999906875724578884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 100064618856502) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 1116992771199942710) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 675621314945531924) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 10469851164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1117004865827848268) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951382) (lf 882790193923620890) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227925)) (node (node (lf 47830836371475) (lf 109963645616186) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015911276699) (lf 123153758896224) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 8781559997477323096102) (lf 122610245099679) (lf 122610245099679)) (lf 3162439)) (node (node (lf 6375858207) (lf 819749698637578284) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 999873890375745544) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 8781623067663315697738) (lf 66528037642341) (lf 66528037642341)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 109960491941960) (lf 13221666949) (lf 13221666949)) (node (lf 96768634470540) (lf 1116994970223198266) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716473472877395984) (lf 1071938082556870676) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 8121032793)) (node (node (lf 1187857) (lf 7896107269240841109532) (lf 1187857) (lf 1187857)) (node (lf 101167217803412) (lf 1008922873220038740) (lf 101167217803412) (lf 101167217803412)) (node (lf 136904298930391) (lf 1071941381092343834) (lf 136904298930391) (lf 136904298930391)) (lf 3522845)) (node (node (lf 12416376981) (lf 116561923440716) (lf 12416376981) (lf 12416376981)) (node (lf 12819325103) (lf 1117024657037197418) (lf 12819325103) (lf 12819325103)) (node (lf 15101321433) (lf 8781623050071129653290) (lf 15101321433) (lf 15101321433)) (lf 3211601)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 7010429357724455305228) (lf 48933166964745) (lf 48933166964745)) (lf 62129856929895) (lf 3383707))) (node (node (node (lf 1188989885118226438) (lf 1008926169741606923) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12819243183) (lf 9150566955237920948296) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 972859988789952534) (lf 1744981) (lf 1744981)) (lf 991345)) (node (node (lf 1543675923) (lf 9150593952646429409308) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 1008923971389489238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 6979895328) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522861)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 909828284765225016) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277145)) (node (node (lf 125905692565637) (lf 963869284760207412) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 7969687071156861091852) (lf 118760746287240) (lf 118760746287240)) (lf 131407076245678) (lf 12214255627))))) (node (node (node (node (node (lf 286725) (lf 14630871130) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 1008905279691817012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385788735498) (lf 76970511826956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584210993)) (node (node (lf 106507) (lf 1026943869403299936) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1008916276150272072) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 747680006213517334) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 10134659219) (lf 1035913684658733084) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1080981565830152278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569931) (lf 130849266532384) (lf 14698569931) (lf 14698569931)) (lf 3375413)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 6789095448238279049224) (lf 1613893) (lf 1613893)) (node (lf 15369781412) (lf 972878681561825336) (lf 15369781412) (lf 15369781412)) (lf 3490139))) (node (node (node (lf 1335431) (lf 963869282075574283) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8265096208204882935862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 828739304229896204) (lf 112713499443340) (lf 112713499443340)) (lf 2023651)) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 9150548943038434689100) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 82470351978518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 1117012562812010586) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 828753595599355942) (lf 1826911) (lf 1826911)) (lf 3162431)) (node (node (lf 86321998758028) (lf 16107044970) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 7453313342881852227592) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 999910174259494982) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 102263910547514) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9150485882748046737466) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510207049) (lf 7231817312605183361044) (lf 6510207049) (lf 6510207049)) (lf 7986798647)) (node (node (lf 1695889) (lf 774704906270769180) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 963886875604074580) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 6789149501329412243482) (lf 53332287348809) (lf 53332287348809)) (lf 3227927)) (node (node (lf 10256777044239291965446) (lf 112163608428616) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466155389082) (lf 9150621013826612281444) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926440472734) (lf 7231952432688632627242) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342663)) (node (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 972852293282758664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13282196226605860044900) (lf 3506547))) (node (node (node (lf 188423) (lf 963886877818667092) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 918844283602698312) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 828743699994705940) (lf 6107586627) (lf 6107586627)) (lf 16712122552)) (node (node (lf 2214731785) (lf 8265060165114212745244) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 1035944470984310868) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272277) (lf 1071953475719790624) (lf 15101272277) (lf 15101272277)) (lf 3326241)) (node (node (lf 12416360585) (lf 136353133035596) (lf 12416360585) (lf 12416360585)) (node (lf 860289795624386718) (lf 5682227753418909384712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181492323) (lf 882802288686039088) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 8191020978444014092300) (lf 48933166948361) (lf 48933166948361)) (lf 69826438324327) (lf 10470121500)))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 1026919679543509044) (lf 30239724199971) (lf 30239724199971)) (node (lf 981896882577490058) (lf 8191093036038052151308) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974510)) (node (node (lf 1155211) (lf 1117015861950873696) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879504) (lf 9150620998433449492552) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295802005) (lf 792716002487304214) (lf 14295802005) (lf 14295802005)) (lf 3285391)) (node (node (lf 10403111059) (lf 1080949680932519964) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1080981566769725526) (lf 1515577) (lf 1515577)) (node (lf 999919527894007962) (lf 882795691616272420) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506485)) (node (node (lf 8043618171440365453450) (lf 15033253984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 828737101985218568) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1071957873766760504) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 58827831861283) (lf 9150566945342316298294) (lf 58827831861283) (lf 58827831861283)) (node (lf 778319) (lf 882782499758440460) (lf 778319) (lf 778319)) (lf 1859763)) (node (node (lf 7527046286980775231620) (lf 109961632350236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 8412724216084984234060) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 8781623039076013375510) (lf 122610110881943) (lf 122610110881943)) (lf 3211535)) (node (node (lf 14295474325) (lf 112162400469046) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 1026943868799320160) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 828753597881057318) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3350935)) (node (node (lf 4228128799) (lf 16107159664) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 855758700689211400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 118754235842630) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 1008916276754251848) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 9150539925943575281722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7584096333) (lf 8781343814799604269076) (lf 7584096333) (lf 7584096333)) (lf 16712130743)) (node (node (lf 1302663) (lf 8486322014807327686684) (lf 1302663) (lf 1302663)) (node (lf 1387139475112755220) (lf 8265123246295321624660) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526963769429) (lf 828746998529589274) (lf 66526963769429) (lf 66526963769429)) (lf 3162395)) (node (node (lf 12282224791) (lf 123158724870216) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148527) (lf 1080989263351119972) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 7969849217236121141290) (lf 53332690018337) (lf 53332690018337)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 9150548925446248644652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 5682263784414951669772) (lf 48933166964805) (lf 48933166964805)) (lf 58830516477995) (lf 3449251))) (node (node (node (lf 1237127) (lf 116557561708628) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 9150539933640156676168) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 81370840350740) (lf 14295916691) (lf 14295916691)) (lf 8523735135)) (node (node (lf 270353) (lf 954848891365916700) (lf 270353) (lf 270353)) (node (lf 105015777091751) (lf 9150666041026793046100) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1071957873766367264) (lf 15101272265) (lf 15101272265)) (lf 3260711)) (node (node (lf 101165137297544) (lf 125358553464916) (lf 101165137297544) (lf 101165137297544)) (node (lf 1556656) (lf 5682263782215928414216) (lf 1556656) (lf 1556656)) (node (lf 15369789635) (lf 909823888732012592) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 1351717) (lf 837768495193604148) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 675616916899020812) (lf 7047028745) (lf 7047028745)) (lf 132507192058063) (lf 963856087935844363)))) (node (node (node (node (lf 548899) (lf 1106046) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 1080962875072053300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996941) (lf 747674510937079820) (lf 5167996941) (lf 5167996941)) (lf 1974448)) (node (node (lf 1155085) (lf 123154631475296) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 109959619362888) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 8191183113528157863958) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 14161240211) (lf 136350985551916) (lf 14161240211) (lf 14161240211)) (node (lf 171531867463734) (lf 8855446081551400173658) (lf 171531867463734) (lf 171531867463734)) (node (lf 1794205) (lf 90166933372964) (lf 1794205) (lf 1794205)) (lf 3227961)) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 7231871349203642138632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 972881980096708670) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 1008906381418037302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 8855446061760190873654) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 972854492306014220) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 1008918475173527628) (lf 12550840499) (lf 12550840499)) (node (lf 999917878962176150) (lf 765696601867157530) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326223)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 1035951068054077536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162959) (lf 999890383050162214) (lf 123710025162959) (lf 123710025162959)) (lf 3227973)) (node (node (lf 6375596059) (lf 810742499382820908) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 882780300735184904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 130849266532422) (lf 66528037642343) (lf 66528037642343)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 1117002667811340360) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644405983100600336) (lf 882786895388737556) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 1117028512710705334)) (node (node (lf 1695903) (lf 8855274910680699322396) (lf 1695903) (lf 1695903)) (node (lf 101167217918116) (lf 1008922871877861460) (lf 101167217918116) (lf 101167217918116)) (node (lf 12691900407449987498056) (lf 882790196339834906) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3375389)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732696719070832476190) (lf 9150666050922397696102) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510288929) (lf 7969903260431649685546) (lf 6510288929) (lf 6510288929)) (lf 3490125)) (node (node (lf 2617548835) (lf 1008900881645305900) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 6272559594774731063308) (lf 7047028807) (lf 7047028807)) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 117656804900950) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 8855401035659521736776) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 693636812966674454) (lf 14698569923) (lf 14698569923)) (lf 1040505)) (node (node (lf 11879456905) (lf 8412724189696705167388) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 9150566962934502342742) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 107756837699616) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 118759605059720) (lf 14228111444) (lf 118759605059720) (lf 118759605059720)) (node (lf 4765294659) (lf 666607518621007880) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8781650074967428808752) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 125905692565667) (lf 918833288486420532) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490487432) (lf 7010456379322219577356) (lf 13490487432) (lf 13490487432)) (lf 1080995317645164718) (lf 85770362912779)))) (node (node (node (node (lf 1204357) (lf 918828891312324652) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 900819989488533558) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 7453250294686092181516) (lf 13758980293) (lf 13758980293)) (lf 811091)) (node (node (lf 80999653353768227677749252) (lf 131950724497520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 8265096220299510841420) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907527) (lf 855766399552307222) (lf 65427317907527) (lf 65427317907527)) (lf 3293449)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297269) (lf 1026940570264436826) (lf 136901614297269) (lf 136901614297269)) (node (lf 1745101) (lf 7453250308979743342630) (lf 1745101) (lf 1745101)) (lf 3359035)) (node (node (lf 1279038238836817932) (lf 15435907174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 765686710423339016) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 107759119417412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 100064887291958) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 100064014712886) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 6125012668180596998164) (lf 14966972619) (lf 14966972619)) (lf 8523800679)) (node (node (lf 1187979) (lf 131951865233436) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 112158642618444) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 84667093221402) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 9150666047623862812768) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973774) (lf 972868785957175334) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211591)) (node (node (lf 10671579287) (lf 9150422824656682041388) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 74773770584072) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1071967769371410506) (lf 62129454227529) (lf 62129454227529)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 963882476215304203) (lf 13221798021) (lf 13221798021)) (node (lf 95119165653132) (lf 9150666026733141884986) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 6789149498030877360148) (lf 5839167571) (lf 5839167571)) (lf 8121032761)) (node (node (lf 1140957193) (lf 8486403079600620503068) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150611997831264501844) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 828753594659684384) (lf 15101272279) (lf 15101272279)) (lf 3178785)) (node (node (lf 14563860629) (lf 123158993305676) (lf 14563860629) (lf 14563860629)) (node (lf 12819325087) (lf 131949851967594) (lf 12819325087) (lf 12819325087)) (node (lf 15101313240) (lf 1071950177185366058) (lf 15101313240) (lf 15101313240)) (lf 3244369)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 7231790286609372577804) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574827) (lf 3408255))) (node (node (node (lf 13490004101) (lf 119856096428122) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 981894678385999944) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 82470351667222) (lf 46734814781461) (lf 46734814781461)) (lf 991329)) (node (node (lf 1812111379) (lf 1008892086894460956) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 8855446079352376918102) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 972888576092618784) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 136353804124246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 675614715594063880) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 999900278654812216) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342681)) (node (node (lf 125906229436549) (lf 8265123228703135580212) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 765688905285763084) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p25773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x882112c071044908fe049823e8473024c11c423b812608ea11ec0930479373e0498dce82b301bc0ac40a9811e02a2053c08f014d02b604780ac810701b4041418b8122062a0c4c0910311063e048818e9e17192c3324f0980a2376203aceb300e905fe04480ff032a05fa37dc7bf0df50d5e14a867906ad39860748e609e0f05841b84f0589c23c0e32686649e0309a4076828e9dff1a040e847299cea1ca277ece7b0e5b1e3c39646f185ce1bc23a7c72f0e9d3bee35186cf8faa1b3a0a0c0fd02813be62ab81d09def110c76d4e8583ba0812732c3d71d091b1e14285fc8d6701b40288082817b1acc05e46bf8f721afa358c065017a019435887cb0d8e399277ac60708b13bce0458e889de31cf434b4eef80ca02343428eca9ddb1b4439f4eeb800a3ba603280748f431f0c3d04ee78aa21172752cea503a13b161bd8ec480fb019403e4e6d9cda02f271ec26d1c793b9639f874b8fae1d2a771c09304f2036a206c09508190a8615080da9dc301947704e73817a39cc0a14ee180ee00241e04edf85f60d9a208c09508213b764d089a70bce26ba76dc07104f6036a76cc3e508ad3b5e74581d09dab152c22e4ed385d21bc2768c03b01453b3e30382949d9710ac032837b1d953b360328ecb87b20f0a35bc6b701793b262a581d09d8f01940a14ec58b9a101a761c5530a851f6634d875e8d1b0f7c032868c8d5b1ab405e420b8416084a3e1c7d90f861892760c065007e01d275fce3700f93af62a9845c9c9706a475e46f180ca39ec3c786f10422004c0038e4a9cf7019434f86cb1cf539b673682169d7b19cc1ac472b8f721caa728c0bd1ca2074275dce750da5396600c80bd1cb21a1a37bc78f0ded3ae613f85fc8e6f1f2c39b47478e5e1d1a75bc1df04011abe35780bc9cb70ccc05e8e5b02fd150e05e845d0a861ab275ac27f0c1d1aee01e806501ce065403b86bb023d3ace74581ca9ccf07747334eb18cee2d3a757c1dd04013ab603280df013e01dc755c69b0d4d3aa633f8a869c5f01c47174231811608c2753c06501ce06b40e581411d4b39d43714ea38cee2c2a750c7650e5e1aaa738c08f01ea09647384e9f84f6087a747ce8f16c1073e72981ce9d3b05741b64e2f84f638ba74dc67b140d1ad635a80bc8ed31f643b44e9985560b2a19bc2ab066d3a5e33b89aa9d2b19f45af4e9385560b22748c1c106cd3a3e33f8b3c9d1b0abc1a883368d771aec3eb86988d2703cc34946ed8f961bb2745c6e30d371f2c34d4e6180d23982744c067017a39cc0a4471f8fba1c7a743c0d706cd1a963eb86a49cff15f4720c6251c821e52738c057014d1bd63eb86f49cdb39c4376490780d239fa374c1ab032e02f405086ad0faa1a8a349c08f009a029a348c5df120d1a163a380bd0d261ada03cc6e90de21a1434886970e8a01e23a0c6b101791a3605e86ad0d621a1434686970e8201e673680789d0b02f41e186b11d071f2c3a04e818de21e3c3a24e7f83b6084a73ec37b09420f22347c0670d1d39ee03a800502810a4e14980bc9cf3019c0a04e779ce602f2347c68f017939d63e586c69ce71b1c738c7cb0d611a3e34786b29cdf02f430382938d6a0a4c381c6910e0539b600483c28d871f543614e6b80ce00fc0738e6980ea38de05e8e370d2d399e143807105de087a36ac7b90da91b2639e86de8d1f1a3c36481409ccb087c16f81409c8f391c3744e6383660502730c03d00e9397e3ea86e89cbb0c841b946d18fae1b42344c6a50d121b840e5473d8faa1cf272dc6d11cb31f5c3574e578dbe073272ac1cb1ca702f4728ce370dbd0636048818c9c9f0d9c13e83729c9b1b243dc86ee9c97050403a8e498d86391e3ea86969c8b1b84721c7d70d7539063ee87c09bbf02546ef4e3f8d221bc2105c6f1017a1a4435a42038406008410541918122064271ec1db0421064608781909c770a3c71cc0bd0dfe38de3ea86ac9c6b19dc48c4e33818603141b34e3180e20a1c717c1dd043d38b6038828703ba0882715c0f706e538a601180350401389e04881909c2b385438f4e2583ce07a43194e2382a60c220cec17d03391c263ec87089c4319141df84a49c3f0ad416c4e1d83c600da70dc12d1c311c4e3ee87129c330adc70bc32b05b138563ee87069c270adc09a82d89c23118424247c58f8a18923c0c6d90ed71f3c3b546958d2a1e0427d4e0f80b608123c3c3690c291c8e3c387930e4538363b38e0b8fba1e02704c6250f061f3c3e24e07894a1d9c3b9c7dd0ee5381636c870b8f9e1c2a701c32d06d93806151829b01b537fe14182389bfb0a0411d4dfb898637e622f84829bef007c01983b09beb07840ef83489be70d141a48df18126077c141823a9bdf37a41eb8bba9bdb0a446f5c6e90faa1bfa393c7d50e4d37a61f583d5177d379e3a18de58f721b226f1c2b705ad378606680d3006d078e0f081e30c65377e21f84109bbb183c30b827f1bb7110c06d466b8c9619aa3c5c7d50f15376603680f70105375e22b8dd58e7a150e3ea875a8977048c0fa8036896f12ec31484b68a7f150c06b853e9ba711cc23a863105ae37460ff81f9006d373e0f282389b9b10042ea47978fb21e5a6e5c40109fd1f6e3ee87da959318b431485ab0b4a0a2410f446f88de2b642628afe88df13242678ac888db11b423780369b9314a46e3c46309f5) (q (ReplayFast.packedGroup 6 0x23c0498333184206646304837811e20dc7f28c550332300a41bc08f012220da5fbc6770ff120de5fb8cba901719fc40548299e120dca389c3510ff10bae7f5836d188a1ffc09d808f01220d3428e81a7023604b4175867f106d0bae175867f10510bae31e82af06220b2c38982ea905f20bc2678836907f19dc41f4feb811e02440ae81a6988b00ac0648c4502b2023c04881a702ba3f9c40a4fe9811e02440d34fe78c9a19a2622c08f0122057c0d348478cee211a5fbcc4503362fda7f2c195032e2f72604c19918113f8e32684e50cd13f8614081e5044139267248e789fbf09ec7ec496f80b202aa4aec96f12ba0e344a44fdd83d607b43194fdb8116099435a4fd983ba08827ebc59b078d3f560828e729fa703d412a80aa9fa3070419f81889f9f09e412981df04713f3633b867d16b13f2e33e867715353f2603784b69f8f15942bf4fc59eba0f027e1c42d07b23d741e34fc180763efe20b80a09f7b0f641e34fbb89f2100a7dcc6d50d520282788c0491e213ede07e8105179d3ed634386989ce7019c7394fb380be00da7d8c5731f5f194c31941d984ca076412182329f5b10ec2c983c29f5706fc08781589cef06b473b81469f530cfc6ff4fa78c9e0c7c3344fa581ea02aa7d1c35b057a0d0a7d0c27d06cd3e7e2b1857c9f3b117c26084849cff158c73f4f9b825a0b627ccc1351f2f0c9c16c4f958c9e199a7c9c10903113e4622185fa877315c40fb8586875f0ebc01183b89f1f0164210837d07613e3638882c89f1718bc2c547558eaa10727c4c2b70691140629685009f0f0c9c16e4f858caa0c1a7c1c62d0b0e161402f837f0761385670a8e989f0315c401b4f7f8f061dac24242a18ae215bc01b429985320a827bec11d033d3dee14f836e9ef30a7c3094f7785560ce23c3c7870ccd3dd60ef823a9ee715942eb4f7188c213fa748c283067e3a427b7c0690e8a3a0c71f8741001e084a21bc08d086e1ab23d0c01f040116763d0859c9edb01640544d638d4a1cfa646c1bd03763232648cd63037232427b5c37b07be3d7a7b4c06709421f146f381488283010c03380e11ece050436186a29ecf066c04f4f6584d20d4a1f4c04101d20fa403b4f6384d21ad439683529ec301041e98f5f87863d7677880769eb7144428d818b003e02a27acc04d01513d5e0df810f03113d5606380c50bf13d4e277855e9e4f027c79381cc9ea3045415b81889e9f06e41748e789e9b080c10282b905b1369e217842d1b4d396e045826f1cb53d2e72382129e273c4c19a4f4987020ec27a3c78309f53d1615a82d69e8710bc3564f4180de071406d4f3f80760f9420d80771d573aac0504f3d84e21d0279dc4f703053ce60d28e709e6f0d7c06d4f35809a03dc73882591e67148c0554ddb8392376a798c55708ad3cbe1bb83c09e5b041c0ac4f2b80be0ec2794c1cd01423c9e35286e09e4b0e041da40758076065c03a4f2385ce398a790c213002e0f0a787c4431e1d3c7e17f82f70c65376e1458dda9e3b1af43534ec59d8a38f278dc41b01413c6601d8ee89e2f155c0e64e4d8286393410c4ded84ce16543018ded04253c5625081489e271c943124f11890204826facdf504013c3e14585fa9d77050c75d81809ddf0b7c19783669db31a6c03b4ed18d161c1a766c5971d8f0ddc1e14ec58dde1c6418947778eee1f02759ceb300ed3af63618e629d5b06ac344430b813e0c2c3534e818d3601f2147c69f0e060a3a1c0c38106fe18ca73ecee91c92398a389c7130e0d39b601d807486171a6c7744303860618ac1854e6b842e37a674083c28d6301c4358420b80d2082a3eec0691cd91ba607086e88faf10cc777407980d601e23eac1ad1cd512ee09884ba8f9f03ac76c47cb885e3af23e4c26905291f1e0468ec48f8b10d473e46bb81fe1aea3dfc0871d5905060d681408f7b06b476347bb885a3b323dcc0871da11ede1f68de880f7019403d407780ca01da108c0690421028e04380a28467022c1194181811206020c1c08903050f1603583c4878701ac1e1409f810e027a202c08d08090f0603583c0879301ac1e443c780d60f1a10ac069042908660348218842701a4109421780d2085a0a4c0670291050e0338142828b019c0a2414780ce051a201c08d0805028604380a0814b021c0524235811608d2203c08d080d1e9e3e787c48eeb1f3c3ba47998f9e1e6200cc7cb00311e4e3e587a68ef71f2c3bd47178f961c5a35ec7cb0d791ab63ea86ac8d071f5434147498faa1eda398c7d50e911c9639887248e231cc438846fd8e621bf236ec7310db91dde3c987768edf1e4c3b747578f261d5a36dc7930db51ec63df87b08f471efc3d147558f7e1d523cdc7bf0f351a2e3ee868a8f5b1f743d6472f8e5e1ef23d5c72f0f551e4639787908eff1cbc3bf47658e5e1d9239dc72f0e751e3e3c787ba8f531e3c3d4471b8f1e1c6a3bec7b90ef91c663dc87188dcb1ee437246878fae1a1a39ac7d70e6918963e486248f831f1c312468b8f82189200cc68b00311a1e34380188d071a0c00c407581ce019403a4f0d866606d413783529c7b01a471e4e63820a019c731417f835605fa74fc0711d3d37f60498dfc9bff024c6ff4409812a1022057c08f015d02ae04780aa843f01c410f440b812a102a207c095081d089e0388226844701c4111422180e2) (ReplayFast.packedGroup 6 0x2f1a247cff307b2123a687c1db04152e2e4018580891f36746878b8b1fe60fb41e583e5091e366a483c26d120d3fce5c58d0f1b3a0f2c0368ff317760f842478bb09fe701b41e583d5079a2ecc247c0290036123c78ec51b07612ea60d681d097172e2c6ce806d1e3a05ac5d44f1d8aba343a5c5cd9d02d60f645c54d0f9a1e3716400888f0cee224a6cfc3ed07de36ba6cec06d1ace2dd65ba83ef18dd359e1ec8ff29a2f1b940e84d0f8a96114a67bc7431d0637943a0800d028532fe2b68586996b18b431384b88dd302243744bfb84e63b4a2d6c67b114116a62d686270b512dde0d68bcc88a701b45bb8453174a2e2e1f78d808fc701bc036811b02dd114e22983cb10022ddc3f18b8b190613d41f28bfb09163672615c19b1e392fee22983cb10022e2c64184f501a6033c289854090ef21dc65f8199180d21de0cd819517f51ee63618e7888a7124c3f183e516ee112c22983cb00e201bc014801b004e2e2c6158877076a2dcc6508d3301fa33dc3de86c51bca1a9434e8ec11cc2343c6b387b9040930ae037806d09b205c243bc877175f0f941f78d9e8f73090412c87b9185521de24983ef07da01c4037801b004e21dc69c8ca71b5e31bc25684ab01fa33f43de86c51bca1a9434e8ec11cc2345c6b585830c660b44100824104b21ee46184b8b8fc60fbc1f68b7702d636ba3f1cb7700da1f8c2ab8b908fc7112c5bb806d177a1f8c223845301a6033c5dd816b16ea2e445c584930a8d2e2e036806f16fe06b407e8071173239cc1398267175e0da45d047e380da023404487e317722e242868b7096ef0f641eb84470896034c067806d10ee2eac6e284930a8a0f5c1ec806d07aa2f1c0b58b771ec221dc41981ad09ee03f465a814317161b14286874b17863fe61bd84029fab06cc7ea4b71819e00945b7c52303152d9e5b38b7116ca065c5b74b6796ce2da40cc8b8296cf066c0ca8b669fef07cc2c04f1d81423c740904ff59b6a2e927f9c06d16ee0f5c5ba4f5f802e001c7af4f6180de01b45c083d716fd20ce0368b9307ae2e42400c32d106620023fdc2e70ff53c0e22f8e209da30a7c1b94dc581a6033c2a34db587b20f946bc4dad8a8e2ef25b9cb7307b20f946364b7380da2dd41e68b729ac7358c0504d7f88ae1a0422c4bc58c9e0c8c333487780da213c6d983ef1779213e1ec83d71791200643b884f00da2f146d683d900da0fec400484f909e0c3c64bc06f00da05da427c06f1e060cb44278d7f192e12644024d3786ee3d82652ced1059121de65280d3019e01bc2a388770a89329606980cf0c9a151a44cc7350729222e327866890ef11c425c484f81a6033c7f38546907b20f46d985951b6920f62cb859b1b8920ce7ca884f106619ec41e484f819e034c2728547194a199c3258877109e0efc445484f89e6213a43bc8770cf621c2445c8990cf6222a427c8590cf6213a652c07100de35fc65282e71a6d3fc63898e989fdf0a7c1004f8b83f63e2c16b4fed8ada16aa7f5c6450eee38827f2c69d0e860f647704f65835e3d9203cc07904253bee11f82bd0689353607281b7033213e478d8efb1a993e361bb83cf07813dae13a82129db33b643af4edf850e3b7a7a5c0c7018a17f275dc4211d3b0df42044e55835e39526a6c0ff0332060268fce25043d343627c81829a1706cc082814899770e143194cb7818202fc1be805d006d32d60d98105032a3aea644c0f301051e163d88784990701bc036817098eb19543194c53871e20c62b2857a8c37186c30e883098a30c7470f4c458ada1612621c7570f3931061ce83ab006d30fe02c80ae98771594601c57d17ff3e343cf4bf189e619b25f6c08f012607ec12f489f89d619a244dcf4b00ed22366868c8305ce342a03ac1ab00e9220e325866690ff13747f3484789e219a241cc15d019603241b3836c8f831f0441bc76f090520863b787c09037314c621819717b50576196881502ba220c33b8820900f15f4401c79b0e191fce15482ca82bb0cb440a815d108d1f9e32884b882bb0cb440a808f012602445f6815d0fce226c44f85130a3e201c401817d013a2fca175c677103505760ae832d102a2fb4065802d043e08ac5f8836910721fcc43f82eb113e146444642eb811e0244175883697e3032c0648bf090ff21fc288888c97ef15942be4bf186ce0dba44dc09311362fc40cb819918a12fc644d808f01262f5c0ca8bfe90ff21fc3f94bed8a3a202a44fc02b003a0c9c09c483f845610046a68c8905d2347a418c4850fff0b2c389c7110ee10bae41882e9187631d40cd8bec82bb032c06482eb0e261ffc1b3802b019205640ae8fe31029057619687f502ba20da418c08f012232d461f819b17e11ffe38987ff005603240ac883f09ca20c241fc7ff019200ac0ac87131e0620c641d8351114920be3cd857a8e27220c3ff82eb17ee1c4c1a68e9d105e20fc1a88821113608ac418482f819200ac0ac8095012205f4417489b811e024c0488bf3196e066c620488398c221be33e8677113d20c641c8351113520be418882f180611c4257850e9063220c1a88830905f1444289882f06a2225c267886e8fd310cc7b547138e261fa25fbc2eb188a2fda630c08f01260a7c12e4c458192032c1b38c4498ab032c05f82a490ff05f443f4c459d3a20da610c32706d9223633f888c9807))) (q (ReplayFast.packedGroup 6 0x6fc087818a85971f3438487690596188c2424e0d9b9238347ce4b338ada3c72571cae315d1138632684e109692b8e2f08ae295cb177c2f38b3294d3177c2f38ae489a713242698a68991f11d431947b7991e1eda810c4611ee23834241501f853e185a80ecd6702ed176680885d895cf177457345d98ace179c2ec501b8f4e1ebc2eb5019823a3e7280bc38f1bf5405618887f2a0270eb40fe858a9d2b3a5433c867716b93a5674a8b60a0231e9c3d74a15942a19e433e8a18a01f2cbc33b8b2ca01b296433b8a56a0172cf433c8b389cef019c73b500982e60fc40b744f989f21222803c2850c2140160f28281047d400e33b890e942b285c33b8a1494f3042409c44cd899a133c2608a78a0032b6c33b8adc9fff19dc47f4ffd8cee28327fdc62305953f9614285f89e4f03847934e5b836a396a0e9c0e103a53f5e0758fe49d9f03c47674fc381d63f0a7b4c1bb1ed11f5e07587d696e301145b84d0d836e34327b3c43b1fad3c6e0728f1a9923010c7b3450188c61402646cc8d19213cfe0728f3e8f9703bc3e54ff381da1f223e3c4330f8d1f1603587c48f7f00ec3df488f8856223a2a1c1c30a853fae0e18c86999f010c667489f865a227a76fc1c51dbd3f8e15b83429f9304b46284c89809a32227b5c32d1fc5373e1408dce9ec33cb40558f5f8042008c7adc23b01b2102a7acc59b00f13cce044808b1eed3cb606280c7047600d42054f2988860a1406d4f1d8c9616923acc24f083a1bf43ac4eaf83e6093a753c1dd043d398615e83049bfb138c25b4def84f608926e2c1dd044536b67af82149b3f18bc2d54d9d8c620c226bec0511d5d359e796817880f33d7c03c4d4d888607242a24d4b80b604e269ccd851b1e17346a54c0987223f1a5fecbfd18123302636c5bf18d92a461ec8bae951b2a3454885dd152d2a362f085df151933a6329856d0b49323e6478dee99ab0d241298df28f6f323c3db8bc6991f0f646cf4c8392a231b62e1899a974f0e441c78946861700ec1854b7381e63d625b4c1df040922a62ba8036911f0de420a840290e30d241b3483383ca37f2185c0df061517d61788e908be7039c774404b80960f8c2bc83968a8710fc286854486570cac333448f914e22e40f988a8891716a42d283010ca20562224c5f301b217d21dec27b04410eee13480f10c1a150a053c59b1ed5006e060801b1e66029a031c06319063d82107c4610905074e0218c6c80c7123c0e98c8307760ef41eb807100da018c4198b9b1786105c10743bd87962dcc67481d3091e2e9c6418b73085a03f41e5802900360ef424984d909ca0ec42098833035a03bc2248143111e1b343b2867d08b50ef65d38c8316e60f2c03683bd09162da21dec1d3089221c425084491b89083e021808701fa06b4070820f199d0eee06980290816107c5b9420f8d4e1a9473a83bd028602ec1dd820e990f14340c546c58402162a1dec6c5077a1aba118c2310dee3f6a1dec3bd02852dce5b98c8387b2074a5fec19b032a2ff25d3c48f0236320a107c043010e03f40d68ccf01c21a9c3518e7500321ab41078e78891700a400d842509152e860378174971306ec3f1c4a10285111e23e83b083a7111c0e983ef19f9074e247844700e201bc0738b890fc62e840d68c87191e1124730869d0dca074a5d0c447091e039c03883ef08920734371869b1ad6398469c47e38fc60da45d044498a9611225d0c44707de2e842478cd501fa2e245d34cd580de329a5d3cea705d236425d0c0711a712e262478193088e0f941f78b8903362e84618448b89160ec25d0c0c1003602a40678025173b14540c54b89832a064c060801b10ee335421280a88fc71f8c24747e58d4a027a229c45f1fd5111e036848f174e2e44223854b00da01bc5bf81ad01fa050c73a86e3019e030407781cd0326066c0ca8b6b1eb62e22223c06d00de2dfc2478ba7172206b407e81431cea1b8c0778449039a064c0cd844716d511262a98452888f03bc036806f16fe06b407e81430d961c0c6f2807117320304031801b014e09042238b9d1a9a0954228844917421f9413380bc888f03bc036806f16fe06b407e81431cea1b8c36286f500e22e640678025011609b40ed8e730462111c19781cd031206545c44d4d8182006c053824100e201b45cc82551742099c0768290999f066c07080a0974f01b41e58ba7199e2eec1f08bb119d300a400d85191e39333e0368ba7091e0f2c06980cf018200a4012801b09ce1574288851b0a3a2ef40c583b1081202a45c48bb117722dac0248d4c98db066c7944c2b808603846154ba780da2e445d3855310112e9e036849301a6033c6d64b7380da2dcc5d883e3177d2dce1eb887b879a2eda247c87b091e01b45b98ba5171f0f345d14b739b3a123c5b94b878ca216aa5b9c16b16e52dd632884bc90f70f9443d4b718492028a43dc3d9091e36746bc816b18d9123e2478d9d02d6359c43d806d16e921ee247816b1b3913e63b88711059d123e1e58d9d091e00a400d848b0762146c28a841f16e22e1c1ec8d7d199e13e443d855319d12e1e03680290036122c1d8851516e2107c28d8ba7170e13e443d8553171d367624785270abe36747e44eeb81d2099c3568e730d2e3baa6cec3d907aa36727e4cd9f0a4e3f24037806d17222eec2ab8b7f092e21c26cec06d1bde) (q (ReplayFast.packedGroup 6 0xe1401980d70316412c1a482a70c5616bc33b867f154a2cdc4ed8a3b0aca16cc0f983111805233633b88cc8f0f144c01445d58ca218ca127cb430f0e2cd2014c5d511fa093c014809516de183c3aa8441082200d41c28cba96df183c22085fd082200cc5b74e8f881a103c2208f790d892dbe06a835d050a2dbc1a34cbb84763e8c30b82a31d3e32ec31585aa9977036c621c23b106f0d7c1a1479d906220dc3ce4bff8a3a062c1a44af788be2bda2d7c21f0b5d2fc67208fc6954b2d4451fc67f165d28d622589f094332a74509c67b1509283e33b866f8cfe26522a8c5510cde2d0a4eac9b71431272e74786772071242e27183f28bab093c2ea902b081923f612789f7081923e633b892a91d708a47b948e7865a2fc23ffc7ff09111d163d48744919340f43ce48c7857a3e8c1ad864f064620cc18247b58c961ece19686668f330aa4323868a875b16342c383ad1f011d6615482c8849f145412747559d6a185a385ceb90c2d1be63178df28ce3194c184448f8eae23f2127c517091e23ac24787b5203e283c247824f203e0ffc33887590cf63e8c48585650f3207cc3d9809d0eaa14442848a2706920aa4315870b0df21ebc12885d1051a176c309470b8e160b241878666918b015c05747b38a222a7a3ccc51113951d6624783ff203e093c3ac867115462bcc4e68ae1013a07cc28483490c561e64538838d18863f1a3ccc4f30cc91d6632c87558a224002247c517091e1e6480f8a0f203e145c247875907fe1d543d988c50aca07cc60488f90f29231628888c88f6714444734755918e19ec28888c48ea72ffc604448fa03e283c80f824f091e1ecc08e83ff142628fc04e87550cf63e8c55281f3072210742888753146a1c2c4ea4aa58a222caa3aac11d0ea928fe4f0867b0a22275a509c511156127161c18cba8eab2d2c7d183910ea9123e80f8a0f091d26f64f2867b13b1141e65f85a90c2a33a471744e183de32fa247c48f023a093c80f83ff137a3a6c796867b0a22141c2848349054e0af4270809d147e262a270c67b156a284c51089c50aca07cc321870d0e0e1a2c3cd845f1f8e2a941c784e114c53cb674d83ff203e093c24789bd023a1444283850906920af4796809d147e2672796cac315762adc82981f30e1a1c3c3cd876f1f8e3e741c78aa909c2299a74dd01f0a22246433d891498bb06b473949bd8cfe19dc4de8969013a411c51fc1f3072240ea4dec677023a277c4e48fa30aca0e444de90150e1a1c3c3cd876f18b9123e80f848f141f1b1420589f78882183a362c03500461b123c3c5670bce1742247c24f203e0ffc24785110a120d1c1a4862b1432413482785650722414404e841d0ea21eb42e885db0f0d26de33f8ffc891f407c1ff848f0aca19dc4db89f7013a0e4420e875111f31eb481f85d0891f19dc507424f891e093c28b88eb91de19ec28888ea849f123c80f8f5b208a23e412787b595da144433d8ad6849f08a41ff8a3f1ee61ed437e8511139607cc127809d154619ec54f49cb939a19ec4e54a3f95c219ec485c51115a923e6247867193f619ec28889f8891f407c7ad904504520ffc3388517091e1e6648585110cf623e2247c5170a2223247b987af0f32239c2478c0891cf23a433d88e69193240c33d88f68eb32334288867b11911d5e33f8ffe8ce3407c7ad90451ebe3d84796822907fe064c09c8757023a415428885090ce2412c55883910eaa19ec4eb81f3013a1d623aac9e1147e02743aa870c95632ac433d8abe947f278474d8a3ea0af1c441665055823a08a41ff85110a12412c3388f730f5e1c2c3cc876b138a0e44604848903e6155448a49c5a0a619ec5108e9b1389414e4e48a251d3707cc4eac2a90599221e55a867b158519c604a8a131d3619ec44389d5013a2f9c338866f17ba2fac1ae835f0882036a74dd04713be02742a88be6965b2d4433d8b2c94272abc33d8aba8eaf1d5c3d9ca130a223a6a3abc3ff0a2241347b987b30eae413c1c8841d013a41464db867b1365413e4fb867b13e54136507867b1409412e15e835b068941260f98c08a08f14445974f5b806200cc7ad50459ebe411401a86c5870a0df43625045881607b46f0504380ae02a2820c79d0f3e1c443b782cd0c46121a81fc5db0c1d40f63b78488a0773024621cc4308394006800867b0cfe2bca81cc67b167531762bd865d091123f6488867b11f9286650c867b1415313e6278c5d032e2faa2eac5d5053e108c12e45d58a2a175281bcc230c1a30e281ac5bb132d24e618889388bab148c2ea47238e460ce22eac5d5203e146c56c501ba03619e433b8aeea0372bc433e8af295b3406c33c867b15b1406e578868115b91756114901f0a36406c2ea8e0d9c1a40cc33c8677167d40ce7068b410cfa2d0a706c67b0d0219fc5b145d5a0160ffc20f8e0d206619e458b88fb08c204742ea8485097e3dac57f84c307e62a0a819c3ff132a383633d8681121e2c9408e8e0d1ed62c3a805d00b0cf61a045af501ba036282650486791419406e33d8681142d17563b687670f62382c2ea866f09f5034e2b3901a805300a4069503182a637f2069c0d3082118fe32884b48bb3159c31f85d8a05f1dbc3ce502d8f0a13fa815c4411ef1401e13c900683db07b40ef8586a05311d401b50278c5a189c25a5025874a3112811c3071e3b) (ReplayFast.packedGroup 6 0x27523cec38f0b7e1e724eac4ed0cc9274e06385488f0b0e3c532465b88c2118c56540d18f0a372a014c65b01a2275c014900e8cb700a44e585210cb51d4e80882c88cb727544e989d70cb60af415380290cee40044ed8a3b0a4607cc1888753156d275632d82b7005227524f9ce0106e523ae2e8878509f922a630682928cb7148432d48338ca218cc3dac5731151196e01489cb13a627cc4eb80290aca23ac28b86772002123c32d89db13f211840f988330f6a28ea475c9d313ae145c33b852311d527e656e84c5160527ce4f9867713f127fe552803693f3275c4508a0c93e7275c01488a11415279e01a82048f6b0d6c32a87b493af19fc4e9c029132600a433d89b093730e444648c08936711cc7d848c79d42115a118c265046120ce154831119491ed6190883280533dac2908029118e03444d98b2b14662bec5978ad508be148c5578e1b140a145c58984010a5a13ec3c18ffd0ace1ed459449b38052034433d85231576112c4738a8a805314847b580288d2b1c4c24340299406231c06885231c36145c29f8a3100522ac44eb8ad715fa281c58a839103e614b447383af0406344a014c8c71406148c70d85171462274c0148a211372279c5148a2708020e440f9852d08c61a547e34029918e280c2918e1b0a2e274c2b28a310a7e282401480d10c86239c10189b305521b144f9846114c62fc24f9ca9f158a100468c49b3875e26cc4f989f91ffe34424e9c56513a62bd45678a2d13fe2aac324845f1f3528c65818b3d1636283456e846314612826504900b15b22c5c2b28461146219e45598aff146e10047a34a318aca2c0c4ed8a3b156e19240f982a91c823022475c8eb1679280e2908a02944b07cc48c4a039ed619ec4638e1b0a46145c50188e7146a2ab451282a914612ab633d89aa946319ec2b2902b14622aa42258a7a946311842b2867b0c9213047d787c108020e3c5334a03955a280c57c8a3116422b4c1c882a90c92130422f85650f8140ae33d8acd154610047d75015a05e3022688c461072210047e387951c1613ec2938029072210041018d109a3314b468c501190063f1a7ffc1f312453d1e2968f4694c70e441c78a629f5f19242318fae8d2b1a543ca4aab93fe41245554833857a20cc7304f479ffa3d1a475cb1b156e23ac56e4ae5871e1f0237ccae50df22d027fec2a90c921e9a7d7ce091b913e6e1548e408ba715942e94f81887e15024e2c441138a1042796c7850ba137d6243902f106136860f9875891d710041c8820f20421db40bd87b111d60d2265dc391041e068e817858081a3068c06884cd856e2282247cb1b0cee123a0d1c4cd11ce231c0d144cd91ce148c29084cd0f6718ac3d94b17963619e458b4c2d8716368420b8c2c8347068c7b58cba944b28942258a1e946b19ec51a904e99773eac196866706e605bc3138f090b0d303e1448d1e970f161402f8200966f031c2a34a8788e63742542c4430a8122861938f9a912f10fc206489388e618ca443ce430e7d133626688fd1be6008401a83b10b111ebe62085848df3177459b40d18a2e0342323c43f0815120e1c58dfa81a32754068848f049f19dc33f8b1a81a3148c12784830a4240044e5888708c210044c9867b114222943d78a450552191c1c383ab073a0344161834902f615548104647988a1be43238b5a890719fc33b85210a46093c80089cb2066224c44b89db156e118474784010f5e28ec154863d06221be41c383ab073a2a1c24182c301a2131432e85610ace0d0c5818d850b0e2cdc7338b868df31be42c2817b0ac238246e547af86b63cb47d145d783be3a6a270c56d0b11093e4ea8523049e19ec33f8c02849f3e042918f610a42138451c82c516322cec154824e89071a2c3d387070ea21ebc164841d048e175a127cab508022a141c58b430c86120c0c2824f188a32fc328805f1f06303c100424f966a32ec12744838802120c810876d02f61ec41278c45197e017c6fa44e18cee138458d4a87841e40843b8817b0e22133416481ef0b0d13862308677139628ec5438dc1055218f418884d1041e1d9c3b8868b0e22159c16484e1166d3e0629090009ec30c847afc35b06d93d6e010803507613cb60f68e9b06dd3ae62b68fae9b832adc1c58a8695b70e7c2c544d3862224d2266c62f0ae223f2162cb1908c22b6a0c2c185099a134c16240d183da0342535cd030aa63702263c2c3068506165358eb9098d0346068818494d72b1456d84cb14d53ae626284d114e5131e54284c316010b1656584c714dd0346068823a830b0b0c01b818511f90b0e16182c5006d3ad606c80c705493a6e13c823a9977159c8084c13824239140e64c0f858615c43194c039586112c54e4b6f86b60c8473046f98b0a1be42c6438586fa103a014c0290a3200a41c289bd89d61e1e196866c870b272c1c280290f0e147c206840f01ae110401a80330a42062c7bc88fd0c56227a362c1f31229154613d8610870b00a428c89d50f0e2dbc20684411ef200a42908384891f2c6433d8b26870b1e1c5b7840f00461b1401a8209081a031c0558441070a2cb4443848f137a02740f98c0f0aa2304a5b7c51f00512a9632985750c650e161c280290a322752419c833068523f61a483450b5f0a0c11d43858f0e00a428c85210a3e3a3c20684411ef2103c01a80d90476)))) (q (q (ReplayFast.packedGroup 6 0x87c0f382d68a170a1c68f43838706142c208506b946e00da057c055015d41a60fd8cbe95a72b4c01b4b2988e22ca2658c1b3036e32c2147c28f1d8141962358f598caa054c25c4c1381fa06b46094e078a2214740c54ca1809a32826dfc45f1c0d0cd61a882af066932e6221906497eb36fc5fa8199197136fe0cd8bf4842f09cc10b4d3d811602246654d3b83ba0bec143821e9a6b10ec7ac4cbd81be01da62dc1af01de1ada625c285047d30166028d3b1b52166c6df4c05980a34d42c98d3c980b165c2ca8daa97f32fe40cc819518092fe65fc819b197930066008be098932f94625819718b5300662c819718912fd6600819517e916de2db899b135a16c44d149979336283449445b7a0d226642db8996a0d316cc2de89a085ab0b541b95067807e01da832c28b0bf1418e7ee8238a0c310fc2868e9ca0bf10fc74e4e8b9d163ba282ec49909a9416e1bd84330785212e42581d0a0b30bec1798370a0ab022c0448bf29c7309ac71c8bf0a0a706b47528e78a0a319e4488473b8e761aaa827c0510b0a081a78bc0ef1e2d41360f28281043d41261018e851edf0ad418d805b05b1005e7b783c30022005c1054f3187aa3cc2823c37d0c8d411614482248fe704743f9503d82a605da81dc42b08b140e610d8200a0672b2c01b812305b10c7e18f8f94939327244e34b19863a0ad458c8feaa05f04d42748490939319dc4e4502b887e10226ffcd911ad630c46ff82451aa940461b18370a01f11d425c500b86420dc27ffc31b1e89174e2b2879b0f62174c2be4ffd80be27627f5c31d16413f5e2cd85951b013bd60788ef49fab181c0788271085602241494fc5840205c46ff4c09807a03fc0ca80e70302302403b404b882a012a24bc1bb092e06927c6c4391f193ed621684991f193ec6219837b07813ebe07f81ab03013e6e0878fea9e2b06ec78a45ad86ee0f3c2408394894f202433f85ac88cb03f423284a69f0b117c2524eb381ce3aca425ce8b00ed2016425852b10b116b640488050b593d8e1d38584900b201429588168b5b20042d64f478b5a202279bc62f0c4e0c2278dcfb500ed3bae2508db28ba7174c0f7822904b53b3e1d38c449c970a147ee8efa9c8331441034c91885a3f5a5f8c26b1d9d137632684dc96e3149c5f840e381c62dc2423c0e11921193e3278325108d388e13b8e4a9c3706bc7b14cf780ce33da3e4c2690d6a1c0c3e44de98b3637a40534e05835a06926e0c3e5008201da6d9cfd707b237943de8015000a3f126d3c0891fa919960288e1c89bb13743324d51823a3a6268cc05d076106760ce8e051d311c2e385860e84c3098412f8297047d344e1298369068d055e0ab830895a72acc5694d1182960c22652c6290c560462650c0f30155323e2b783a10b092cbe597858c98eb18bc313830698131b4434c4c038b4618ca5c3c461090d2d0e32985aa967b2cf412e4aff8ca611b457f41ed83da08fa59ec5f1047d2cee2cb8952966b15c42c348938caa224a093c1ff024d2c9e1008b1983ba29d256ec2b51f61092e115824a956b19446474a938122024c1a449d9812a27622ddc5bb1349295e2388c7480371474290801a946b011c78d42c58c5e07845c34171856e0b6200dd01f14ae145c00d8171114204b419382bb034e0db40e08e2682e3295c2918517146a05c409582011d6e00d420783b1188a0b145a1867f14b22b744ed8a93167a37041158d5082e3145c2918a57146a006c0d387a11c4e030c06b86b3037e070c06a817109ea3e0c3078b750bf91e8601887a094af407c0144a0b80be16124ecc37d006d1766207856f06fa162a162c67b0cee2cec52b89d914160b1455a8b35163208ac15585d8946b006c593860f197e148c28b85870b1a185c2b78df705360ec42fe80d700ba28d2593c01b00ae00a20d2c0fd0285015e14f82608037300c59381a503f6015c0478523003602ac06280c3018e03d44f9836f06360d9a0d2cb27034a3e1a601c4cd164d2fc621a8da69687300c5a145d988021762593c521164d2e2e495867712512c9e593852316fb163402c8b2f876215bc2c342338b9a08ca593c057164e148c1d88035203e0802593cc450a46407c5934b2987061022593c057015603d45634a8795a22b4c54349d38186274a229c56708a52c860a98a751f0a2c6e1438220962f0a2c2fe4ad995b2279257bc4a11fa92b4615a8c748cb7196c57b8ad0929f19ec4a741279ba22b2c0934b158ca62bfe5598632824f049c16c4afb807a01da57ac1130c6528464f6822b14212b665b0822b14c1213e4278db295ab0f5c1f78ba495a719546474acf8b0e18bc16b4acb85720aec01b4ab3857e2aca563cf4b0c252b160e3817695670b0401b4ab1970212845df4aad85120882555cd5b1b2e0ccc66d4aa580d23baa54fc55319dd2a4e59e8ab708022c6a545c65508ea0b043194a758caa388a536ca511d2627ea531c12d05b928de085810d0c6528d671381a686bb0d7479b4a3384f20a92518ca930cf22a5a516ca2d09a2131453a4a2d94da132c5634a299eea3f8a513cb8b059128865be83d919410eee0dc83ba8c6f18dc31d8b0e861709241854a0d83e6245a504c5c10b7a255a42bc06310ad281e2308b24940b194c2d34a038a3a00a23c2c3910f0927e659386791645275e27783fc93ab0ca41b6464b8c96) (q (ReplayFast.packedGroup 6 0x6e486045e9979a2f4483380f704f61ecc16f80710442163c329807f01060f2c190900917be2f841bb842d07861d0c6f28e63028e39e45e784a101f62f9c01b81c30ae640b47cd45c981de426c84c87650d9901fe5f4805100a613840298bdf00a215e403f83e312a11076216803f07de01ec35087650d3e1ea434b87490e7a03ac3048beb0c02164c7d6845d08b217247e18ecb06ee2f8c20e843f0ea22f9c3d6852b0bd217b41388f728c1310b401f83ef00f61a843b280eb08862f9c3048ee68ddf01c417c86330702044c236847a8d9310ac1bc840487a318045f443558d922ea218bc6ff0c022f6407b8317201221d218bcbdf06ee0f4210ad0af03ae085485d86ee842301ac5e881ad085a03bc1088bd505ca0d3485d8ef70d9639d4396871b0dc6430418b831303962f5c0f2828106aa05ec04480bd04d22f6477d8e9e8daf0dec1e14355833e1b5c38f8f770cee0d5277bcbd1035a01ac0a38e79094200347db8be7017a02440e1826904ee2f645f580f71ded42ee5e880ef035a1b942ad81d084230b940eb827304221bbc3768de50e82003473c4e4d8c1a40ea025c37900951cbe2c7828117ae022c13d8bd905122fac033826301b2035407884310c0e1adc357872f0da217ac2f685cd0ce62f8c5f3854909ee14345e78fb70666060a10cc1b900ce0ba400787411d121bb40098218801f00340078e4ca0cf06b40d78f0f979a1c1617d8bdc8523022c5f0806b17d2037406380c3018a02fc7878b651f362f445ec842d0c1a0994121829305221c143b290bb21322f92787cbe117d2037401f83df00ee1a5c85f8bd101ba031c061803f0b1e022c5f083d91f8601ec249869d0dca3c3c05b826f04e22f745f585a10b462bd45e684a117ce3b242a34af585f605640888af49e1f01943ea86ad179a06ac0d78bcf17ba0bec7d54ed5a17e2f845e880f716ca06b4045806501ba031c06183d91b661284833849317ce1a5c350869b0d5a1d94860827117ba2fac78785ff1daa151a865ce1517b542ae24984a12155432604080f89d8710bc76150c78de243161b48bdaa187023405e86e51df13e6e03680f701b50d4e28e8f9a816b022405a8003179e0d4c759832f03260622786c0dd00f93bc685f80dd17c20dec4e28be89cab06bc13486ac938b0f7c1e18ef100f91cae17d8bdd05120be418090bf0296053c03782df012a110406d80dd17a21cac4e28bd68e5706bc045826f017a395439581931e1a0d4c5e7832f0311271614481e5138a142477d50c1811609bc3a050bf885a2f82723c2111c8e01f27d9c3811f6542f60dc8684a17706b40b18bcca173345c3b050b7818a031c2fd50b587ae2fa2859c16317c942c61e190af8b2e2fa2856c1e503ba097a855c159179937b616f81448e8b03c4306845c87a3164c5ef857907a23eb43a285c89a6b398c5e74d0f8116343a2d7c0f104ea0f6469a423d8c0616542d7808b0112003c5eb8bcf1bda0cfc1418241047916be133806904160a4c0ea81db048216bc5eb50a983622f4244dc003001e226a853c07d16c93b4e7698bcca14b2f3c851c1ab17a142868268bd69ebb1bfc5f44bf19fc22f5a37fc6ff17e13b862098ee08dff164c1eb826b0c0e03c421687010dfe1c1474187490eca3eb41e385ed1dea11741ba837b0a56104c5f18ee18c8e2f9a6f4c3d916ca058c1ea8be48beb05840b28b6507ba2f92285cbd1035606c40d78bcf17ce2f747d5816102ca124c5b28be517c20f742858e830d363b82285cfab096212cc38085f50a162f522facfab0bea2f5c5f0816116ca05945f283dd092602440378de917d6376c1b48bd9052a17fc7aa4de99bd23d9c0048f5c9bd310ec0ed8de89c2b0da45ee4bf59c2a0cda5d9c3cd07b22eca40dcbf51035276e33f89daa13f118c796509d894225ea84dc1ad0932051a84cc42d0aae0f5422e4c618116318284bc0550271425602e8138a077105481d4ed981d60fb476c845ca1273a8422c50919fc23f7c12f4f7f887a1f52282ce7319ee00541e0418d838614140c644fb88c23dfc27d508f8cf6230a42ec1150311214e429867b10b921ee1ec887a9a2703dc43ac053010521a620f90468f670bac3d945d588d617520aec0910642344c0ae486790ce1314267887490cf219c2648868989f033406585fc9893117c262848497e7047462748438456025404780930122027460f8bf3080205f44214bfd97fa3122796c4011e5a13ea630c26f0d1d2276630889ca11b18ac31785a4975f0f7c5d747b38f662052845c08f012609723d9cbc5107203240658bc5012602447c487b310e130061bd8e64913b227433c88a490ef21dc6004d9f8c56367a2bccbd30af22f7a844c1970399399603580e51cc9421e74183c2a10b1d1c62d4f89812602441a34eed812602447c447c58f8a3bb4686508388e2143a840c25f20ff03d40544831872220c283ec67713e1285e33b8a16a0f703f40a250798cee25da362c6c5131541de31082c8a0eb039c03b50739de23ec2579c67915e541c63528ccea0df1cf439947998ac61e626b1c0e51f62105c6b1506d885a0f020d2c1b9034937060758dc0a05b110c2d24b518cf22d4271cc11d116d18462f886108b5b01242d64dcd81e238e2186c653061923ae47584011b9a187c81648eb880223aa19cc2ab04560ce268fc2871c62) (ReplayFast.packedGroup 6 0xe0e045824305250d6667b83c08697009c131826b1f362f62179c3ef17d10bbe2ab9052804f009c5f042159dae01f2108c0ef17a1033e0ef82530475009e0138bd5019e2f340e28bdd04e62f44077821116ca0f6421680790b362fac0678bcd17a203bc0df8bcf011206a40138bd500d207145ee8273038e2f9c1088b6507b23b0c2ff80d701aa163c2fd4211819e2f34108816304290b961e68f2e842b033c5e68bd1038e2f9c2a98be50abe0f5424a815114e5084621680cf179a06fc5e780890352009c5ea806917a203bc0e28bdd04e61d0474181c717ce035c06a83cb1d8617fc1088be5092a0f1c7b3858f0bf62faa067c42d004e2f540d48bd101de033c2508be70392070c5ee8bcf1f6e09cc174838284230f2c1f88be91d9a2f7a067cbd101de10b41088bdd03822f3c6d382e517a208445ee81c917ce154c21680ef004e2f5406b827504da099c5f58bd717b2033c1e583c71d061d7c22e85ff1fc9033e5e8842d01de36cc5b280cf17ca009c5ea8f0902da2f4c5ed82e704290b9601390af17a908465e8842d01de009c5ea8273215e0862067cbd1035203bc2ab8ea5019d055637181d0819f009c5ea909b019e05520f3cfdd047d05561748bdc827b08fc208832f1e75033e0d481c5038207245e68fb70fc62f9a013c027019e2d940a781e6819f033c0138bd101ce01940e38be7038a2f740d48ee90d3604f48268bd7085e430209ec14f004d033e01380d5019e032401f804117a62f7c0ee8221043e194c17c81551f65009e09e8bcd018600840f481dd004e020c172816d09c60fc41088be90b1215e44bd402797a22f345b280e7004e2fac09e81dd17a600fc77486970d860d640d481c105de3edc0a1402796ca039c0d48431004e0d2c0018005007e1a3c5e9826b04e20d645ec82f317ad0d2e01380e703520d2c774800d1c910d2e03281a901ce009c73e8e69179e09dc0e08bdc84232f6c5f084a117ce07245ee821117a6077409e42e583ce0a3e190817283cf2f4406180d5044a087c8268ea70042079c5eb808317c20a3c5e682e502da2f9424c83c50392070c5ee8bcf06960ccc49f85390ab225021e2d04d01aa087c0f380c300422f841478bcd044a3a9c04182e502da2f9424c8bd117ce37f42a7855f12f10b965e68bd317b640240b9821109c62f745f484e1039215e484e8be6851f2f5c0e281bf038e05440b18bdd179e0d2c5f38be50666125449f4147854a2f6209ecbe105ca2fa406a821f05be053c5e6814709422f9c0e481c317ba2f3c5e88e63051e1b2c2f48703027a2f620a3c0d5043e053c5e68be905be08842c781a9028e1b346f287470d3a0f245b283df00f600241e243c981aa087c0a785e902da4042172c0d504422fa45f0821f05be163c0d48be507b6053c5e68499028e1b343a3842d078d04f63058ff2804f176c16f80c301aa087c826822503ba2f5c5e9808b04e20b9409e802716c90b9616f904d17ae09c404580d5043e00840d480c317ba0b945ed8359010605b41e58be117ca10ec24c80ef0a090e0e044868e86cb00445eb83c90b1e3f821accbe9051f0a3c1ac8beb16ca039c5ee81a901ae0354032836505be38bc5e9803f208a087c8268ee90b1e168c5eb869b1c4a2f8486087e908722f8c1c18be686cb2d940738be107be1a1c03e8be70d2e070c3618d34851f2d940738bdd035203545ec828f05be39ec39687031eca3c0419782411b9e2f5c1998be1179e1a1c0e18be6851f2d945ee826901ce3a9c5e9828f0482090c5eb81e504750d665b280e717ba06a406a836509162f3c0e18be70ce61a345ec860306b23fcc16f87011d4e1a6c7608bd28d1b2d94073848b179e070c1b28be7087a1a3416f8e2f17a61f543a4d04d01162f5a346cbdd17ce039c0d48e7b0e5a388a1acc0e71dfa0d62343c0e7094210e46d9448b86ca06a45b2808917c2164c21d868c86cb03545b280b104e209dc1358bd717ba2f640f281c503822f345e782f317a600fc73e831785be087a179ce2f06ca3f3a09ec1c917a23dfc5f3402797c2008404183cb03ca2f5c5f582710116086c0ee82870aea00c42c7843b004e0f1c09e8bcd038a122a09ecbd1035a03bc67b40278062124c0b28bcd004e12840e48be6804f2f4c5e6849917ca12845f381d5005a009c06d843f17c604f45b2816d062e2fa209ec37b00d600fc76587d70e7e04f434342ef83ca2f5c0ee8bd3005a009c179829105dd0bce0f28bd703ba2f4c016802717c212845f38ddb1daa03e2178c1e517ae07745e9802d004e09c45f5821705df376c5f384a117c1085e1328bd905223b520b2c1c502b104fe16f807300d610b407582170d2e1a6c39e8e5f027e05945e682f117aa0bbc7f08bdd0bda2f5a178c3df0b2e36b20b2c073042e1a5c39e813f07be0bcc0b28bd507f62cea10bc3d901d601f209fc42d16ca03ac2c78d3717be0f6403587bb1d960f1c0088009002a2f8c24980770d2e1a8436186cf1cbe1d9410b82f1179a12843a48be7027e10fc356875108b21174209854b20be13dc2868547179e07240c1834f17b91d463068bd906d22f747a7826f21422f52178cb6507b203ac2c787bb001201dc35087651d962f8c1ba842d078e05945f28bd11e621254770421785be1d245e682f305e22f5410b8bdc8e9339e438dc1ad17a1182621f8be68bdb))) (q (q (ReplayFast.packedGroup 6 0x9401380f10dd6036c0538bcd036602240bd8067052203ec019801f0d5e1b441ab82df06ce0cbc1618183023213dc3434357846a2f640788356827b08d45ec813d17aa029c5e682e90da508d611a8beb027a2f540538bcd036602245f0829101f600ac013827f04221bac7cd8b650de210b45ed85f50d1d1bae11a8beb014e2f340d9808917c2019c14884290882110c35b8be317ce1d1c1bd84a1216a0f02369c0f1217e0d5a365c0f1046a2fac09e8bd5014e2f345f0828b17ba0ba42168356846b08445f082350bf73d745ec4235814e2f3409e8bd50bf608d22fac2e91c2908d62fa8be0827b00c411a813d01e20ef45ec413d82f608d43658031027a0d5a365cbe1014e00940158031004e10a421d843917d62f9c144822701b60b0408c84790d0f11d44e9460b85be1a3a2fac43b06af029c5e6808903660cce07d82910d1d08d65f0842d014e05ec1998289042216845e681b301122f84033829101f600cc00f8025005600c401380bd1bca08d478a8d0b17ce124c221854908f22c5410f4333994a42342d2862d02310c06078807c84f3152c2a3423d91361f7211ac031062d04f616f8222814f2f84053823517d609fc5ec828917aa043c5e7828b17ba0a145eb833301e204f4148823d1c7a0b8c5ed816116ca17d403e86970d3e1c9c3818356847b029c11a8beb05122f54034810f179e0a2c5ee828517ae0ccc13f8bd901e204f406c8089052203ec01986eb0dda1b443ea8740846b029c11e8bd904f62f54034813d021e2f3c0448291046a1b4c10886ae846b043c5e780a7047a2f6413e8bdd04f22f5c199827b17aa076c09e80d9052203ec01986f50da208d40c185cd0f8908f65f0810f179e04f4044823d16ca019421d8dcc847b029c11e8bd5050e0a34783423d886201a4078813d021e2f3c04482910d6a1c0c11e8bdd17a2181c7f9423d81e208f45f4413d821e4292053cbd10d0e2fac218810f179e06ac365860b17c600ac0128027014e036c06e830117aa01a4044829101f600cc01880bd0daa343c09e8bd68d971a1c5f583010e022f52305cbe10d0e2fac1808bd50b36182a343c0a70d0e2f740198b170b1e2f84305875117c5182e0158025004e029c06d80dd06022f540878bcf052210cc8518de9002d107e33c8532836f0da45ec40a797c20c045ea8211083e2f5c214868717ba01a40878bcf01120a4407d8027014e2fac221844117ce2f8c0db80bd0d6a1b5471f8d0d1dde38f2053c1db0852043c5e78291014e166c3798d0f0e8e06dc3658be706f610fc5f1441f821e2f3c851842906022f54034810f179e022414880bd0e821b54741860b17d61cb45f0859b0d960ddc5ef80fb006600c411f832f030613dc20f840e8d9710a4365472d821e2f3c044829108520c045ea8069017a1b543058beb0e823a0c5f18be10b360dec365cde90785182e07d8031088611045f38be30c163432343c10f179e044407d8031069a1b2c39686d50d0e110c22087a917cd1a1e39686d50422043c5e7834d06022f5408880310f5a163c5f08687036a0a4407d80330666343c3eac18308661f1627b841117c51eb62fe86ca8f532f8c68683330d0d1d46208851508151cb6108810f179e06d41808bd500d2022414890bf01791b2e10886ca8d0f1a1c5eb46cb97d60c045ea86cb0e0316545f446d388762f82365c10f179e06d41a6830117aa044414880310d0e2f5c2188d0e8d0f0d1411f430182960c02305c32f047d15e60188220860300c410f42918c16098c018821f0c160a445f5827117ae401413b835b17b905262bc81488523182c13180fb00620a44221844117c22f9c5f18687044e0b7c85a8301179a128478a85799bce3ec2180c0310c16098c3438227021e044c18082fb17ba392c2bc468785222f842208be306f6110c5f3860b017603ec019801f004a00ac2c78be907ae0f0c39f86d10d0e0cbc1618d0d0d1a045c5e746878522163c2208be308862f9c5f0860b04c603ec0188027047e2f5c1378bdd06ce3b7c16f8f6917990a4630580bb0162098c019801f004a00ac018802701b61a1c11f8bd704ca09bc5ec8bdd1f362d94110858f0b420a445f48be117a638bc16f8b1505f6271408b8bcd001239f45e746878056098c012860b0066007c01882c30d0e0884346c5a118051a1e019832f04c603ec013811308f2045c23a8bcd08222f3c5f185fd0b1e2f843e2854917cd182e1318025005600c40138bd504ea099c1368beb17b22f5c305823b053217e2305cbd504da2f5c1318031047e09d45f5844117c62f841bd844317ce09b45eb827317ba02ec07d832f067e2f3c68686d31d0642d4858460383623b0a2fdc2e705d2432a2bcc26f17ad122e0dc869b00ce08448608bd70d2e1cf409d800d002a1ab4139826917aa2f642bc8b6509163f822bcc1e50bd24132179c1b900ce08442ac82f30d2e1a6c39e86c31cf200545f0842d0f7643042c78bf085e7084417980768ab306e40048005007e39e45e986cd1fbe1d1c245c58f0f762f821edc43104ee1d021e8cbe107a2164c5f443d197c20ddc21683cb07863a0c3af83d10f950f265ef8be106ee10b4035809507960844013843f07922fac5e883f700da03dc7cd8edb1dc609f45ea8bd717ba166c0d7908721810f2621f802704fe3e6c1fb43c58e8a2fa2119c2710465) (ReplayFast.packedGroup 6 0x16845f480f717b218345f083d7085a163c5e8802704862f3414887450ebe1d8c7418703078e3fcc2498af517b9090e00b8bd517d203dc5ec860d17c20f5c21680dd0042163c0358bd100da003c0d682430e8a1d7c3b1875b1d061c0c1e18219078e3fcc008837b17be2f743568be300a60bc44ec4243804201fc5f5801717aa168407b8bd901ba031c2c78be117d22f44013854b0aa62f9c121826504d22f5c5ee904d1a9a0bd452b8546848706b41eb842d00d6090c39e86ad00220f0a121c60d07ae1e9433f85ca802f2f845f483d7085a03dc5ec80dd0042163c5e88267002e0d4a010cbe117d22f440108bd50b2e090c06e80f717b20d4c133842d07ae005e1488b77002d090e5f08be900422f542cb807f17d61ecc5e8806d004e090c1458bd904fe0ccc06d8be3085a0f5c221837b17ce0f0c6ea87ca85172f543d9806d004e0a2c10580da85172fa45f0859700fe2fac5e8828505162f5c5ee89071bd63fca121cbe117d200845ea8597028e18345ec414797c201fc5f58be90f662f44036802704fe0ccc06d8be3042210b41eb844306f62f9c1e181b10aa6345c3a1402180fe2fac5f487b317a201b40138289208a3f845568fd920ce2f5c0108bd30486036c04183cb215a0d2c2ff860d028d0d2e5e8807f17d6110c5f38553042210a485c845c8487022c5f0806b17d2037407b8bd904ca090c21688a880ff2fa403f859317c10cc6135874080ff2f845f483d700fe254c1988be517c22fa437f8bd907ae18041088bd107e22f7c10c83d11d062f9c3af83c906ad0cc603f880f17c22fa41eb8601042210ec03587b317a242643af87651d060f0c1e3837b0926125424c8be317ce2f34198843f06961ada03fcbe117d21bfc5ec80f707ae1804108843b0bb61ecc5e880270b523b6c03f836517be0fc45f290990ebe3a0c1e183c706f612543048be286cb2f842ed85a900fe2fa43d980270dfe2f6407b8edb07ae18041088bd104320f447418be70ebe10fc1abd03b17c501fe5f486ff17b203dc03f808286a7099c21683d70b2e1d143af8e830dda3c8211ac42d035a0f5424c82350022141211ac3d504690cce220827f1f350cc65e88027036206ac5f38bcf087e0d4c286854085232f442ab90b2846b06b424c8358843310b41e68ec6841b2f44216844317ce42d42a983c484172f845ea8267042210a47ae8beb08862f9c85a90a9215e005a0eccbeb08822f8c2218be7216a0dec04681d500d60844214800f004e08340ee81e517a62f5c132824321520e0c35a87410462183437b8e8303b20f041e185cf2156127c24d84a10b3a2f341988704837706ec0de8f0e83af009c76d81839bde3f7c5e9803f17a2019406e90671dd21a6c7f090bf17ae430476a8f0e82f72f340dc8ed2827b06bc0e840a780da2e82012c27b17c208841bb858f17d2084421689c4801f2f842168bd1027a003c5f5817b042200940538bcd052203ec62e400f801e2f9c09e8211004a2f840538bcd052203ec0158027030e2f645e881ad1b662d947cd843f17c60234739413d804a060c5ea8be1014e2f341488211027a2fac2cd821917ba09f42fd413d804a060c5ea80a7179a0a4407d828b050a2f745eb81b905d23bca012c211014e2f3438d8be1046a2f74012827d05162f647ae8bea804b124c012818317aa08d45ee8be1215e060c5ea813d179e029c5e68067052200c4687820b17ae075c19f8fa917a63f3c1208e3b17b108d60538bcd0926060c5ea82e9046a029c5e6829101f61a3c012c00f17ce04f45e780250056009c0468be3087e14344e980da846b003c5f3813d179e009c06c8235011a2f8c18bc50d0a9108d605383331799060e5e88183001e2f9c1408bd705122fac045829104f62f6407880a7179a019c1438bdd03721adc3a782350d5a1b7c06c80fb004e39cc0dc84931d92150211ac13d179e2f8427b850d0f8e2f8a0c1c13d179e045c08a80a7179a0a4407d80310422060c11a8beb0d1a05ec11382df0e363a2211ac18317c2029c5e680fb006208d45b283d90af2163c1e387431bca37b410f4183842204f45e78117022a029c5e6829101f600c40c18b6517a206b411a8beb0d1a05ec3058226846b2f840538031043e2fa42f486ff17b1060e0538bcd0926084414880fb0062060c38d86b083072f841ec800f17ce04f45e78033004e02340018be300ee10fc28684090d42150420987650a96115a007c031001e2f540c18287062e003c5ea8183014e2f340dd8be1094204f45e7829101f60844744808b17ae0cfc802418397ba2f8407d80a7179a060c78a86cd0e8e39d40078bd503761284033829104223a2486083648307003c5ea82df014e2f340dd8527027a2f3c08b80310446087c5ba872e801f029c5e6800f05d2060c5ee400f97c208d45f5859b014e2f340dd84a1052203ec108800f1d11060e0c18bd9014e2f3417390c4846b060c5ec80a7179a06ec5f084a1052203ec13f82111ce605ee09e8bcf006600c4045808d17ae05ec5f14183814e2f340dd8be109420a4407d80f117a2061c5f58e730062022c5eb81831895061e7ae8be0830704f45e78be1014e2f3407d832f067e2f741748f150e523d920bdc441047e061c208413d97c2029c5e68291011208d45ec80f1027a2f9c21c8af6827b2f84216813d17ba00ac11a8bd90d96)) (q (ReplayFast.packedGroup 6 0x2d6c5b185dd16c117ee21d859b1cd517d618e90330262387a2f4c3a50b09173e3d08d4a8b970aac166428b860e0c24143828a86530ca42d7c2d70c5619a2068c40101a217422cec351137d05d60a98e2902ea2acc593457d96323ffa2bdc42d08b115e602383950e7602822acc1f30f2e1c242a0d0770af9142e05b85a689f7110c2fc44f9935a127e33b89ae893719f4245c679136110d632c8e0c883b110c58b4411885a36ca1efc1ad03990f4628b851d1a990f2631782c1057e1eba1e2c2ab144d0e161d2858c87070e0c4b0895d07060e2c4a84383974e25721b2c11d09f10d5e19382d686a70c9c0b840b389aa1de43bd873d0dc60f0405c80b303990d2e78b8e451e210ce621a8fba866b0e446fa43318a6e157a179c3271da10bc63638b1706850ba615a8add13fd0b8e084818a852b0154054422984523e8c52c429189c612e2142c04701c2065c7dc818084e300c400f820484cf13cc445423d95960b6a113c3910af5085e7b78ffe8427054c26f820d04363ffc10984730971084e18e821102eb016c0288174842300dc0918e40841b0ad418e8a7484170ad42b68a87197d0796329830683b7047427d41d983863e020ebcbb307ca2eea0ddc2ab03e60ce41158eaf03320b320dbc11d1fe212220c1c3a7092218b42c2417b8d7a048209fc22b066903e633b8994818307242a340b78c5e189c18240b588420e1203fc0ed066101e60e081a6807303bc7a140279c5e07747ef9049188a017c6288200804b01644ec402181ce3baa00bc42112dd003e00782df016a2f5403f8bcd027e008403c8e2f17a6085c850400f802e008407c80b517aa04fc03f8bcd0042030405f801716ca003c0c180b717ba009c5eb821704e22f4c5f58e2f03ba168c17a8024804f02dc5ee80b517aa01fc5e6801716ca008406e800f004e07940bd8bcf1cfa00e401f8bd31cce094c7e240b7804202d45ea807f179a005c5b2813f017602dc06e85591dd21a5c24587b8816b04fc007802704e609b45ee8bd7016a2f3c0bdc33f1fa2145c71340b580fe2f340bd8bdb0042005c5b280dd1e46379434e80b482f704fc1398bdd04ce06da09fd0bf027d00960bd802517bd051e15b82da827f01fc5e6871b027e051c5ea81d700fe2f3401080dd002e2d940328e69000a00fc3478bd305be06ea0ebc00f004e022c046808917ae2f8c5e7833f0a12389a0a3c07f179a008406e814717b2075c34e869f0dca1c0c5e88295035a3bfa0ebc02101ba005c5b28ee903b2000c0eb41d980fe1c6c5e641d7828e2f6403f8bcd0042037400b8b6500ca1ab43a08e69154a1a5c376800700fa084c1df8be0828f04fc03f8bcd0042037400b8b6517a206b4863413f8042037400b8b6500fe2f345ee81b9027e2fec5ea413f827e005c5b28147007e2f4c0ddc1dd0042061e062821e828f01fc5e68bdd0372005c5b2806500420374734813f00fe2f345ee814717aa0ba43fe41478e9204fe5ee813f17aa005c010814701f105ee0ee8fb2828f005c5b2807f179a0b7c179413f80fe2f345ee81b90042037400b8bfb16c901fe03f814717a901fe5f0813f0e7a01fc249801716ca0f6421690af078d051e09f873d004201e403f8493002e2d940c1858f17c242fc7de413f8d2e008406e801716ca02d65f083d900f901fe03c8be1001e009c0ac90bf05be008406e801716ca0f6403f8bdd05f62f5403e86971cbe42bc6d6407f97c2003c0138159217e0b7c03f8bd5215e008406e801716ca09cc5e881af07b208f203fc02117a206bc5f0801716ca0f64007802702b20b7c06e80650306163c7788be31e1a1cac34b869b17d61c9c05a83da80f32f6400b8021051a03e2010cbe100fe00845ea8267002e2d9407880270b5e082c1ec842d17d601e45eb8093050a036c0378bcd0e361f840a3407980422f5400b8b6500fe099c21680f107b201e42c785af17d6082c09f8b1717b9051e0328ebe827f00845ea81db011610b400b8b6507b201fc13380f100ca3afc216801716ca0f6403f802117aa099c0788e4703722f3403f802117aa099c07882df05c604fa010c02105122fac0c3807e804301c403f80f1002e2d94032802717d21ecc30683ef01b610a40108be10dfe2fac0ec84430882089c5f38be305be06ec0468147179a0bec3e48bdc828f12840a48fb1000a1d1c350807a80432fa45f0858f002e2d941f7807f01e21bfc5f58441004101fe5ec807f17d104fe2858bda80f70f6403d407f802e2d943d9807f0b1e075c03f859717c101fe03f880d00fe051c32980711b3e01bc1848be1002e04fc5b2414780fe01c45ea806f179a051c3fd8bda828f01fc1b4801716ca01c45ea806f04222f74139817a80ff01fc0a385a9028e01fc3d980271db62f84846801716ca0f7c3d9800f041a2f4c71781dd0ca63ecc5ef821900821d1c350807a828f1ecc00b8b65028e075e5ea81d71fbe2f4c1068be085173894110420d802e10745b2414780fe2fac00b8b6504ea08445f0843b07be01e203fc7b3002e2d94013827f00fe036a010cbe31d961d1c350802080ff11045f18be11d961d1c35083ef0422008685380178042163c00b807f028e2f6203fc0170042163c5f0807f17d62fa43d9806d004e10b41eb860d05160a2406d8441041a2f8c3af824386f6421a00bc02100fe2fac00b8bd50b46) (ReplayFast.packedGroup 6 0x4ec8268e2f1c62371467e858f00ce10b40a28d0309320f1c74181a518c631940a48c6a834b069467a4145885a1b3473a874703ca12641e3413b85be02141f883cb03ba0144036813b077a3f841108b1b155a032c06c8e41073a0e94620840b01f605146db8d6b1aaa364421880f1037231820a2c223028a39e424c81b91b2d088e21680670d9a39d43a381e509323ec46ac8d6f029236520f2c0671ae6356c6cb814981e217b209dc01707e20f2c2c7813b085a05243668747078e126468141498162168416f808507e201440ee806d1cc639040a4907b093202ec66d41498176313209dc01719f902ee1ce80911882045c58a401787960fc400b813b010a0a3a058c08513fd005e07781ad00ce07748268e2f043e38c46e280c504c60a242c7887b016236bc6ad8d971b8610b4045860707b60a4c7418241048a1bb400b8c36816303bc0d680670aae08d46aa8db7011610c47298ba8810b021408480fb006600ac52b8281035a2a1c16f83f103ba01440368e791cea1b8c0588daf19b2155c78b86cb032630c434980f3052a12ec1d28206816303ec0d680ef02120b0402881dd085a04347f08d3d0445021603681dd1ffa2a1c028868d03ca289c0a480b1011e02140488281150e0b7c52b83f101de0bbc3478241073102c60658fd90b1e023c0488281150e0b7c52b83f1079602c405d871b0b920904177471b8dda1d0c6f2909b1cc6336a376c3c70dae12646dd45c981620e666188da919b2105c0cb8ead01490bbe0658fd901220a0454382df14ae0fc438d8d7d054a409409685ff05de17242ab8cd9020a414a177c08f012230dc6dd8cdb082e065c3f6414980da01440ee8a8703ca289c0658fd9010a024c04881671ffa295c14081ad02760b7c1f883cb07320ad47768307069a422c38d90250dda03bc34782ef04ca35cc6b78ccd093204140a442ef85de3512376c08f1bfe30c46d48417103d0bbe0768ccb1ab60414177468f835a10b411a868f020a336a1ccd08b04010796543805104ce059c03681dd1ffa295c14081ad00ce0b7c1f8862b0ca60bf40f28fe104422ab406580d504c6185462080371d0a081c1cc824113de04b45b98f930de221ec51b8a6b085a08d43d286ec946f36dc6aa8da91faa336243dca731ad51a3602881dd00da02fc0628ab1144d0a065438a5707e20f2c140815b0d1a06bc1a681dd00da329c43d8c93085a03bc7ef81670b1e194c63a8a371ffa074465582430dc51a3602881dd00da056c6538c9f10f6324c2168b1b05fa0bd479a858f17de04347fe8fb31956024436b8c770e861b94365410d821a048c75c820685032a1c52b83cb00a2077403680ed0502056c6538c9f085a01ac58d82fd05ea163c5528109021a31dc75c868d011206ac7428cb3048209ac7374aa580d603b47fe8fb31956024404986d718ee322c74181ab0f910a060ad8ca702ce295c13481af01da2a1c1f8805103ba01b4035842d05022a94558c6531fb12a960d7834d01da21ec63a8a37144e07440428e550dbd0a06140815b191621ec0458e50950f38bc718816706e129ce11a8d7294d708d46cb4a5782ce295c7178e3106e1295e1f88d0319fa056c63f849902ce10b402881dd00da295c1de8b1b06e1295e16f83cb0b1e194c1e387431bca342c0a28cc301f60244513cfb318820b4c10349ff99d227ee0ee80511c8107967ef815b03c927be0ee805100da3e247f184c70686081c019856f057a1ea40c349c59a0e33f42cd8ce0884b10947b6446f88de2cfc58684c115dd26fe1df887692f72ac45e441b3836632040d58c78836706cc0d68cc480e301c401b8221043e11e475c496188822ab474e84790d192576220840a920f03c41f18e4c9153024c794489b83820cf442e487b8aae32b241ec54d14d5061e0c38082905f01b4027906a901b289449547fd93fa13144fd47fb907a35023f4c9110cf224323f1c67916211f860e2836c8fbb069c28b81908fab18cc16c810d1f651f2604582650e8118262f386088f8f022c0438c1c8f8b1c9c7728fb0844f0e44464822681a3118c0be80d08f73110474e47ad89c6054c0b987ad006211d4085829116411ebe47784d111c91eb60a98173207a013c09c47a987721eba3d2c5b715551e3e4f788db023a29423bccdf721291d8e06f8f188e9f18343008ce6851718bc14542738c5e0b043d7426f84e609bc68e4749936219ec4c942cd8e260b320f3c62b0c62079a39dc11102c904ce33f8677160504960928133006d1b2e0d586ca85231944148472f8356302211ac0ef04691cb607790988e570f5c43d472988623bd2393c4331ff11b2620a86c8875313a41d44267864a099a172c42d05c91c6e0288e84866702541994705853e096a380c03b19791bfe26c90648def12547c646f3832a3eba378c08720a906460df81908ccb01b433246ed81da386a375c51117fd1b4e2e0903483b314340ec46d180b63872365c0e121111b1e2108f8f0a422dca111c22304420b7c131868e8c5314346ef45fb84ea17ea283c6291b390a1e2f7850683af075c1ea8bb283af075c1f083ed1761075e0eb8d9a844b0a1c11246b784423f7c59a46b58546185a1d4c13307521242358c6b1202d17ae3c785ea8d6320bc3b646878c1e19a6221870a8c17047424445e78c162d5c2f38b5c8c17177c2f08b528c13))))) (q (q (q (ReplayFast.packedGroup 6 0x40cc1cd814485db0ae47cc418389d2060a0eec57103ba161a149c2ab0e123a4c3e181ef0ac2161a147cd8b1b0210e4147402196e22f0c6d48d01004232aa147cd8119da32640108baa8513013c04142818cee28fa139c6c5124508d628d8b72834b054c0b941878a22146423d416d8dfa092a0a0c1411412320c4cc4141935a31b44ac41178abe3832058c1a70052389a038c051002e0774784818700e20b546284071802e01440ee8187178a01c2042c60b023a0b32038c06d00a2077400b8187010602fc0628fd901621684784820700e2069432980851e920bb417a8370810b0504036805103ba005c0c38083017e03147ec80b10b42081c03881a50ca60a040428c89073e2acc01b882f162a08d4291811704e605b45fe88ae84e705cc0dcc51b09e9050600b8f0906e601b402881dd002e061c04180bf018a3f6405885a11e12081c03881a50ca60a041008241010a0b7c64481671cce0bb40b68fb30c663d2408b8523068a2ff459e8141117e170c4604141995a340c61b814118e106961d08afe810b005c0288083016203147ec85a103ba061c32980bf00da12fc139820700e20a040dc81a5010a043458a82ed0582323c3358173051242520d2c06d00a2077400b8187010602fc25f80c51fb2194c05885a104e601c414081b9040e0a3c1c08633105e11b40b9832503490a3e25f82ed15660b043358173191e352c144c51d03090a0617c8153021a1bba139c4bf0ca602fc03682b5063a043411a86330cd609ca058c1dd00a2005c0c38083018a3f6405f806d016109e636f8ba884e711b40d2c18513a6157a008c50500220d6200bc017034a0fca133cceb184a065c66841a582d206920dcc655097232d43188234834b07740d2801703ba06e41938070814710ac20b84571d42028a121c08b010e023460f423591262b4a0f2c679169906e600b81dd00e20b6415a821f051242320d4c1250921069658d8dc5077a402a0a4c6770cfa2b020a2c46d205d0436319808588f2021205dc29108e640a2042c477006d01c602882070ada413a013c0430336358a00bc1dd00da005c3d980271b8a099c55683bd0c2a16dc62085830442036406a8a8b04ce18540388e0c804f01b402881dd010a1ecc05d839d1566310401383f1028a04340b9414586420212089c4c5099e25e205dc06d00a21ecc04280b10b42194c0ee82071c820b4c18e87d48163194c0ee8ce90b4a081c2b985f4810b02147178e3103ba0144103832706e1021601383f103ba01b456487e7043e0a2413180d901aa38c4717904d0b1e005c1e581a5010a02ec30080b08177044c6cc8caf1aba36c46de8d750372019c04586d701e21a12042c1a502262ccc1d383a50aee18541f887e70b1e0f2c042814503522dcc0f2854b017608d46b88d650292308a11ac60d046902ee2a58b730c0202ec11ac7450ebe1e4c32e85c48177152c05d8c7a83cb044c30a854708de18343008d71191a40dc6b6808d180106a628e874f08dd051630a87e70b1e051428b85490a3a11bc0d4860d0c0215346bb41a981f22c020a2c1130c2a2dcc0a2860d0c0235c46b29037029335b464a808d06f606e47324145961e19dc586408596660e9c30a83f10fce0214038846e822710b4218842b1b5502ee033849919e2338c3e383ba816302c46828cff19e6339467d8c7d0862023436b80f100d642f2058c0b1086202ec6548c9d1946023436b806b210902ee21880ef00ce06b405d8d691b4a354c7ed85cd0bd502ee0d6806701de02ec6b08d931a9e090c3e440bb80ce02ec0f28d56817706b403380ef011643043018c5b1d061d9436b845d04f236e2058c0ef1b3232bc6ae8db11b7a06bc033808b085a1a1436b40858c1a180464a82351ad9009e3d981dd00a201b469d815b02c2009c717837080e33d4c2888548804f39040a58c40802f021402881dd01620a247538e4101620a2475381dd155a16842c785a3028a05241e583f1010a005c013842d00a201b41ce83a50226024c1398c41151601c405d86ef187a32ac6498c770dae03c439f86a503522fbc12b8ca08353010c0cc8fbe822707740588aad0b1e05140a483cb07e2021400b8027085a044c048808f035230f46558c93191631dc5f786d701e2010c12281990fca1cfa0d4c28920b23a9a089c39d01620a2475381dd155a16840a2814907960fc40428017004e01440368273188206a40898b14835331041ce8aad0b42163c144842d00d60f2c6558c9319162a2c03880bb011a1b5c078826518ee3a0c3a081a91962088e2218548816305140a48017010a0fc402881dd00da185411180b11fc208840658e4104ce160c1d38c411516052c6568cab192632cc64585cd0c0e2d7458384c515d1088e0a2814907960fc40428017004e38c41b88dc50b1e077410f82631c6210b4035816118fe32ac64f81e5811a421436b4149810a0774028837d02920794826821f01b20694742840b084209720d2c37d034907961be808503ba0144058822101b239040d2c3a5081505261be805100da07744ec809505123a9c5598961074a27ea0a2c0851c5e0c848048d3b06d9009e6d78c6f194e34ec67e8d9101de155c0d781d10dc21b9c3528765028a009c12c8241108e30c20a2ccfd01de41640ee8e2f043e35ac1448db7027710c4303845c802f02141f883cb002e) (q (ReplayFast.packedGroup 6 0x17c4717868f08720c9c1b681c91ea517c61b2832703ba051416b44e98cee27aa1b2c1b709d23b3c6228cbf070e07bc1b245c58ca23fb21b2c6770cbe1974461892b06ca25da274c4e91c690e8e1d183f289d317143d386770cfe197c32e8203125626740f981b70be213a428c83fd12be1e1445b45f1836e0aa46d081f30e1e1dbc3a98963117a17c44b847538ea60e1c3d484ef07e51ea64b6895f116e04744dc47a783ba1caa3c2c09d181917c61c8860a8b8b19dc33f851b132916ee08e87fe836f06dc2dd45c1880230d223bc67714850b165d783d707c62ec20dbca0f0a32127c80f85c1197e311402f86590f66006c2b681b7058a183c2f785f11eea11dc7f141b783ba17040db865900361e142e285ed0a36144433b8a7b13862a5c4728a4914fe170c5334611929e256a0dbc1b720f1169e32c9000836f170465f81ef0cb2006c0ee84d10f0a06dc8348677130224ec461892b05520b320dbc5c1036e1e1465f8c4500be196400d856d0dde0b140fc82b711fa18442d3851b1bee062c390c0d506be28a2308c7850b8232fc32c86ef0a22169a162c7a11d6e0b147148df306861c841af8b9c843f0aac16641b789a2170465f81ef188a0e1c0ee81b703f2087c7f6862b0c2e0a3419382d9023612243b686fb0cee24644d5824b1289169e27a87b6843f38bc308821e836f07742e08659003631141c38cbf0e5615b471485a7036d1e9633b867f14751e4e15580848f0b17043288cbf188a017c0ee8a0f028a1d3e28d8f48836f1d1c18881b68e8f24ac33d89228e5719dc49d43a99aa204741d4870e88ef0c9c1af847682d705ac1b64723873e1612264cfe109911b363888ffa8b67196480d455185f605ba0eec1dd093f19f424f44db81860a92264c22104f6096a089c1130991005e00b8588836f19dc0db42e989b60fea0eec1dd0b660ba410b8c511ffe07e409185508cd7092c37d876c86ff26244d58969134a260446189450ace03420eec5b3141e0ba40ee870b01ae0c8433541b7925625dc46181b712890ba65078519203e16cc50785bb0f66311465f805f0d9a00cc1bf82e91c511b362b685a78a361c822a8c7b3079311bc1508584861b08845568550829f0c841b1814f0605087632985f1043a169a143c0711fd9077662283ab050e32fc3d983c90d6a407c366820106c6053c0ee830c8e431614795858684bb410c12e471ba00e08ea183c62f060d131e3d982a1098e1612183c627060d1bbe7848616860f0c2418381dd163504962b881248b7719dc2dd895a8ddb159c79643fd987e32841fe43f980e20fe236bc03500460812335c6d71ea6110c30745b38cd616cc369c677133916ce33b85b313490e6e369839b0da62542335c66b06421bb41b186d70bde183a376c32106d91b5e3d984768da30ad418d8fff20920c12366c7b30872184406d46c59206277c04e8aba8d63030c59b45c18cee170200bc01707ed13264b584c912d917064ad85c113391a3e2f785a88d1b17bc7a046858392036a335c3c70b7a127a30ac44304fe036a15ec2bd06b6408c82545f593a63d4a285c65304fa09fc2854505858234421e3c67d1d610b3622f811d059a121218ec2b518a20c741e382d688e711cc282449186ba12422f5c5eb153a28742fa8a13148e2a74544851911c629bc30a851114f91856157864302fa118474687210f4e159454a45f58bd62a7428e8a128bdb19dc75445eb8cee256a2e4c67b1505171633b8a1e8b870abc2d2c22b0802118c0be872309fd0b464ab867d12b10a0e1688282828f062c1718271028d02b607a80ac80c7018c454410d80c604320d4c063035102ee03180ba8b47018c368412580c604922d0c0630f5105d603181748793018c1e4421380c6084a105c063041508f6031823c8423018c108455580c61ed2282c06310650ba603182e8804b018c01244c780c63eca25dc0631ff9129e0318b148543018c150449180c6131a093c063024d0d76031835c88f3018c565447780c627ca161c06305850eb603183ac88df018c620429980c60a62236c0631bb510e60318e0087b7018c6ee43c780c612ea1dec0631ba10eee0318dd281b7018c06d403780c600da1d4c76f18910e861158f1282db2fdc0b6879e873716cc4a9439994de1e145444359843628121a2c377072909460fd8ace80c709440318f6b094d01b61c785630d61018e031830f00da09464088677102d01be04e825080db13c464b406380da0d1433f880906b201b41a2867700c62162036cf6b065a0e64037806d09e605da1ccc32d00de01b41cc84f102ed0e660318809100a20021a2c34510ae13bc7a34345868a215a1acc4ef068b01b41fd42f983620732177c6330682418a176c959133616d44d14135864e04d47c380a709d2308470f8f9909b21cec1b982bb9e1205ba0a2c62f0c5618c42d58c0f2119029e09a83271c3e384c0538839026a3e1c7cc86310922017c28f83271c26148415d85130a320bbc315889f05da051401b83a105f20d1421a428380be3d320f3c28303cd0d1602f8ed104090be615d818f05f2264a192c0d906cd0be64b3844b11c629f40be855b0aaa3302177c51905dd0bd6548872b177d0bbe09a82ef064e384c70f88391f3218ac44f863105da19fc4228145148e147c2258a4a85df0c9c7098f990c56227c80641458752) (ReplayFast.packedGroup 6 0x3d7c18a87850e2a1c5c38c81b30d861b8c34e81d1054e1d8c605406f851e04fc18780cf04a20dcc610827d054a02fc41485bf02460eb408d828d044e1f0c25f89ad12ea25fc03788c0849b0a3c706422784a209ec1528f5519d1033e1478141027e0c3c1638829049a150c1b98c211fbe09f42df80cf0236089c31f82df0c1211246af8ec51a85089e14782268baf0b141684227897e146c1d782c5153229bc5478a89044e29922a1c13f061e0dcc09f830f051e20a40c284f5058e3f7c2a182df0fca094c2eb424d827e0c3c1268372847b08f44cd424d851e050409f824d0a8618fc28d83af0bbd150e1878542849b050418782c705be085c15a827b0ca60c540678f250e323e8c34e85dd184217cc0bb824d1dbe16a22f9c2b5042e194c79285df83de12fc28d8511058a29bc5448a7d197629922eec18509ea368c6e08bc68a8713d419444bb85ba013c1cdce2b01050ca60bb87e120390a3e09f830f0652199c31582d705b2016c44184490cda0abc091816b06e639c413e828f0c220b1422980cf07360f5c5e086011db9114e2ee84ba851f09f402d8449058e18442a18df1054a114c1478cb70bbb0df40fc83b48a870b1c0fd825308a60ed41be828e88a7150c229432990520ca2086c10d05c517365cb83cd173116fe16c821302dd16be1f283d91a650bd607381d0858b0b1417a42ed86321c6434e85f30ec60bb22a1c69d0e320c6226dc05d00be0b72229c76307ca0fbc6174329865205a416e428f87de0f64147439b97862e7c2e68bca85db0f6460342a796f22e347918b82851f36dc6d485cd1aa9092e56a824a84cf20cc7fa424b97560f646c0423d871e2324629413f84ce0abc12582d118420c9c1b9824d055e04fc14782a715e6130c58888f50bbe136c098851b20fe2a9c614823d013a273a153c32706e63084157813f051e09341468d890a36177c57989111622136c08d823d00dd0a3e80d82a709861f8a09fcc21064e0dcc12682af121a2c345778b6309b6117c261864102360bb4242876d0ece1e6c37d871f051e04fc5a6424d9972157a125c267055e0b44133824b097e0abc1539051097e0abc610832706e60a3426d811b0a362bcc11e87e300df117c242876d0df609346f181ef0cf22b0c03789e4849b12143b686fb0cf22b0c4f28ad9013a0932153d01b054e1e745a842a788be1f8a125c4bf055e30841a6832706e62a644868b0d15de136c22f811b090a1db43b3879b0df61f6c38f8b630c82114c1478b4d027e176c33a852d0a222c8a09fc32706e62d8c146823d13c604fc7ff8f5f03de092c52f413f93c60c9c520813f14be378c1cd85a8847b0c9c7c581fb047a0a742128f5b1bc60982147c38f051e3f1c15381ef06ad114e5868a990c1211245ab83bf1b050abe19383730c9e13c42d78f090c7d099e1338e0c851f1594572426784ce0c9c3364267978a0c9c4418267051e23ec33c88fe851f27542248267064e0abc70c82b71bc605a40af837319aa39c4748828f0a8633bc5d68c9b185206b473642af897e0c9c22982af0a86363422888dd0a5623922a1c5dd0d210abe47982af0a56243a133c3271106112413386f9064e199c315835705b205a40af837319de2eb464d8e7101ce06b461481d100763a2a133c32704ce386415b8de302d2057c0b5837319aa3a44340828f905e112414785430b7d0a3e56a8d3884cf21144ea845308920c9c3d386670c560d5c16c816902be0dcc738828f04ce2b545468a9e908b114c193832b0c560d5c16c816902be05ac1b987a71ce20a3c1338ad5153614ac53b48339b6a2e3a417c67b1535036606c8e8688a72754192c1c9064a0302157c8d111c223cc48288d711da0abc229481f811e0254213481b9b0634c42cb8d8e85db1824176463f864e1f0c61044db82e20b743d38e711035029e26d84eb014d136e7b583270cda199c278862b05b205a40af816b06e609f4238853509b6094415286b10b7f2b541474535952e19ec54044db864e19b427888831ed601b603685bf0b722d12036c68115fa2b5c598806d165511c659c867b16bd0e7e1b9836d1f4209f426d42278b62158c11342db8a6a11c431f423d847a2fb40fd8f8b05ae04c41cf423d83f60b6c11e862f15b508f60fd8bed05b608f431790128f0b3d443c24817939a13144e8481195c2131458248019ea614444e945d583de30ea1cfc39f08f10eb639183bd07590b26164861d0cc5142e2b685d4873738c48268fe285db11246c4427b84f6142a09dc39b05d903c6078813a8e7703bc400441181ce10421d6c723075915d61408b2c86b315d41ac47238ade1c8a0f3c33b03cd084e17b873a8423194410942078422081a404c0651e3506d60da86888d6f09ec35b480581da395201cc1b1007120062168f30826f0ad47f54127824e04da3ffc6590cee406c2628b0e8fdb19dc3f3c7e714f6131453847e78996134456647e59ab6361c7628d3e8f531ea424f47d583923e823e3c2591f491f0e0bb87c302c9076e20081da8f8705e408381768f6b0e9c2c647059c22312457c425d84ba1c123d4d01f036d1a3e15190c8836f06dc3478a0f0d0f1a1c7a947a7913607043c2cf9305b11d4e3f0836d039212f2347c3650cbf1474507413785ae0b7409b84788be307240e284b686cb185c0db86770cfe26541b281dd0f66))) (q (q (ReplayFast.packedGroup 6 0x84036887f00de06dc0fd8253052e14440dc81710bd6137c3db41b985a601b4193836d0042137c0bb81511e3a21c20dbc32706e601b41938021036e137c0bc41b780de0ca4036832700420b4c02d8c2104fa0a9406181b70776137c09181770abe12cc12841b796d209c426f836710e101be193837300da01bc1938021052e308426f85f1065501be1938de3073d01b60108f6b00da3ffc0db81fb03ea01bc0108655056a085c09a8f25103e2c6415a89b3040d06de010806d1ffe2c640368021042e3ffc09b87b3041504de742820c8253283c3a4406d864e0dcc1948e0d064e0084036817105b218c4315812901b20db2094c753087101b609a8e0d00de0ca409183270a2a0a7c151812900b639c41d686d716d201b430782c5084e17ac2208490825300846f182dd05ae18c4315812906da1d4c06c854480df00847b5806e825304a425e406f80de3832094c15f096901be0108f6b064e008409f829f00de3ffc6288217056a19540948f49026e19547ff903d0afa082c1134137805a081462281368253195415a846b0252078c1288205019a142c385406f864e0db4193813f004201bc06b8fa102e20a6c19582b706fe0c9c09f829f00de035c7d0817105360cac0dc8d1f085202b41638f75036e057c3db8246836f091c121824b04ce06dc4c9844b12cd099e1368a0f05d906e6193813f00de035c7d0817105360cac15b81b910e2142417141b9853e37c2037c13f06520a8c14d832701b61f8403782bb05b901be09f829b05460ca406d8135064e00841b681c9038201bc8418524821b04342f5406f864e008414f829b06520a8c06d8b290ea618ac16b805b0ca237bc3f080ad058e0d740e08fcf0246114c123806f04ce0bf417381b904f50dfe06b853b05c633521b5c4170f890d9e2af85391c0d033e29c85370871003e43b8b6707a62fe400780cf032e311a1b2cab508e600da067cc5707a63162010c021064e033c41482dc804304b4010432b9ffe378c1b340cf804204b40674021826a0082126c24d17290bf651083e505f90ca67768838863338b47ef836a862739c41b942fd879a2dfa17dc67b12b504ee09d8a6685c30b842ca85971b050b8669385931a610b5624f82af891626b2126c3d91a4d05ae16285ea827719dc5324021864e06cc19380211ffe0b5c6f1862b065618bc2c385eb065213d428d810d875e0b1203accf919ae30bc03a8bb680430084067c3270b7e0db2010c2d30246016c19380211da20b541b6810d0cda05dc1948f5f02d6033c0c2860f162e110c2af40cf85fe19b416380cf027607e4263416b85f60a6c151816b0a3616a42f78f410f6e144411e416b85f616a42f78f410f6e214a086c02105aa0c9c76882d30246046c0f7815f06260abc0b58df3021a0084157828d064e3b44126410d80420b54738832706da3b446f88313055e048c0af831902d61bc41698df305c2176c17e805b058e092c162851b1e92157428886570e160b7c2148365036e0bb4086839a86cb092c13682ed0cee0dfa18cc60f00410b860108123064e3b4416a8313055e057c14682d3023607bc0b58df3049a008416a8e71064e0db47688df106260abc091815f00b60bf40b586f105a637cc163824b058a01b42c184530a362d0c2ae851106320d94176839b021a25fc46089171286261c4d4896705c2169218cc24b109e2dc413682ed0cee26ac49d89451186260448c89890b8625a217ec2d300b638bc7ef8e8505fa1d3c622431382be13d4308802105aa0c9c4418fdf053639c4151836d1da237c4091805b062602440e080db085219642ff82c704960b1403684530aee183c121846d05da09b41cd83190e3a1d943d585c70b2e2e445dc8b6b177a105c077855308b50e6e1eb8b9884db2e6c5cf8b9316da2e044bd826d01c20b9c73b42ed85da0c64002803b0e2a1b0c1f7884f17de2e24618431380420c9c4418bc506da3b441698df301b22c5c30742a78bda2862147ce97135109ee173810c84a3016c0f186330b4615bc102424d92aa244c4a58949127a25643358c48848f256c33b8958847b21544248841103a1fac421884c82d70c9c1b6817702d613d20dccec506261c6434e876307ca306a0b5c1c11c0d05066848c15048e3472010c327004212ec0a08020814f28b45848aeb09862a52037c5af0b9900860378021064e3e9c194406f80de3a52010c02106ae18ac193806f0cce3a52010c06f12aa01bc0108e9480db279c1da402180da0c9c11e84db00de0b1c32c80a709e22f1444186670c56385c091815f02d6114c1b9839f04fa0a943908df308e21ac40c584f70a2a0ec41ba80210b72267a010c84f00422dc4203874d0e2e0c62036c23d00de07ec1d781b914620c9c0fd806f09e2220c036423d80de3a5403784f1058a14d2036c06d08e1089e1938c51056a41240af8308836712ec0a0c327105104fe1938372821b0c4c762871516f63af45c240cf85be37c417d87e480df127c09f830f00de2b3c09f830f00de0b74098839b027e01bc147830f1e8a378c2f582dd0236050431f84bf047a25d2037c28f027e0c3c067825103f207fc126854b06e630844148e7104fa16fc6f882a505a6048c05f80c3018e0374150806f1fbe17dc086815f1ace157c78f850313a5043618785bf0c1206cc4388657021906ce18782c705be) (ReplayFast.packedGroup 6 0x8f614f825c845306ac14241db85520aac496409d80c202740ed81ed8cee07b20edca0f0a3a1464114867703b625a446189771356047441883350d9a1e7a0f4c2c7072216043cf87110eb207a411f82ce8453027433b80610cfa407c5a741db83b61964706809d05e623e20edc1db11f107b680f824b1339076e0108327184204fc277827d065607242af41779ef2176c2e9409d82ee3ffc0ed867703da027433f8519156d027633b81db02ee3ffc0f68521047a076c0bb81dd0cee289412f89db0cfe23fc04e826d0f3e1bf43888eaf1d2608a2136c659144a099e5fb89ca84bf05dc7ff81db0cee14640f6423d82ee08867ff88f883db07744958a2503da083c3cf87111d263d84526420f97ee2afa0f6c92b144a07740f685a70cfe0e441e28f6114b107b628e892b03ba07b455188e9059613442628a6702762aa20f6c1dd144a07a4386879b0b020e444bb41e99d260b3c7b0878e83b719dc030899c82ef1ea4507826700c2146433b8977123226744b4893b12560e440bb88031fed075e2778f530a220ff468a905f1822105c68d41a9872216020bbc919133a3684495414b8a7a37f2096c6270a0a0a82051c0e50145043602a812c81a711ac26c81a8816f189c317830503b6052c0f44061997e003c3da8060816314747064061821a147432c8e0d021a034c190800f0a3a0f2c16f87a90b0e407c35a858d166a02dc28b830d00c21764313856f12de0eac1b1850502a602c42378de102be219c58b8daf1b8634fc6dd837b0bf5043665f800f0f6a034c0eb800f05b609b41b487ad02ee0d6c1b184350b0e163459a830d00c218b4313856f075614147ab85251bc2151c08641db8c5a0a2a056cfa320963f8405641d7997e05dc32c80d30642383405bc587166a0c3405b41a58cfa1ffa0c4c801054905de0078349093d04ee19087ac801f003c0bb80d302761bfc16b41778a3204ee00784bf01a6196409d818502a632d42c3413b801e034c16d87ed064201b2007c659001e006c24f400f997e003a036c153034a137c0368176801f0aec00740ad9e3a0c0a007c2db01a6003c14b8b7d04be42442c381ed0c4e2dba007c00f0cb2383411e800f041e0c1c16d80ad01a6196459a829b0b1608843178f3716423d5c27a875717fa056c0eb85ec801f034c16d8307041e0db41b18361001e196462a8eb51f36175a007c20f060e09b411e82db015a034c59a829b0b16088431786270ade053c282830903121444207813b02be058c007413b8cb2157c293867706622ff40ad81d7027629c453f8a9703b627c2198c8e511d230b44774307860e1964706820f060e09b43bc82db01a61964151887502f205bc0a984f4860f127c107826d0ef208f406986770a2206942c385610c1e176c4618945130226ac4b480d1131108f616d80d31f463a6c7ad85710b1101861838586801f018401b823d0cee003c3fc42db9cba034a0d2c4df03490b5e33b824f8cfe17b42658b02841f0c84069c0d306621e92069c33101a6196480f8e0c81a70cc410780d30cb20b6c21a40d385ae0aa41ab8331041e00a431e8cbf0cfe093c4b6898f12be24544a0898d08c2034a16bc33105ad0d5e28b820e8663147410742db8f6a006a107c72b041e09b418888f8841f083c15d9078841f0cc426784d1041e0b6c33b8a1f069203e2165c11d05950cc6198820f197e1ea41ab83870b190b2e30d82cb0cc50d5e1ab87cd0cc6187431c85bb119d0d5e3b4860b11550cc613684e9041f0cc413689b704da0cc4466826d066218f416d87a906ae198c3e687690692247448d838b0a22083a1abc26d09a20d2483e4331866218f43d483570cc61f3438487f30ead0d5e26780f886630b6c15d87a9066219dc31e86630f9a1c243f988c286630cc41a486770f5d0d2665f86868663131425f82a90c7a1fcc3838677197e161c30785610d16118438584430a22409c57c42db8cfa11dc15d85b304da19f450b867d0cee2d7c33e843520061ea433b863d0fe61c443e98663097e0474387876f18920aa416d851116b22c942b384610c490b6e270838705fa281c16d8b0e865319f413d42fd823a1a543f942ed8cfe0b76269892285af09b44db42bb8a32283a141c8f906221caa13dc939124d08fe08e88d4841f083c3058920825b04b414a80c5047d09b67ff826784b60adc1ab425b8cee19bc129c32700420dcc128cc210faa3d4a125c5bd135d07a60f482a101960882121cab9163a10045a44131824604c401b4147856e0d2441b8146844f05f4475420b8246081e0fc83c8824f049c1cc41b7836e2d22069c22b0802034a03dc03f00f507d658584c515d9078e06a8c4283732b1480e41b794b608ac4ee41b3836629a457141b395e22b9c576412da102096a093c127025a2b7a0b5c8db149a02744e0412d87160e3c55c4127871a0e3c550410d8a1e27dc3a8406f87020fe42d54021864e0082036c04f1bb100860d980211f9201b2010c06d064e01bc01081fb14c500860108f6b00da133403681350a460432037c06d099a0c9c1b9832900da0c9c0378127004600cc1d6812d14c605bc3e387dc80df01b4450806f05a60a0c31582b7064e199c0b5406f80da0c9c531406d80de01b4193802109be40f2037c32706e601bc19482a3053601b4193802106da137c0bb83311e8101be1938373064e)) (q (ReplayFast.packedGroup 6 0x82e07381ce840b3d4c01041ff8d361c020fcc495079e1bdc3a1877d09ad0666286902a817b066402180ff011201ac21d826b017a1abc36a86a50302028427b84130811022e0458f3c83ef180422c414589ee14fa056c35b064202b2017c02f028a0d920f2c1bb05a1078e278878683af0c8c7af41bb865a19b454d84f10b9106de0fe81f7006d068e2ce89ba80fb039c03e41898cf626020c3c9a312b223044df897e82f301ac04684330e81041e08383810b45055e33c8a40825b158c2cf41238836375c10c40d1885610543e740cb879a15ea05bc1e3031623f2053c93d128e252c4aa88af01a22532037c8bd115a22d445388b1107e22aa00bc017061e3e54175881480db21bc015801d0272033406585fd011e024441588a510d6179c5f987f4802f005c036830f0175005e05b865300da0ad41878fff042e00846288fc90246155400b901f043a081c1028e850da20c4c15d401780da085c05b8c51024615540108fff0ca601bc0fc846f002e3fb2037c06d061e02dc44180a70aea00840378186816f01b47e48179025a01b40ab80b703fe082a0c3cc2106e60d840c44179804201b20abcfff00d904b6036830f1c3d02de03680a7061e3ffc10b8021063e04d405b851b06e63084277831904fa41fc1b1835b0f4e14447e785f51ea6036c236843f025a0bcc0ab86770d8a2d2c58f8abb102217020abc90114b62c7412181b702fa3322096c3c7168e090c60240b780da029c18f857480db061c327806d061e14641b98ed106da3d8414e834d02f202dc277851b0a3a09741dc826103de127c50a87e9041e06ec80d40b7830e14740368179030e0c3c1b683730a3202dc329856d0a3632fc2c28f091fda1de42a840b786e60a741b685190d6e055c05b812d0106146c7c187791e3e05ba0bcc187061e01b4768864f014e068a05bc3b902f216342c28b1b03fa02da0d1c99d0da607920bcc5850ade05e20c3c06d061e3b4414541798b0a163431381fd04d9055e1dc81fd0b1a161c26480590c4e097c130414f8caa055a036c1a3061e0a5c0d1830f00da049c28e851b042101b60a7867700d9053e0a7806d058201840d1851d061e14642e78e290f42256c72e8f0902de144423d836d1e3e160c162414f80da029c369406d83461474113818703460c3c03681a3061e0a6c09381a3044e0b0428c814f0b9e1de42c6414f85360c3c0d18227057a39741608bc5029e1acc43a858c829f146435b814f0a220db421c817902de157474784450bb63e0c78f856112fe26c44b3898703ae26a2160c51b03450af614d82a3158d08462778211057a3974152836106d90af6062818921910a6e5e282ae852f14740364227814e0c3c7ca899a843f280446589b513ea27b44928a11044d0846349821e824b3d8c0c18c8f0249068e14b80f90cfe0a5a0c3c653188a32fc7f6805f2071029e0538577030e00b400e81a3178a3ffc44e8204830f029c2bb829b030e3ffc1088b18830f029c14d830f057a061c037c31d0ae63d1415a802109de01ba0c3c2bd0536029c2bb8fff042e1b5c1388555030e129a15ec0a71f920a6c2a58bc5058e068c2bb830f05be3ffc010813f18420c547b08e710f4e1c5c28886e30bea3d4c23682bd05e616dc3048d0718721b2c66e42bd804204fc610827d024e062215dc3590ce21a3c34640bb8042085c05d857c814f2f140d18815014d087e0578178814f068c5e28929178a068c18780a71da20aba0ddc11d0b961c1c38f833702fa14444fc40a785362f140d1830f0a3a087c093806d014d049e7a986170c1e0db4151846c814f28347b085770a32029c2b2851b024e15fc3ca879f0e3e1bf438881ba843f2f140d182ae80db146403640a7814e29744848b09043e2baa0ddc1bb11810a6e0d18297978a1d220ddc917128606ec4d440ad815a194c15e428b978a3832142c11d12e90a0e279802084cf19ec4bb421b850a1a0433c8994841f298433c8a5e82af0b040ab4151a02a05420d1c28303ba15dc187821b18a23ffc10b8135023607bc5b490491f4608340d183730a360a3428886610cee083c13389cc841f1c143b6879b0b020e44107426794a205b457641a384363ffc6288135034619840ee81ef0236196433f848f200238443b6879b04cd068e10d82830aee3ffc824820d18a2077428a81ef023604d433b86590cfe40045818ab718920e440d1421b8cbe15dc1418a0f0406146c04e40bb82a60a4405d821b0a0d01be329806e850b07a44d74283a03e127a136c505006d035606a80d70bf9097e1ad8e6084a7393c1b64147941e14740a34221982e166c61841ed8a3638320a3c6770cde146c0a34177853e05da0a3c577028d07a633d8990828f283c0f4809d093e0bcc61082531be214440a341e983d202740a4901f040507a60f4809d03da080a0f4c67704b619dc110866f0a3202740f781e912ed088604e82030cb2407c50a410d821a09820ebc52d213d05461c88486813b0274507413b923a0c44497409d893e0184369806102a20274187851902763b447ff806d1ec20774110867712d228944bb839103ad08861c186771186251451287e70f2625da09dc22102a101b609d806d06e509765b98f6d07e90946128813e82a3027418781510505096e4958311127505466f1825a829705440a5424b8a4e20f211fc0ef0c05) (ReplayFast.packedGroup 6 0x3c5c07486e31a4207fc07a8c14806b002406280bf048209241228d091a3a078402f82c304710046004862f0c5618c40628241048a0042001c4930006349401a8b951b821a5c39e82e51a4d00d669380031a4a03cc60a80470836124c172873f0e961a9410e4003806a000a008c2ef1a39001612f807c8007124c00180051a5612bc6428011172a02e466f40119a4e002412f80dd018e031407b8d2119be06b4008826b04ca34c468e81eb067608e480f85f8800b000c00284bf001218ac31884b919be03cc60a80530926002412f80bf05ee349c0ad8c5f0336010c6b18d2906fa0b0c71940058006124c0048b9519be001464282f71a4e324437280a50356331c19e8e32814b155c06e81d0800b337c2ab80dd035a3a9466f81ad0926097c06e87bd000a0292001ccdf1a46000c5ca80f706e1000e0d78003182a097c06e803b01720294695400384be037407980f5172a348466f81af017234ac052800301d102e615e8d26814b155c4254009801200d62168d268013084460a80bd1a5600245ca8cdf0aae03d46908035014a3b6201ac0c1092602e46928cdf00122e5401a80bf007a00fc62f8d091a4e104464284b30962041a060cd27085a084460a80bd1a5600245ca8cdf01ea348401a825f027a41d400180e90182348a074c065035e2014074413d817a34ac66f8557006a037434e86e5018204f469140c1818e274c28880c0817302f46958009172a084460a8cdf0aae03d46908dc10d3a1a843728765057602e417a4227885634a2108ccdf00122e5401d80bd1a5600d412f855720ea1a6434e86a10d4a1b943b286cb198e084469282270826105c16b422784be03740618ccf0142115c62f842b04c108460048b95017a34ac01d825f20ea1a843b286990d4a155c01a80c3083628d40688ccf04d9038e1088c5e8013349c0798c1519be02f4695803501ba038c69280090826105c694837d20be066427b8cc7032e06ac12b86f30302317c082822684af155c3678e56801310b466f80f3182a02f4695803504be1cec3af875d1d061d2c3528ccf18be087400483c104531264113c15b190908760798c1519be333c62f80dd018602841688193032e13dc078c2e3198d038e66f80f3182a106c39d875f1d061cdc7da85ad190a056c62f40bd806a349c0788c1505e202f4692841b19be03dc690825f01c634c417d872881c701ac216841b043a348c12f80dd01c635344e9854b0926115c6ea82e4843b337c07b8d21010e2014351822681c7106c12f84f701c6331c2868d290f8a124c18040e38836337c11480ff043902f61788cdf01ee34840788c151a4e00d406e80c700a60fc40718413082e34a41be81990762331c24681ab18be02f412b8d3081c70bc407b8d2101e23054693842d04be03741798d0901c61aac3b280a508b10bce17880f1182a349c01a82f30603337c216825f01ba1ac42a5845705f71d74352822685e70fc402984ad09560e0431985831e4a147c1d942f1806a349c0788cdf05d730545ca842d04be03740ff86e30ebe0b04692855b08ae1b2c209841705b7331c16bd0611a510b4606e80c3199e0284393826c858310b420d8d7e81e3097c07980f5172a348418080351a4e03cc5ca8cdf057a03d4690842d04be0374063869f0d421c0c3b280f108ba152c7f980c11a450af624984af053b104464240f181ea03c211fc34d06e107de0798b951a4e0e1c07a8d21085a097c69783f707d21a843b282fb0e89064621881f680f7152c35840359a5a00d42a98cde806b34b46938035182a337c043806b085e097c06e81b100f608fc3a081ff172a03dc078cd21014b1834697407b80f610bc12f80f1172a03dc690826904ca348c68e82bb0ebe1d74741874b0d4a0294694837b082e3ec419c84030942331c27b8c85067e0642052c0dd018a095c0718d0903be3dd46258241067e0b0405242578826106c4ae837d1a4903c60d8842f04be037406381ff0ebe1e3422b845d0826105c20d8d291a4a3a7427b841e80f710bc12f80dd1a6201ec69080f7172a03c4091cd29082e095c22b40f19a6201ec69080f7172a337c035825f01e2048c3e5825783fe1d7a091c07b1a42337c0d880f7172a10bc12f80dd018e178c2f281231a4a07fc3af878d08ae14cc20984f71d3907fe12f81fe81e32e5466f808704be00e434b870080f7021c035825f04d6181c11f8cde806b349c0358d2d04be03d46908cdf006a34a4046807b1a6209ac303823e80f734b4694808d19be06c407a8d2101e62e54035825f00f6347413287d7047e163c2ff90b680f7337c07980c501e201ec12b8f7480f72e5403d8d0881e306c406e8ed6806b03d4690842f04be037401a86970d421cf43b282bd08ae03c41ba841312ba34c201ac0f51a4210bc12f803505390b2e0049074857b097c07a8d2101e234c421780dd08ba17fc0798b950f76163c85b403599be03cc5ca825f01ba1d7c74182bd01ea34840798b95018e09ac1328d311a3a0b2c205803506ea312c3dd858f05e10b2e0798b950842370469242c1832e331a15ec0650ebe1d6c34d8039000601da15dc25f053b1d14697429b9a560a2e1f58d2e84db317c130c2111a51097e69383d71a5d097635781ad0487058c6424227999e08760b48c5e8423064c0cb8cc70212321a074c6df01d23be2107c4c31e05)))) (q (q (ReplayFast.packedGroup 6 0x34b401a805d0f660154663808900f61b8c3a080451a4200fc60a855b0d950116000807f04d234c42368d22807f05a45ca8cdf02be32140d680ef000e138c20884a11a5a00d402e8055198e02241e581051a5e0e1c24e84a309e612fc022807d0d2e1cf43618e631e72342401f80a310d234a2051c37b20b620242c882b10f82400203dce81172901566978b9500ca001c1e581d9038634a474087b3085a00043af817904c6036c2218d310322022c1358413082e34746908fd3182900d60b483f7000d0096000841308360a5460a400799be008401a8045000e057c64281ad014613940008169172a0094692804100ca12fc08d807b1b82252c34b86990d861cd405c8055052a425c53c841301f6331c73c80890c9202f42118d28817b1cc41bc86c9111e0e5c1ca86830aca118470882b1104102e66928dc10d421d940738c150582349a003c03502d22e540128d250326001c79f8c14800f01ec0c981a1198e06ac0b4800681470a9c01a802500f6349201ac0251a4a34ac0518b9507ce0a9c0128d25000200d47f382890a7e13dc5ca8dc10d2e1cc44478d29087e2b142a340359a5a19646958cdf004a34942a781f91a4d0096000805d1a4e009405c8d2b017a34b424a8034817b02e402280251a56061469383d5129608a444581b8817305a45ca8045004a337c0af8c8509ea349c1268411094234b405c81bb1a5e18343008d211a6209fc27d40b98c1e110c441870a804b349c249802502d22e540af829d19bd00962498d271a5602e45ca80250826337c21683dd0e761d7c741869b05960f02012cd2707ba01140008d1906fa34a40128fb1182a1d0c7b681a10dca337c0c98cc703563c5a05cc05d0002020a01ac94b07ba00d2057c0a51a55028e0008288808b349c0228d2b0146029405c40a3815e11ac0228d2b07aa028c25c864d054d02e60578493008a34ac1ea847d09aa056c3be8c91172902be0228d2b07aa028c4a584951a5a144c29f40a58aae337a051c045014a0004097851f052a30540728fe708d634bc1e58d2b08fa349c1f983fb085a0e9c0ad8cdf190a0a442ab85b720ba17fc3bd80a2814b01146958d2707f6056c66f8c850aae12644bc40a38ebe1172022c0a308260112051c48d1a4a01ec23e8169172a01046e086990e6a0d14693407b87ca05a45ca404f8dca156c0e640459a4e1234692847d00020f341bb812f02d20a545ca8c150082370420d88990d3100d60418b94804b0f74839870080130904051400581ca424c0504003883615e2000c003182a03cc5ca80011a5a337c0d8855304be037410a4003800234b466f81b10aa610bc12f80dd000a115c3b086e5039a002462f8cdf0006030c0c9819701e1001620d80051a4900260008d2d19be154c217825f01ba010c0cd80351a4a001446380a0800b000c0638413082e3a74694400389ee000c0028cc7001230540cb8cde8013002427b80050a2a144c66380030326337c0ca8c5f021602bc84b82d3056e0ae408640118dca0bd2002c0090006064c44d8d23000234b40de80dd19be154c00881d08007337c0008d2d085e002406e8553036200946918005190a000c0008d2d0942349a01ac41b118e28d2012c0011a5a06c42a980dd039a00460008d2d0362154c217825f0dbe1b9c3c587650a661f2c33985ff1eaa34c2002c1b10426124c001c5310f221b9c0e640018012097c0018cdf008e00046928005172a01047598011182a00040fb8d24802300046928005172a370434b87310022337c00480c3032e00946638d29022a062c27b888e800b004466f8009018603cc60a8005032e066c6638c5f022a3d440c5804f0a2604e2008c0011a4a097c0c9801101ee03cc6908c15083628d435587650e5234c41e883708023064c0008d250012000c66f804704be001e5ca80411d6500160008d250012000c66f804701ba03cc60a868914690006004800319be011c06e8005172a03dc07980531a42305404380011a56349c035842d000e00d40b48c5f034e010c008809f0d4608fc3568d2304d60f44698403599be00145ca805301e630540008d2b000e0fc4004862f0c56097c69785ab11be3d2c17040078012030c0c981970336331c62f8f51091a29e2000c005172a03cc60a80f71a4200240018cdf008e097c06e80c30aae00d40c98197004a331c694801110ba10ac051832f0682000400382311a3900d60028b9501e63054004800319be011c78b86e70eca00d4022837d1a4e34a420b873a806b337c0048003008e3c5c37086a50aae00145ca80f3182a03dc69080dd1e4e028401a8073882e0df46944047835e06b46918213190901160798c15001218ac31880bf008a010c6848c5f02161992012c19b01c5001666f8047190a06b4039806500120374693842d05d603d469080050d361f2468e81eb00f602340448d29198e0454012407b801201cc66f8d2705d603d46908065008e32140d6842d01ba001434d87c91a3a01ec0f38d2280f701cc66f8d2705d603d4690842d008e32140d680650006201436f807b05e9011e039806519be000c004825f01ba030c109811102b2348c15f804718be00f403b8d270d2e10b417580f5004a3484694808d1009011e0048003018604440ac82b5057e084c6918cdf02be32dc6958d29011a10ac0238193212a144c4e94047835e) (q (ReplayFast.packedGroup 6 0x73437186e71cea1d9424b8c85037e0034692842105161f2c004840a801b03bc2a681b1039a1b9c3b286e30d7a1b7c04a83ff000e317c00083e11e221f2c005800d001200d401c401580ba30541ff80051a561534217819316e6104c2108d2507c2020c22b875f1d060052041c0ef19bd00165ca80eb000901ce2a7800718be0dd41be8d251a4e12041e78495016501760038c5f00ab00ec66f4043800e317c01dc19b000500166958d29000e317c5ca803d07da153421780771db21a5c39e8009000a349400ac6f71a4d002669484410c0a34c2002cd2b0a9a2e541f6842f000e317c01e80770d421d9422b84131d3a13dc5ca8d2b07da001c62f803d00ee1a5c3c5854d085e3b6469384950cf214ba001c03b0006005402f800718be015407e8c8501fe331c0df80bd00860004697808307960fc466f8d2b0aae0014300860d1a623484199827f1a52002415240058006000400a805f000e317c0418d27085a0fc46958cdf0796010c06280730009005605e80970002342400a8241028209245198d20802b03940038c5f0086027c3538e831a5e000c02e805300aa03fc6638091002a000404183cb07e2337c6958d270aae3c9c21683c3035e06c41708d2308da34b202ec0bd015e2e5412687be80ab000c05e800718be010c02a8d2b01860df414580a1172a017438087bf08261a64721812108fa02bc05cc05f07f60ec2057c241012e000405c8a330281028600180551a56030c145800718be010c69380a1082602bc09086b90d821b3c3bf80c11a5a12542a684d481830df40038c5f03320302057c0a10826349c00180551a56030c1be80af092a191c69640af80aa030c001837d0142104c029847d076202bc69780c70c0218346988d210f720ccc0a585110a2e23c2063cd27085a0154695828b01ca11743af877b0cba135a050cd2700aa34ac072800718be010c05086ab0eca1cec66f40c380aa34ac00180e5000e317c02180011a52105c05086a70d7a04840618b95018e0f2c43a40c7800e317c0218d2b1a52105c07280a10d561d9421584570982358c69340c387da017202ac05500772e541268cdf0006156c01d4055897e000c1c380e5000e317c02983f119be058c6428d27085a030c694837d01a2015406340d1835a010c0e98c130826111a063c095017a03942a585531a5a10fc0ec8cc7018e112c22781e4818f019c0038c5f0086000405086e9036a098c3428d22818710b403380e50086021c20b837b014230ac35386a30d7a39d400c8731023e38141568405093a128c2b587c0800703946928f3f146a2e5435486e500060f84695816319be32142ad83de8007349451a86a70d7a3cfc5ca800718be010c0638d2b000611fc068811f1a4e28d435387371d061a8c20d808700d6030c1bb82e504320e5c341864503e216c41568e7e81a3001c62f80fd0485000e51a86a70d7a03940218003002a0482063ca350d4e1af407284811e22005400140bd81ca001c62f8043017a34ac0638d2507c2120451a80030d4e00540bd40c7817a34ac2ff800718be010c69383d5085a001420b8d2906fa337c062c42d000e317c02183d5000a105c694841301ca155c39687610dca073436581b1198e066469640c3885a030a05ecd270bfe001c62f8043085a02f469280c388360f3400240bd817a00041f88874817b17fc072800718be010c5ca8f3f1a4a0934380805d0d2e1a8420984170d9e1d9469480551a4e10b422e854b017a34b40ec80c1a0be331c27b86f319bd02f63e58cde81732e54684830b1a4102d600084211eda145c05a4055892601541e583f11a4e02f45ca405581722e5426c8054817302e46938493017b02f464284af1a5a337c0038c5f0336154c01d40bd8822337a02acf8f182a02e41be8d27085a124c0038c5f00a60ec420980551a56337c6678ea10e7501560038c5f02c6337c6428ccf035a015435140b986fa124c693800718be0f2c1ea824d1a56014c36384d90762305466f81630826333c64286a71cea3812052c0ed0395028e37b88871e2101f624a84a1048634aa020c00718be071c0e18c8519be331c0ca83de807f37043ec80d0800f001c6934025808241d2003c0250a36001a012c00100fa0a5460a80a51a5600fc69283cf00fa001c2a5842d004a03940518457172a1d7c0ad8e831f6a321201fc0a5000e349c05c803f1a5221a42af40b99a4e02941ea8d2a807f01f40008425182a001c0528d2b0a9610cc1bd803f172a056c642849919be0f040708354807f10cc03e8001084a305438086a10eca001c2a580eb017200fc22b40b980fa000414a80a51a56001c2a580eb07da01fa052c00702d22e542a58d27014a093421680eb0146349424680b90826115c03d875e8173028c69280eb00fa001c2a580011eda346460a837d024502962778006814701f4003854b004a37043ec87ce80ff104c210822708ad00ee06f870100761a7469686e505f101f628e800680bb1c0406f8eaa806b098c06d4007806a34ac0528006807f105c60a4007806a34ac00383cb19be03bc01f815b1a4e321424c842d035a09e402ac73d0d860f0400a8142807703bc01d87010d321a7435286e501423f04365841305b500fe01a83fb000d00460d880110ec100d66938cdf02be32140d68169172a0194077800709c60f2c21684110942) (ReplayFast.packedGroup 6 0x4e0088221082e0522008c9c51b6e31cc0138c3880130fc423a814d1eb237f4807862b0012059c084836d06e633543ea400d8f5209ec12d813b0bc2105c61c4007800e0002004c3f1029a403c3158dfd08ea0204019802b00a2046400483270f4238340e1851d0a6e063406d82370921002e4c98967089e26b2004c14d07e205ca003cfd710350016019802b0062014480f87a108f204c47cb4003829a00cc018802b01a6138c0388003029e17140288f05092600143d0901f000e1ea419484490002363c6c38c991af609d40d98431090231a40848ced19a603bc6d3400780a200143d0901f055d0016019802b006211e409882d88007138c018814d196a0c9c827400199be002c64280011a4e001412683d5000500160028d2906f61a6c74180ef000e317c836800915f62e52000c0010aa603bc0d88154801700042a980ef03623a940038c5f01fa00045c48d26801301f4000400382c634aa000c0051a5210ac0058d310012348c0018d2d000e00040778013001a09bc0088062802701ac6934011838e05ca006c0091a4606bc0018d2b000a430c694400b8016010c60a400b80060a6c0058d250012348c13b80031a56349c03581af000a34a4046800101de155c62d81cf0eca064c03f8f6c801700246918277035e000c69580051a5202340038c5f090200345ca801100ce002c6428015182a004c20a80051a520de40038c5f00920e5439987390e621afc201812109ee064c0ca8f1d198d005620c8c2a80230014694808d000634ac0048d23035e09dc0068b95000e317c0088013182a038420c90710d5d004e1e58c888023000c69580091a4603bc0028d29011a06bc13b800d172a0de40038c5f090201243a086af086e1af439b86f50dbe0e542098419182a01345b98ca1032609040528f111a42004c7e982331a39003603283e701ce38dc0124009800634ac0008d2d00863054047846d1a620a6c69380051a520dec69786011f5a3a0c3af872c800734b40018009008609346448c148013001c62f8d2d002a2e5401e80e700ee1a843b286970d9e1b0c34d8009000a34a4693843300d602340218c1500b2004464280fd035a39e4356800d038607246638d23069e05fa008cd2d0012010c60a8059011e000c008894b1a4e0014694843306f6001c62f8015172a00f407380770d2e1cf41e186450d421d9434d806b097e023400081c7001a06ac02381af198e348c0878fab08da0bfc69883810b3200dc0ea86830202040c3bb8464801b023c0028d2908660dec39e83c300d6023400086ad04c6011406d8d21088634c404585e31a3a003422c40158012000c0008874801300146948d2708660dec0088d25006a00243ae8699002a0f0c035808d1b8203bc81d8b9504ba17fc2c782630bc63e4469840359a4a00146948d270866001c62f854b01de105401f8457172a1d743b086a50dca333c60a82350326058c1ef8c84802b00440028d291a4e10cc39f8e830ebe00242a580ef082a115a004c0051a521d2c00440119a4e00146948007002a317a001cd27000a34a40038c5f079600442778003002b124c2578fb100aa3212008c3cb000a34a4693837b086601ac0038c5f00020fc45ca8d2f01de00f403b87b300f61a5c371873d07860b842368d23035e430468e80630ab60102004c145111d000e69280051a52105407783cb1a4e34bc0018cc703860024065875f0eba3a0c3a58219111e0b8427b8a8480131ecc000860d0c02348430a8d3080071ecc0028d29082a03bc0038c5f00920dec219806b011a000407f8195000630540088907032200246908d311a1209fc236804b1a461ccc72d86831a3a075412a823a802306540d580ef009e1d82004c0051a52105400080cb120e06442ff8d211a6209fc12c82a4800b001c62f8cdf000a00ec60a40058846337c0048d25000e317c00080ef000a035c214843f0882349c69680351a620f340d88553039a064c0ca8b730152331c5ca801f1b8234dc008818b0d2e1f2c27b878b0bc214ca002ccdf00123494002800718be00e400a8493095e349c642842d079a3cbc02acde71c0900566938015172a2dcc28b840c802b10b40048d2506ee01ac00a80390a4e337c077800718be01241ff8dc11a6e1a5c39e86cf05ca191402a854b03b2331c04480ff0356065435d818102fe1a0c6e38463055615a47044055801234946e0869d0dca10b4035803919be03bc04a800718be000402080db04c6015418b8cc680ab02240d58195041500e666f80ef1a5a06c42a981d1006b349c0048d250dc61a6c6e08b951d0634b403e82e4802b002469283cd1a4d00362098fd28013001c62f80b500aa3052002c05d182a0014026800d1a5a34ac0038c5f0002349c24a80090152104c2108d2505ca41bc2d64009801a34b46958d27000e317c0048cc701fe017460a8193014602d46924005801a34b41ff8004801b003402e8423182900360038c5f208e349421f8009198e017460a8d2b001a008c0268409172a13dc1f3872f19bd00368238d2500ba305400080a90326337c0038c5f1a56002466380ff03560d2a004c05d182a00246968cdf0a1a10fc75d8d251a560034209862907c2001c62f848100920dd41ca8d270e6e1d7c39d400d801234b428688968013017460a8d2b07fe001c62f854d002a337c0d8807301de))) (q (q (ReplayFast.packedGroup 6 0x83453a81e10411004633f81dd002e19dc0098b030c7600443314013806a005c0ee80190cee004c331863b13a221e401989fd00420c6c093403383e600ca00cc0030cee2c1431d86630a322042007c00f0031010655e89c70456292a01fc67b131100f61e6801480770a14494400f801e19dc40c400f801e078c409400f807a00fc01d87870506003c33d8880801f1e1c27584f3065a3dac25f8089011a021c02087890dba010c022886520423df400785230fdd01162948463065a3dac3c384f309d601043c18775097e220c4078e210cf6216a021c0410f061dd44138823104a14a41078883101d0106044808d1ee23724432403f807a224443e8f6b10e6118c044808d000a13fc49187890e4a3ccc4a0889503ae20d401f8f6b10e500fe3218787097e022404684630a5a14043c1876b0eea13cc27584a510a225b41df8dfb202e203c1c38c45111100f6044808700761e1c002803d12463dac27984eb10e621444b685170a2a1fc44308f7d0f02120a01ec005007a145c33d87f6807b144c28a803d007e19ec436403f8f0e12fc0448087023a3df436c876b09123e74279800f9ed6003c42f403d8cf620b201dc8a30cf6224201cc017028d00de7ff8217026d00ce0ee80170cc60b2430c8806805b00b449140318c8a192449b402f831225e2009c0130a320042009c02f0066004401b8031098a1ea40a380171ec2147400986770a3602740f78bf70f3e1c4453640378026004401b81471ec2147428d809d03de04fc1468031098a1ea433b8a51034a05b414f8816806f00bc0194031805e00cc00880310a36147404e81ef028e314408d8ea30cee2b3455481510a22118457c40319d4600bc01880338cee2042018c0110f52051c00b8f610cee147452a87fd0556146c019402f8022000c0d240138cee07d2008c1130022051c140880b024a04cc2658012802319dc12784bf074619644e58037025e00c433f802f1246005c01b811b025e02740f782cf0e1a1e6c3d48bf700721c1c38f851312823ccc008880b0249004644288f700222c4a01ccaaf10c6049201bc51f0a4200dc0178677013a093c0c18202806f19fc33b867d168200d61908ed08067175404e40318a2602b2017c135022500b674c8940805724943d48bf6804f19e400d40258036007e279867b178a008425f893b12560aa419684eb0cce407c4bb86270b0a161c00e81ef1c520b341d885231185006e4d781e909f23dac2788f0b12fa26844d7851912e6117c28d851112ca261429689a71dba1bb200ac247002a13c430840158f0e091a009cfcb000617b2008c40102fa06745fa8e99035e1c34383870f0f62382c38f86db1b9613f47bb819f0c3e119c234822d045e026c04c85d1087a3962001c5110005003e1c5894a8007146c007800309ce00442c2801d1eb6004a008c00f000615c4008801389ce146c59780150c2d00462b8862f000613c400f80110b1a07f400d80251be6000c27880110036003c00184df0a361584009860f058a176c0534025816e063a00dc00f0035004600184f1001e006c00184f10ada146c02f806100b215bc00784e71a32007c26f85710c5e015c38d81870022063a00eca0b0b0d000e001855e8027003c28d80130b0e1634317862700a614647a440138dde003e7a980038006004c007800304463de2009c1c91ef5000e307800f13a60074001903f0a36149c111846d0386035428e8cbf188a004c1c383470a32009435982870c960db419383210c6a196c187821f004e236452782fd1435009e15589b105261f7c33a8351034628ac51e8a23145e16944694025801e088c06a851b0006274c2368519197e31142ae836d064e38a405c401d8c2e183c22187550a360184009851d118a157428c87a9001e000c44b82a3087211b40e181c7068e0db41878677004a0c9c1908ea70039009661b8aab02d500763fe806f12ee26041d48944801f000c067800f003a0dbc20e8612803b311465f85390a360f6c30b80f705d2146402f856d07623e0c7ad8e2915a200ba007c5370a720a6430b40038a36009426e8003003602fc049823d001d000e00182e8801f007401680210402003c40a4025819a03242a4401580423fba003c0071275004e0ef871a801b20344ce400b802e27a400b8a4502ae005c522867b1472008400b883b061e049a004c321052d001e33d8934800b239c0104003800616342c383ab07e232d4002814d05410016001838500c23c1440a400380e217140038c4f000e001400180710b8a014478283cb0542168410385850bd23d8c1f886170012002c0938ca109260354199836d1f42280c29284f7001a1d243d48d851b020dac613400d85da1d22005c1610cd212da004c32102e9001e307800580e217140288f0509c6242c1d38007000a07ec845815d00123d640a98506801320e454986310c5612e40ad8fe900d9001e485839d074e0e9400180710b8a3c140db83bd00120f2c271808100161ea40388fcd001a12dc818855f0ff6058412582dd000d00364b78071208e301400980170019004e0389047180a1ea44b78493000e059c009401186860d7c0c5400b92de014403880110272147400540118c12268c2498011180a411c08b40118022259c20b8c330b2e3062004c0710b8a1122002c02d04023bb410688388007000c0028f050011) (ReplayFast.packedGroup 5 0x86a007c9bd0001002e02b805517690026029802312bd00160e0825280070014000c0010a3204a2000c49b00022e2c16a901f005604a400180350012004c28d804f007600e2000c129064e008416a901f0006002c000803704a1000616a83270016008400082df04a1002e001901f056e378c0b8805b16d209c439086ea80030b1c005802104a2146c16a901f00063ffc36b821716d23144707828f064e4124000806903aa08141b6834d009a00ac00483b7001e00cc024804704560e446a3400f851e0b540018009006a117c0a8845f05aa000c004828f0aca00842a58327203e0edc32380431392010401f8d471a9219041c98389085601643af800f05660e8200cc4850e2600b200ac015174600646bc4015807a00545d2403b8722012a01ac5190a3a011401a803b008a046c628835309de04fc61083271f4207140b940458a32147401081e3007700ec02240598796115200ac3e50029015e1f7801480ab0f8c00a405388a20052028c3bf0029007628b801c809f144400e404d83de3ffc009404ba0822e1c2bf87710c42415a004c0091335010600480408077002401d400b8012002a024c00914a5011e0048aa6808b0024460404380122b0a01fc009149500e60048966806700244e7402b801225d2006c5b50029002633f800901f21b4c001849e801300e40068135028e077400487cd0f2e00cc01f809d03de00aa01fc521001900ae384802a801b051c01f800d00121f343cb81dd0066196402181a903de02c404e4043801a00cc0a4403f8b66003680f800c806700cc0a380090fa2077400686590a3605dc4e540338cb207b2006c677001a2784006814700121f343cb81dd0aee283c01f80211ffe31440f78f9f0b020e1c5aa803302b6275a01fc147001a077400b80090f9a1564492400d828e00243e6879703ba15dc5fb81ef1ffe0032015c541005500d6276878680670ad410b8fff06363a143384025952620e2011c44d0029007e1c78014803b00744c3878709e200fc4c1401d8cee262200cc3d90029004e00689968023407c0018787178a12fc7b5832d137a239c33380210046189c00e85870b0a3adc0f787a1070e0ec429180131f5605941a38019003e076c0428010802726f480f88e700420cb433386270b0e1e842c2801d00460ec429190950c2e004c0b74023804638a46478723165d007e00185ff1246009448f4019800625b42ff802512d5004e7848d130b19004645b801f1165003633b800c801319640088e0d00220c84437867d03ba005c28c80090c6e0694331400981760022008c035141e004426f8011141e000c190851b207a147404e807100a2)) (q (ReplayFast.packedGroup 4 0x1dcc38880090fe6230c45d852b00a23e12004c0010ece1dcc3b687a308be001c001864911ce002c3c384bf0cf6269402884a905ce1a0400d8011133a003409640078002000c00781e30016008c3c384bf131a00244b6899508be12143b387991316004401340038002003c0f18787097e000c00a8007001225b449a845f002e075c00c400780020054473800b000a008c3c384bf001e001c498893b126e22ac018852b00a236fc80c40078002001c0eb8017000a008c009867b118635444a24013801e099a003c001000a003c473870f0ede004c133800100461e1c25f8006802700040f18012802b00040078f6b000a008c3c384bf116625ac499811d002e075c49f8e990e1e1dbc242800111ce008c3c384bf0c4616ec1c38015007a319a00ac00111ce1e1c0b480148017220c0004009806a0014011800f1c7225b2003cdf92032007c45c4005800a0084291851d0012006a002c523000a00047b581e3005d00160008bc5203e199c315802503c6380c1b9827d054600a406c8f410002124c0f18021178a380c1b9901f054600a40088883044a000c101802b001e001c1928383075e05bc09580ab000a01d4005888d003a14a4139402b8002380c5e2901f00421e1c644816900f2280c12940238002000c0f187468043239c00040138022) (ReplayFast.packedGroup 1 0x419680011ed6078c017800f000e099c00380050046000c80c908e8007000400380030c92239c005800500461e1c25f87670ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25773 : (runProg 6 (evenMask 217) (s25773,get4 s25773 0) p25773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h96 h99 h104 h110 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s25773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4142 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z911 u84 84),Z5395,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,(R Z6936 u80 80),Z1879,Z1879⟩,(R u40 Z2884 40)⟩,⟨⟨(R u76 Z185 76),(R Z4647 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1167 71),(R Z5689 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z7201 u80 80),Z2151,Z2151⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u1 Z395 1),Z5045,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,Z5800,Z1387,Z1387⟩,⟨(R Z2321 u61 61),(R (R Z7477 u80 80) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3547⟩,⟨⟨Z621,(R (R (R Z5164 u20 20) u84 84) u127 127),Z621,Z621⟩,⟨(R u65 Z1695 65),(R Z6762 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7752 u99 99) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z5457,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6978,Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨Z269,(R Z4730 u127 127),Z269,Z269⟩,⟨Z1224,Z5715,Z1224,Z1224⟩,⟨Z2207,(R Z7265 u99 99),Z2207,Z2207⟩,Z3359⟩,⟨⟨(R Z462 u12 12),(R (R Z5080 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5834 u117 117) u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7578,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3593⟩,⟨⟨Z683,(R (R Z5184 u20 20) u84 84),Z683,Z683⟩,⟨Z1746,(R Z6832 u99 99),Z1746,Z1746⟩,⟨Z2652,Z7804,Z2652,Z2652⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5506,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z7056,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4919 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5751 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z7303 u80 80),Z2243,Z2243⟩,Z3420⟩,⟨⟨(R Z514 u12 12),(R (R Z5108 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1490,(R Z5851 u127 127),Z1490,Z1490⟩,⟨Z2449,(R Z7630 u116 116),Z2449,Z2449⟩,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z5234 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R Z6868 u99 99),Z1787,Z1787⟩,⟨Z2680,(R Z7849 u116 116),Z2680,Z2680⟩,Z3833⟩⟩,⟨⟨⟨Z87,Z4527,Z87,Z87⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5586 u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z7114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u7 Z336 7),Z4999,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1343,(R Z5778 u127 127),Z1343,Z1343⟩,⟨Z2276,(R (R Z7421 u80 80) u116 116),Z2276,Z2276⟩,Z3470⟩,⟨⟨(R u76 Z580 76),(R (R Z5142 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1584 96),(R (R Z5871 u117 117) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2507,Z7701,Z2507,Z2507⟩,Z3692⟩,⟨⟨(R u65 Z845 65),(R (R Z5309 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1829 40),(R Z6894 u99 99),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2830,(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4162 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5400,Z915,Z915⟩,⟨Z1919,(R Z6942 u80 80),Z1919,Z1919⟩,(R u64 (R u40 Z2895 40) 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7232,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3320⟩,⟨⟨(R u65 Z418 65),(R Z5052 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5812 u117 117),Z1391,Z1391⟩,⟨(R u110 Z2330 110),Z7491,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3564⟩,⟨⟨Z646,(R (R (R Z5171 u20 20) u84 84) u127 127),Z646,Z646⟩,⟨Z1720,(R Z6772 u99 99),Z1720,Z1720⟩,⟨(R (R Z2610 u116 116) u122 122),Z7765,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4288,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5474,Z1023,Z1023⟩,⟨Z1977,Z7000,Z1977,Z1977⟩,(R u121 Z2956 121)⟩,⟨⟨Z295,(R (R Z4905 u20 20) u84 84),Z295,Z295⟩,⟨(R u57 Z1239 57),(R Z5724 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z7279,Z2213,Z2213⟩,Z3376⟩,⟨⟨Z476,(R (R Z5086 u20 20) u84 84),Z476,Z476⟩,⟨(R u96 Z1433 96),Z5838,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2402,Z7591,Z2402,Z2402⟩,Z3609⟩,⟨⟨Z705,(R (R (R Z5188 u20 20) u84 84) u117 117),Z705,Z705⟩,⟨Z1753,Z6845,Z1753,Z1753⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7821 u99 99) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R Z5531 u127 127),Z1088,Z1088⟩,⟨(R u40 Z2036 40),(R Z7061 u99 99),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z324 71),Z4945,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5758,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2248,Z7337,Z2248,Z2248⟩,Z3427⟩,⟨⟨Z519,(R (R Z5128 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5858 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z7646,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3661⟩,⟨⟨(R u71 Z751 71),(R Z5267 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R Z6881 u116 116),Z1791,Z1791⟩,(R Z2689 u20 20),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5663,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z7135 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z5011 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5783 u117 117),Z1358,Z1358⟩,⟨(R u76 Z2283 76),(R (R Z7446 u80 80) u99 99),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3498⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1637 96),(R Z6716 u80 80),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2522 57),(R Z7714 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z5325,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z6899 u116 116),Z1834,Z1834⟩,Z2846,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4182 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R Z5413 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1923 u117 117),(R Z6957 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4667,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5701 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2186 u122 122),Z7245,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R Z5056 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,(R Z5816 u127 127),Z1398,Z1398⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7540,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3570⟩,⟨⟨Z651,(R (R Z5175 u20 20) u84 84),Z651,Z651⟩,⟨Z1729,(R (R Z6786 u80 80) u99 99),Z1729,Z1729⟩,⟨Z2616,(R (R Z7780 u99 99) u116 116),Z2616,Z2616⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5487 u127 127),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z7020 u99 99) u116 116),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4910 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),(R Z5734 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,(R Z7290 u116 116),Z2228,Z2228⟩,Z3385⟩,⟨⟨(R u76 Z480 76),(R (R Z5092 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1458,(R Z5843 u117 117),Z1458,Z1458⟩,⟨Z2423,Z7596,Z2423,Z2423⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,(R Z6856 u99 99),Z1760,Z1760⟩,⟨Z2667,(R Z7829 u99 99),Z2667,Z2667⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4487,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5550 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z2047 40),(R Z7070 u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z328 71),Z4963,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1316,Z5766,Z1316,Z1316⟩,⟨Z2256,Z7359,Z2256,Z2256⟩,Z3443⟩,⟨⟨(R u76 Z526 76),(R (R Z5132 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1566,(R Z5862 u127 127),Z1566,Z1566⟩,⟨(R u64 (R u40 Z2462 40) 64),Z7661,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3671⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5284 u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1821,(R Z6886 u80 80),Z1821,Z1821⟩,(R (R Z2740 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5671 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R Z7168 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5022,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1373,(R Z5787 u127 127),Z1373,Z1373⟩,⟨(R u76 Z2287 76),(R (R Z7454 u80 80) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6733 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 Z2542 121),Z7722,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z873,(R Z5362 u127 127),Z873,Z873⟩,⟨Z1859,Z6919,Z1859,Z1859⟩,Z2858,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5417 u127 127),Z943,Z943⟩,⟨Z1931,Z6970,Z1931,Z1931⟩,(R u57 Z2939 57)⟩,⟨⟨Z262,(R Z4706 u127 127),Z262,Z262⟩,⟨Z1212,Z5705,Z1212,Z1212⟩,⟨Z2198,(R Z7255 u116 116),Z2198,Z2198⟩,Z3352⟩,⟨⟨Z436,(R (R (R Z5072 u20 20) u84 84) u127 127),Z436,Z436⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5821,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7554,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3585⟩,⟨⟨Z657,(R (R Z5180 u20 20) u84 84),Z657,Z657⟩,⟨Z1739,(R Z6811 u99 99),Z1739,Z1739⟩,⟨Z2625,Z7793,Z2625,Z2625⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R Z4356 u117 117),Z35,Z35⟩,⟨Z1070,Z5492,Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z7036 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4915 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u99 99),(R Z7297 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3412⟩,⟨⟨Z491,(R (R Z5099 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5847 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2434,(R (R Z7616 u99 99) u116 116),Z2434,Z2434⟩,Z3637⟩,⟨⟨(R u7 Z722 7),Z5215,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,(R Z6863 u99 99),Z1764,Z1764⟩,⟨Z2672,Z7837,Z2672,Z2672⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4510 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5571 u127 127),Z1114,Z1114⟩,⟨(R u40 Z2053 40),(R (R Z7075 u80 80) u99 99),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3071⟩,⟨⟨(R u71 Z332 71),Z4977,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5771,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u76 Z2272 76),(R (R Z7381 u99 99) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3454⟩,⟨⟨Z545,(R (R Z5136 u20 20) u84 84),Z545,Z545⟩,⟨(R Z1578 u32 32),(R Z5867 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u64 Z2473 64),(R Z7676 u116 116),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3679⟩,⟨⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1825 40),Z6890,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R Z2745 u61 61),Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4620 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),Z5678,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z7187,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5038 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1381,(R Z5795 u127 127),Z1381,Z1381⟩,⟨Z2310,(R (R Z7466 u80 80) u116 116),Z2310,Z2310⟩,Z3530⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5158 u20 20) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z6749 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z7741 u99 99),Z2576,Z2576⟩,Z3725⟩,⟨⟨Z899,Z5375,Z899,Z899⟩,⟨(R (R Z1868 u99 99) u116 116),Z6924,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R (R Z2875 u117 117) u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4148 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u84 84),(R Z5396 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1893,(R Z6937 u80 80),Z1893,Z1893⟩,Z2885⟩,⟨⟨(R Z190 u84 84),(R Z4648 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),Z5690,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7207,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u1 Z396 1),(R Z5046 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R Z5801 u127 127),Z1388,Z1388⟩,⟨(R u110 Z2322 110),(R (R Z7484 u80 80) u116 116),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3550⟩,⟨⟨Z625,(R (R Z5165 u20 20) u84 84),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z6764 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7753 u99 99),Z2596,Z2596⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z5462,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 Z1959 110),Z6991,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z270,(R Z4731 u127 127),Z270,Z270⟩,⟨(R u96 Z1228 96),(R Z5716 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2209,(R Z7274 u99 99),Z2209,Z2209⟩,Z3372⟩,⟨⟨(R u76 Z469 76),(R (R Z5081 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1427 96),Z5835,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7588,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3595⟩,⟨⟨(R u110 Z685 110),(R (R Z5185 u20 20) u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1749,Z6840,Z1749,Z1749⟩,⟨Z2657,(R Z7813 u116 116),Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5507 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z7058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R Z5752 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2244,(R (R Z7305 u80 80) u116 116),Z2244,Z2244⟩,Z3422⟩,⟨⟨(R Z515 u12 12),(R (R Z5113 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5852 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2450 u127 127),(R Z7632 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3647⟩,⟨⟨(R u71 Z746 71),(R Z5257 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z6872 u116 116),Z1788,Z1788⟩,⟨Z2683,(R Z7851 u116 116),Z2683,Z2683⟩,Z3835⟩⟩,⟨⟨⟨Z88,Z4528,Z88,Z88⟩,⟨Z1129,Z5656,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z7116 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u7 Z337 7),Z5000,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1346,(R Z5779 u117 117),Z1346,Z1346⟩,⟨(R u76 Z2277 76),(R (R Z7437 u80 80) u99 99),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3471⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1585 96),(R Z5872 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2509 57),Z7702,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3694⟩,⟨⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1830 40),Z6895,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2832,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4164 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z916 u84 84),Z5401,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1920 u117 117),(R Z6945 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u64 Z2896 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5697 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2173 110),(R Z7236 u116 116),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R (R Z5053 u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5813 u117 117) u127 127),Z1392,Z1392⟩,⟨Z2332,Z7493,Z2332,Z2332⟩,Z3566⟩,⟨⟨Z647,(R (R Z5172 u20 20) u84 84),Z647,Z647⟩,⟨Z1723,(R Z6777 u116 116),Z1723,Z1723⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7766 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4308,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z5479,Z1032,Z1032⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7009 u99 99),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2957 121)⟩,⟨⟨Z296,(R (R Z4906 u20 20) u84 84),Z296,Z296⟩,⟨(R u57 Z1242 57),Z5725,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R Z7281 u116 116),Z2216,Z2216⟩,Z3380⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1436 76),(R Z5839 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2407,Z7593,Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R Z6846 u116 116),Z1754,Z1754⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7822 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4478,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5540,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 Z2041 40),Z7064,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z325 71),Z4950,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5759,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2250,(R Z7341 u116 116),Z2250,Z2250⟩,Z3428⟩,⟨⟨(R u76 Z522 76),(R (R Z5129 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1499 u125 125),(R (R Z5859 u117 117) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R Z7650 u116 116),Z2454,Z2454⟩,Z3663⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5270,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1818,(R Z6883 u116 116),Z1818,Z1818⟩,(R Z2691 u20 20),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5665,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z7143 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5014,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1364,(R Z5784 u117 117),Z1364,Z1364⟩,⟨(R u76 Z2284 76),(R Z7450 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3500⟩,⟨⟨(R u76 Z588 76),(R (R Z5148 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6724 u99 99),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 Z2525 57),(R (R Z7716 u99 99) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3710⟩,⟨⟨(R u65 Z854 65),(R Z5326 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1835 40),Z6900,(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2848,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4183 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5414 u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z6958,Z1924,Z1924⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5702 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,(R Z7246 u116 116),Z2189,Z2189⟩,Z3328⟩,⟨⟨(R u65 Z428 65),(R (R Z5061 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5817,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7543,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3572⟩,⟨⟨Z652,(R (R Z5176 u20 20) u84 84),Z652,Z652⟩,⟨Z1732,(R (R Z6791 u80 80) u116 116),Z1732,Z1732⟩,⟨Z2619,Z7783,Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4342,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5488,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z7021 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z306 7),(R (R Z4912 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1254 57),Z5735,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2234,(R Z7292 u116 116),Z2234,Z2234⟩,Z3386⟩,⟨⟨(R u76 Z481 76),(R (R Z5093 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,Z5844,Z1461,Z1461⟩,⟨Z2425,(R Z7605 u99 99),Z2425,Z2425⟩,Z3632⟩,⟨⟨(R u7 Z716 7),Z5201,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z6859,Z1761,Z1761⟩,⟨Z2668,(R (R Z7830 u99 99) u116 116),Z2668,Z2668⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5557,Z1103,Z1103⟩,⟨(R u40 Z2048 40),(R Z7072 u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),Z4964,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R Z5767 u127 127),Z1322,Z1322⟩,⟨Z2259,(R Z7360 u116 116),Z2259,Z2259⟩,Z3445⟩,⟨⟨(R u76 Z529 76),(R (R Z5133 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1574 u32 32),(R Z5864 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u40 Z2463 40),(R Z7669 u99 99),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3674⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5285,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1822,Z6887,Z1822,Z1822⟩,(R (R Z2741 u54 54) u61 61),Z3864⟩⟩,⟨⟨⟨Z141,Z4595,Z141,Z141⟩,⟨(R u7 Z1146 7),Z5673,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z7172 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3231⟩,⟨⟨(R u71 Z361 71),Z5026,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z5788 u127 127),Z1375,Z1375⟩,⟨(R u76 Z2288 76),(R Z7457 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3506⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5154 u20 20) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6740,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2547 121),(R Z7728 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩,⟨⟨Z882,Z5366,Z882,Z882⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6920,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,(R (R Z2872 u117 117) u127 127),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5429,Z958,Z958⟩,⟨(R u40 Z1937 40),Z6974,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u57 Z2940 57)⟩,⟨⟨Z265,(R (R Z4720 u117 117) u127 127),Z265,Z265⟩,⟨(R u96 Z1217 96),(R Z5706 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2200,Z7256,Z2200,Z2200⟩,Z3353⟩,⟨⟨Z440,(R (R Z5076 u20 20) u84 84),Z440,Z440⟩,⟨(R u96 Z1421 96),(R Z5822 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7555 u116 116),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3586⟩,⟨⟨Z663,(R (R Z5181 u20 20) u84 84),Z663,Z663⟩,⟨Z1740,(R Z6816 u116 116),Z1740,Z1740⟩,⟨Z2632,(R Z7799 u99 99),Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5493 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z7037,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4916 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5742 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u99 99),(R Z7298 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3413⟩,⟨⟨Z493,(R (R (R Z5101 u20 20) u84 84) u127 127),Z493,Z493⟩,⟨Z1484,(R Z5848 u117 117),Z1484,Z1484⟩,⟨Z2438,(R Z7621 u116 116),Z2438,Z2438⟩,Z3641⟩,⟨⟨(R u7 Z723 7),Z5220,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z6865 u99 99),Z1767,Z1767⟩,⟨Z2674,(R Z7838 u116 116),Z2674,Z2674⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4511 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5575,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u40 Z2054 40),(R Z7078 u80 80),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u64 Z3077 64)⟩,⟨⟨(R u71 Z333 71),(R Z4978 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5772,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2273,(R Z7393 u116 116),Z2273,Z2273⟩,Z3456⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1580 96),(R Z5868 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z7683 u116 116),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),(R Z5297 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z6891,Z1826,Z1826⟩,Z2825,Z3880⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4622,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),(R Z5679 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z7191 u80 80),Z2131,Z2131⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z387,Z5039,Z387,Z387⟩,⟨Z1384,Z5796,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7470 u80 80) u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3531⟩,⟨⟨Z599,(R (R Z5159 u20 20) u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),Z6752,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7746 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z908,(R Z5381 u127 127),Z908,Z908⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z6925 u99 99),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,(R Z2876 u127 127),(R (R Z4130 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4154 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5397,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z6938 u80 80),Z1894,Z1894⟩,(R u64 (R u40 Z2886 40) 64)⟩,⟨⟨Z194,Z4649,Z194,Z194⟩,⟨(R u71 Z1171 71),Z5691,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7217,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u1 Z398 1),Z5048,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5806 u127 127),Z1389,Z1389⟩,⟨(R u110 Z2325 110),(R Z7485 u80 80),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3551⟩,⟨⟨Z631,(R (R Z5169 u20 20) u84 84),Z631,Z631⟩,⟨(R u65 Z1704 65),Z6767,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7757 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4275,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5463 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u110 Z1968 110),Z6998,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z271,(R Z4732 u127 127),Z271,Z271⟩,⟨(R Z1231 u84 84),Z5718,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,(R Z7275 u99 99),Z2210,Z2210⟩,Z3373⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1430 76),(R Z5836 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u110 Z2396 110),Z7589,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3596⟩,⟨⟨(R u110 Z696 110),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1750,(R Z6841 u99 99),Z1750,Z1750⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7819 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4414,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5508 u127 127),Z1079,Z1079⟩,⟨(R (R Z2024 u99 99) u104 104),Z7059,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z321 71),Z4930,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5754,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R Z7306 u80 80),Z2245,Z2245⟩,Z3424⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5853 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R Z7641 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3649⟩,⟨⟨(R u71 Z748 71),Z5261,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,Z6878,Z1789,Z1789⟩,⟨Z2687,(R Z7852 u116 116),Z2687,Z2687⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4555,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5661,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z7126 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5001 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1347,Z5780,Z1347,Z1347⟩,⟨(R u76 Z2278 76),(R Z7440 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3472⟩,⟨⟨(R u76 Z582 76),(R (R Z5145 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1591,Z6713,Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z7704,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1831 40),Z6897,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2834,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4170 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5402 u127 127),Z917,Z917⟩,⟨(R Z1921 u117 117),Z6955,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u40 Z2897 40)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5698 u117 117),Z1182,Z1182⟩,⟨Z2177,Z7239,Z2177,Z2177⟩,Z3322⟩,⟨⟨(R u65 Z422 65),Z5054,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5814,Z1393,Z1393⟩,⟨Z2336,Z7523,Z2336,Z2336⟩,Z3568⟩,⟨⟨Z649,(R (R Z5173 u20 20) u84 84),Z649,Z649⟩,⟨Z1724,(R Z6780 u80 80),Z1724,Z1724⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7767,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4311 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5481,Z1038,Z1038⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7012,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z2961 121)⟩,⟨⟨Z297,(R (R Z4907 u20 20) u84 84),Z297,Z297⟩,⟨(R u57 Z1244 57),(R Z5731 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2221,(R Z7288 u116 116),Z2221,Z2221⟩,Z3382⟩,⟨⟨(R u76 Z478 76),(R (R Z5088 u20 20) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5841,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2413,Z7594,Z2413,Z2413⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5190 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z6847,Z1757,Z1757⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7827 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4484,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5541 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z2042 40),(R Z7066 u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z326 71),(R Z4951 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5760 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2253,(R Z7351 u116 116),Z2253,Z2253⟩,Z3430⟩,⟨⟨(R u76 Z523 76),(R (R Z5130 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨(R u40 Z2459 40),Z7654,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3665⟩,⟨⟨(R Z780 u12 12),(R Z5276 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1819 40),Z6884,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2735,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5668 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z7145 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z342 7),Z5018,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5785 u117 117) u127 127),Z1369,Z1369⟩,⟨Z2285,(R (R Z7451 u80 80) u116 116),Z2285,Z2285⟩,Z3501⟩,⟨⟨(R u76 Z592 76),(R (R Z5150 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z6729 u116 116),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2535 121),(R Z7717 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩,⟨⟨(R u65 Z856 65),Z5338,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1836 40),Z6901,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2850,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4184 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),Z5415,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1925 40),Z6961,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5703 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2194,Z7247,Z2194,Z2194⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R (R Z5066 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5819 u117 117),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7544 u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3581⟩,⟨⟨Z653,(R (R (R Z5177 u20 20) u84 84) u127 127),Z653,Z653⟩,⟨Z1734,Z6808,Z1734,Z1734⟩,⟨Z2620,(R Z7785 u116 116),Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4343,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z5490 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z7023,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u7 Z309 7),(R (R Z4913 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),Z5736,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2236 u99 99),(R Z7294 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3388⟩,⟨⟨(R u76 Z482 76),(R (R Z5095 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5845,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,(R Z7612 u99 99),Z2428,Z2428⟩,Z3633⟩,⟨⟨(R u7 Z719 7),Z5206,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,Z6860,Z1762,Z1762⟩,⟨Z2669,(R Z7831 u99 99),Z2669,Z2669⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4500 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5558 u127 127),Z1105,Z1105⟩,⟨(R u40 Z2051 40),(R Z7073 u80 80),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z330 71),(R Z4965 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1328,Z5768,Z1328,Z1328⟩,⟨(R Z2264 u12 12),(R Z7370 u99 99),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3446⟩,⟨⟨Z531,(R (R (R Z5134 u20 20) u84 84) u117 117),Z531,Z531⟩,⟨(R Z1576 u32 32),(R (R Z5865 u117 117) u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u64 (R u40 Z2471 40) 64),(R (R Z7671 u99 99) u116 116),(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3675⟩,⟨⟨Z811,Z5292,Z811,Z811⟩,⟨(R u40 Z1823 40),Z6888,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R Z2743 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4596,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),(R Z5676 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z7173 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u71 Z363 71),Z5027,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5789,Z1378,Z1378⟩,⟨Z2289,(R (R Z7459 u80 80) u116 116),Z2289,Z2289⟩,Z3519⟩,⟨⟨(R u76 Z596 76),(R (R Z5155 u20 20) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R Z6741 u99 99),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7729,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨Z895,Z5371,Z895,Z895⟩,⟨(R (R Z1866 u99 99) u104 104),Z6922,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R (R Z2873 u117 117) u127 127),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5452,Z961,Z961⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6975 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨Z267,Z4724,Z267,Z267⟩,⟨(R u96 Z1222 96),(R Z5707 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2204,Z7261,Z2204,Z2204⟩,Z3355⟩,⟨⟨Z459,(R (R Z5077 u20 20) u84 84),Z459,Z459⟩,⟨(R u76 Z1423 76),Z5826,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7568,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3587⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1741,(R Z6822 u99 99),Z1741,Z1741⟩,⟨Z2635,(R Z7800 u99 99),Z2635,Z2635⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4366 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R Z5504 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z7051 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z5748 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2241 u99 99),(R Z7299 u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3415⟩,⟨⟨Z506,(R (R Z5103 u20 20) u84 84),Z506,Z506⟩,⟨Z1485,(R (R Z5849 u117 117) u127 127),Z1485,Z1485⟩,⟨Z2440,Z7622,Z2440,Z2440⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R Z5221 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z6866 u99 99),Z1770,Z1770⟩,⟨Z2677,Z7839,Z2677,Z2677⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4512 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5582 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u40 Z2055 40),(R Z7081 u80 80),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u64 Z3088 64)⟩,⟨⟨Z334,Z4993,Z334,Z334⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5773 u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2274,(R Z7397 u116 116),Z2274,Z2274⟩,Z3458⟩,⟨⟨(R u76 Z575 76),(R (R Z5138 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1581 96),(R Z5869 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u110 Z2481 110),Z7684,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z6892,Z1827,Z1827⟩,Z2826,Z3881⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4623,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1163 71),Z5685,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z7198 u80 80),Z2136,Z2136⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u1 Z389 1),Z5040,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,(R Z5798 u117 117),Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z7472 u80 80) u99 99) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3534⟩,⟨⟨Z609,(R (R Z5162 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7748 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z909,(R Z5389 u127 127),Z909,Z909⟩,⟨(R (R Z1870 u104 104) u116 116),Z6928,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4160 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),(R Z5399 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1897,(R (R Z6939 u80 80) u99 99),Z1897,Z1897⟩,(R u40 Z2888 40)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4650,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5692 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7220 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R Z5050 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5811 u117 117),Z1390,Z1390⟩,⟨(R u110 Z2326 110),(R (R Z7488 u80 80) u116 116),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3563⟩,⟨⟨Z644,(R (R Z5170 u20 20) u84 84),Z644,Z644⟩,⟨Z1712,Z6769,Z1712,Z1712⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7764 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4279,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5466,Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6999 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨Z294,(R (R Z4904 u20 20) u84 84),Z294,Z294⟩,⟨Z1235,Z5723,Z1235,Z1235⟩,⟨Z2212,(R (R Z7276 u99 99) u116 116),Z2212,Z2212⟩,Z3375⟩,⟨⟨Z472,(R (R Z5085 u20 20) u84 84),Z472,Z472⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5837 u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2401,(R Z7590 u99 99),Z2401,Z2401⟩,Z3606⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5187 u20 20) u84 84) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1752,Z6842,Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z7820 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4420 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z5530,Z1082,Z1082⟩,⟨(R u40 Z2035 40),Z7060,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z322 71),(R Z4936 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,(R Z5757 u117 117),Z1288,Z1288⟩,⟨Z2247,Z7322,Z2247,Z2247⟩,Z3425⟩,⟨⟨(R Z518 u12 12),(R (R Z5127 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5855,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z7644,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3651⟩,⟨⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z6879 u116 116),Z1790,Z1790⟩,(R Z2688 u20 20),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4556,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5662 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R Z7130 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),Z5005,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1349,(R Z5782 u127 127),Z1349,Z1349⟩,⟨(R u76 Z2281 76),(R Z7443 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3475⟩,⟨⟨(R u76 Z586 76),(R (R Z5146 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1605 u127 127),Z6715,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2518 57),(R Z7705 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6898,Z1833,Z1833⟩,Z2836,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4171 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R Z5407 u127 127),Z928,Z928⟩,⟨(R Z1922 u117 117),Z6956,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4666,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5700,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u110 Z2180 110),(R Z7241 u99 99),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3324⟩,⟨⟨(R u65 Z424 65),(R Z5055 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5815 u127 127),Z1394,Z1394⟩,⟨(R Z2347 u125 125),(R Z7539 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3569⟩,⟨⟨Z650,(R (R (R Z5174 u20 20) u84 84) u117 117),Z650,Z650⟩,⟨Z1726,(R Z6783 u80 80),Z1726,Z1726⟩,⟨Z2613,(R Z7768 u116 116),Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1041,Z5486,Z1041,Z1041⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7014 u116 116),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2962 121)⟩,⟨⟨Z298,(R (R Z4909 u20 20) u84 84),Z298,Z298⟩,⟨(R u57 Z1248 57),Z5732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z7289,Z2222,Z2222⟩,Z3384⟩,⟨⟨(R u76 Z479 76),(R (R Z5091 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,(R Z5842 u127 127),Z1447,Z1447⟩,⟨Z2422,(R Z7595 u116 116),Z2422,Z2422⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R Z6849 u99 99),Z1759,Z1759⟩,⟨(R Z2665 u99 99),(R (R Z7828 u99 99) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4486,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5549,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 Z2044 40),Z7067,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z327 71),Z4961,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5761,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2254,(R Z7355 u99 99),Z2254,Z2254⟩,Z3441⟩,⟨⟨(R u76 Z525 76),(R (R Z5131 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1564,(R Z5861 u127 127),Z1564,Z1564⟩,⟨Z2461,Z7656,Z2461,Z2461⟩,Z3670⟩,⟨⟨(R Z782 u32 32),Z5283,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1820,Z6885,Z1820,Z1820⟩,Z2738,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4588 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5670,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R (R Z7156 u99 99) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5020 u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1372,Z5786,Z1372,Z1372⟩,⟨(R u76 Z2286 76),(R Z7452 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3503⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5151 u20 20) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6732,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2541 121),(R Z7721 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z864,(R Z5339 u127 127),Z864,Z864⟩,⟨(R u40 Z1837 40),(R Z6915 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2857,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z5416 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1928 40),(R Z6969 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨Z247,(R Z4672 u127 127),Z247,Z247⟩,⟨(R u96 Z1210 96),(R (R Z5704 u117 117) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2196,Z7254,Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R (R Z5071 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5820,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z7550 u99 99) u116 116),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3583⟩,⟨⟨Z654,(R (R Z5178 u20 20) u84 84),Z654,Z654⟩,⟨Z1735,Z6810,Z1735,Z1735⟩,⟨Z2623,(R Z7792 u116 116),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4344,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5491,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z7032 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4914 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),(R Z5737 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u99 99),(R Z7295 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3390⟩,⟨⟨Z483,(R (R Z5097 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5846 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2432,(R Z7615 u99 99),Z2432,Z2432⟩,Z3635⟩,⟨⟨(R u7 Z720 7),(R Z5207 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z6861 u116 116),Z1763,Z1763⟩,⟨Z2671,(R (R Z7832 u99 99) u116 116),Z2671,Z2671⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,⟨(R u40 Z2052 40),(R Z7074 u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z331 71),Z4976,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5770 u117 117),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2267 u12 12),(R Z7375 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3451⟩,⟨⟨Z535,(R (R Z5135 u20 20) u84 84),Z535,Z535⟩,⟨(R Z1577 u32 32),Z5866,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u40 Z2472 40),Z7674,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R Z5294 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1824 40),Z6889,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z2744 u54 54) u61 61),Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4618 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),Z5677,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z7186 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z366 71),Z5036,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z5794,Z1379,Z1379⟩,⟨Z2295,(R (R Z7461 u80 80) u99 99),Z2295,Z2295⟩,Z3524⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z6746 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7731,Z2560,Z2560⟩,Z3722⟩,⟨⟨Z897,(R Z5372 u127 127),Z897,Z897⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6923,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R Z2874 u117 117),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5453 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u110 Z1955 110),Z6976,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2945 57)⟩,⟨⟨Z268,(R Z4728 u127 127),Z268,Z268⟩,⟨(R u96 Z1223 96),Z5710,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2206,(R Z7263 u116 116),Z2206,Z2206⟩,Z3357⟩,⟨⟨(R Z461 u12 12),(R (R Z5079 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1424,(R Z5827 u127 127),Z1424,Z1424⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7572,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3589⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R Z6827 u116 116),Z1744,Z1744⟩,⟨Z2637,(R (R Z7801 u99 99) u116 116),Z2637,Z2637⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4368 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),(R (R Z5505 u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),Z7055,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4918 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5749 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z7300 u80 80) u99 99),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z512,(R (R Z5106 u20 20) u84 84),Z512,Z512⟩,⟨Z1487,Z5850,Z1487,Z1487⟩,⟨(R Z2448 u127 127),(R Z7628 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3644⟩,⟨⟨(R u71 Z742 71),Z5233,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R (R Z6867 u99 99) u116 116),Z1773,Z1773⟩,⟨Z2678,(R Z7842 u116 116),Z2678,Z2678⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5584,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z7097,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u7 Z335 7),Z4997,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z7413 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3469⟩,⟨⟨(R u76 Z576 76),(R (R Z5141 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1582 96),(R (R Z5870 u117 117) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7687 u116 116),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z6893,Z1828,Z1828⟩,Z2827,Z3882⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4636 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1165 71),(R Z5686 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R (R Z7200 u80 80) u116 116),Z2145,Z2145⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u1 Z392 1),(R Z5041 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,Z5799,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7475 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z620,(R (R Z5163 u20 20) u84 84),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z6757 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7751 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3732⟩,⟨⟨Z910,Z5390,Z910,Z910⟩,⟨Z1871,(R Z6934 u80 80),Z1871,Z1871⟩,Z2878,(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25773 ok25773)
