import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s17509 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1053952271081603136) (lf 548883) (lf 548883)) (lf 175926223028256) (lf 893021) (lf 10469408796)) (node (node (lf 101715631349911) (lf 116556286312532) (lf 101715631349911) (lf 101715631349911)) (lf 14027448519) (lf 3473717) (lf 426024)) (node (node (lf 55528894275619) (lf 1044946171204288524) (lf 55528894275619) (lf 55528894275619)) (lf 6376087639) (lf 3359091) (lf 981879282807078956)) (node (node (lf 12819226795) (lf 8560289158177139441734) (lf 12819226795) (lf 12819226795)) (lf 130857655943338) (lf 15704342535) (lf 14227767348))) (node (node (node (lf 9887797112474236461066) (lf 1026940568519524416) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1630279) (lf 3178765) (lf 981870486714056732)) (node (node (lf 1286173) (lf 125352379449430) (lf 1286173) (lf 1286173)) (lf 14027432137) (lf 3522881) (lf 13422362664)) (node (node (lf 57727649128487) (lf 8560181050895361425440) (lf 57727649128487) (lf 57727649128487)) (lf 7181492323) (lf 3473789) (lf 8412670155297269645356)) (node (lf 3959857203) (lf 1076488969238724782) (lf 8412490000317058220056) (lf 8412553067204515938358))) (node (node (node (lf 2214731785) (lf 13422477384) (lf 2214731785) (lf 2214731785)) (lf 14027399367) (lf 3211543) (lf 954848888681562140)) (node (node (lf 6375612447) (lf 128658296356966) (lf 6375612447) (lf 6375612447)) (lf 52232641372183) (lf 3375445) (lf 1035953265466703912)) (node (node (lf 102266259734699) (lf 855785095410728998) (lf 102266259734699) (lf 102266259734699)) (lf 61029942616103) (lf 981879282806915083) (lf 128654404042796)) (node (lf 9076653869361651925158) (lf 1007667) (lf 8634103130781108699160) (lf 954863182332723254))) (node (node (node (lf 46732801187861) (lf 1026932871938097228) (lf 46732801187861) (lf 46732801187861)) (lf 128657491869899) (lf 3227941) (lf 1053928082765594652)) (node (node (lf 35736342732825) (lf 1044926379994693640) (lf 35736342732825) (lf 35736342732825)) (lf 122610245001371) (lf 3440993) (lf 1026915279751774252)) (node (node (lf 11812577450) (lf 118760007991358) (lf 11812577450) (lf 11812577450)) (lf 57731273269289) (lf 112155286831115) (lf 524340)) (node (lf 102816283967642) (lf 2023543) (lf 774704901304713244) (lf 109963645616186)))) (node (node (node (node (lf 319495) (lf 1026932871938015296) (lf 319495) (lf 319495)) (lf 5570617411) (lf 3195139) (lf 819740899860201500)) (node (node (lf 101165808427158) (lf 8634103163766457532500) (lf 101165808427158) (lf 101165808427158)) (lf 14966972619) (lf 3522871) (lf 1035927976698888232)) (node (node (lf 55528894341157) (lf 792724797103849492) (lf 55528894341157) (lf 55528894341157)) (lf 14967062734) (lf 3408249) (lf 11543248940)) (node (node (lf 16040583343) (lf 1044957173837004894) (lf 16040583343) (lf 16040583343)) (lf 7315742765) (lf 702645107438092312) (lf 1026940568519524404))) (node (node (node (lf 1302673) (lf 125352379449408) (lf 1302673) (lf 1302673)) (lf 98531217785703672605851654) (lf 3293453) (lf 85769960554524)) (node (node (lf 10478164982626875818004) (lf 983126) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 5839167571) (lf 3227975) (lf 1026932871938015272)) (node (node (lf 57727112224777) (lf 1044926379994693668) (lf 57727112224777) (lf 57727112224777)) (lf 15772475619) (lf 83568655269899) (lf 1026915279752052780)) (node (lf 12483739827) (lf 1958065) (lf 10200973336) (lf 954863182198341686))) (node (node (node (lf 5436088337) (lf 8634103157169387765832) (lf 5436088337) (lf 5436088337)) (lf 1663051) (lf 3162395) (lf 1026906483659030556)) (node (node (lf 6375596055) (lf 12349038604) (lf 6375596055) (lf 6375596055)) (lf 14564360392) (lf 3490133) (lf 126451891093544)) (node (node (lf 26941055131685) (lf 118759605190694) (lf 26941055131685) (lf 26941055131685)) (lf 9076870068535266394310) (lf 112155286732811) (lf 954863182198259764)) (node (lf 1515702) (lf 111830139851395718072385586) (lf 10201530392) (lf 12214517814))) (node (node (node (lf 84023517438318590189256710) (lf 8634058123372137234508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12249124504285601153036) (lf 3244331) (lf 94562295316520)) (node (node (lf 4362346513) (lf 114361557975048) (lf 4362346513) (lf 4362346513)) (lf 120410617757850) (lf 3424613) (lf 819749694476828716)) (node (node (lf 3288719403) (lf 1044943977549987910) (lf 3288719403) (lf 3288719403)) (lf 66527500509225) (lf 954875276826345483) (lf 954875276826345524)) (node (lf 35738356244511) (lf 7986798647) (lf 8412490002516081475612) (lf 116560715481146)))) (node (node (node (node (lf 9740205143287027277830) (lf 13690830912) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1679561) (lf 3514795) (lf 100066027552796)) (node (node (lf 85232590831888008332066826) (lf 1035944470581657684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040845519) (lf 3522875) (lf 125351036977192)) (node (node (lf 15436464295) (lf 118759605059606) (lf 15436464295) (lf 15436464295)) (lf 14966964382) (lf 3506553) (lf 7822338316140471222316)) (node (lf 35737416572945) (lf 1957999) (lf 8412417942723020161048) (lf 14630469684))) (node (node (node (lf 1695903) (lf 15704342592) (lf 1695903) (lf 1695903)) (lf 126457663258823) (lf 3244303) (lf 900805695434719260)) (node (node (lf 10738704538) (lf 1053962167626055770) (lf 10738704538) (lf 10738704538)) (lf 14698586323) (lf 3162443) (lf 116554004594728)) (node (node (lf 58827831877675) (lf 127555697704996) (lf 58827831877675) (lf 58827831877675)) (lf 13134604257418583777378) (lf 981870486713761803) (lf 8634058105779951190060)) (node (lf 1499191) (lf 1712305) (lf 8412553050711841521688) (lf 12214337590))) (node (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 120410416455883) (lf 3293467) (lf 10469687324)) (node (node (lf 12819112095) (lf 96760244633608) (lf 12819112095) (lf 12819112095)) (lf 1794139) (lf 3359067) (lf 983080)) (node (node (lf 59926672416805) (lf 972886382303821862) (lf 59926672416805) (lf 59926672416805)) (lf 9076870068535266164902) (lf 918834384642424839) (lf 12214255668)) (node (lf 11585104751532957909034) (lf 1859795) (lf 85766202261532) (lf 125356540198966))) (node (node (node (lf 12215107735) (lf 1026932873280389196) (lf 12215107735) (lf 12215107735)) (lf 1695823) (lf 3457325) (lf 1026915279751708712)) (node (node (lf 88521290514584) (lf 999907975236206600) (lf 88521290514584) (lf 88521290514584)) (lf 6241869853) (lf 3457383) (lf 8043600165833586163756)) (node (node (lf 3154468903) (lf 122060287705182) (lf 3154468903) (lf 3154468903)) (lf 128108541542600) (lf 13690830859) (lf 1035940071326974004)) (node (lf 105015911309487) (lf 1693419988264583272) (lf 819740897712701468) (lf 8486529196882861523002)))) (node (node (node (node (lf 352267) (lf 1053958868151468096) (lf 352267) (lf 352267)) (lf 15369674957) (lf 3211529) (lf 900805692213428252)) (node (node (lf 120409073901723) (lf 14228062292) (lf 120409073901723) (lf 120409073901723)) (lf 5436448841) (lf 3375425) (lf 524328)) (node (node (lf 26940786663461) (lf 936836688792289312) (lf 26940786663461) (lf 26940786663461)) (lf 193520221159456) (lf 3375485) (lf 918828890037256236)) (node (lf 11879686289) (lf 16040943847) (lf 819738698689347608) (lf 128650914381876))) (node (node (node (lf 1140957193) (lf 8634031099575349706824) (lf 1140957193) (lf 1140957193)) (lf 44535120453641) (lf 3178773) (lf 8412634117704157593628)) (node (node (lf 1310877) (lf 126459138850916) (lf 1310877) (lf 1310877)) (lf 1531287651155091476) (lf 3539277) (lf 128649974693928)) (node (node (lf 102816082665643) (lf 1044957166320730148) (lf 102816082665643) (lf 102816082665643)) (lf 13134604257418583777316) (lf 94561490010123) (lf 1026915281094344748)) (node (lf 11437512780695877238806) (lf 974931) (lf 1053925882802470936) (lf 918834385313693750))) (node (node (node (lf 29139004465171) (lf 8412670172889455689804) (lf 29139004465171) (lf 29139004465171)) (lf 119860593524939) (lf 3522845) (lf 1026906485001322524)) (node (node (lf 14966579355) (lf 12348325896) (lf 14966579355) (lf 14966579355)) (lf 104576584825608357357895706) (lf 3318163) (lf 918828887084269612)) (node (node (lf 11068532859376786292772) (lf 8781650069469870669862) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 57731273498697) (lf 918836583665713163) (lf 116553870213172)) (node (lf 102816351084699) (lf 991349) (lf 1026906483658653724) (lf 900822184887844922))) (node (node (node (lf 18143619768329) (lf 128656551526476) (lf 18143619768329) (lf 18143619768329)) (lf 6375989319) (lf 3244337) (lf 11543085096)) (node (node (lf 2617548835) (lf 1044957166320730120) (lf 2617548835) (lf 2617548835)) (lf 6241820749) (lf 3285391) (lf 100067101294636)) (node (node (lf 11879702699) (lf 972891882009526342) (lf 11879702699) (lf 11879702699)) (lf 131407411765419) (lf 1026940568519524363) (lf 981901273039798324)) (node (lf 105015844126878) (lf 1007707) (lf 85767678754844) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13422362688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1441187619047604256) (lf 1711434936395595868) (lf 819740898383806492)) (node (node (lf 119307817394327) (lf 14227783764) (lf 119307817394327) (lf 119307817394327)) (lf 14966989007) (lf 3506485) (lf 100059853537320)) (node (node (lf 29140078370853) (lf 127557845188620) (lf 29140078370853) (lf 29140078370853)) (lf 6376054863) (lf 3391859) (lf 1026915279751872556)) (node (node (lf 16040452267) (lf 8781650087062056714310) (lf 16040452267) (lf 16040452267)) (lf 129207784521898) (lf 15704342539) (lf 119852807929908))) (node (node (node (lf 9887797121270329483274) (lf 14630469696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 47833655337027) (lf 3195149) (lf 1026906483658850332)) (node (node (lf 18143888236565) (lf 15301640278) (lf 18143888236565) (lf 18143888236565)) (lf 14027432081) (lf 3547567) (lf 954875276826345512)) (node (node (lf 57727112241161) (lf 1044953871544025120) (lf 57727112241161) (lf 57727112241161)) (lf 7181459523) (lf 3506557) (lf 8634031084182186917932)) (node (lf 3557187603) (lf 1958121) (lf 94568200896536) (lf 102266795671606))) (node (node (node (lf 3288473609) (lf 8634058121173113978952) (lf 3288473609) (lf 3288473609)) (lf 14564270279) (lf 3227927) (lf 8486457122796149047324)) (node (node (lf 4228112411) (lf 15436021862) (lf 4228112411) (lf 4228112411)) (lf 12618104422856248672326) (lf 3391829) (lf 125352379449384)) (node (node (lf 128654538801323) (lf 891813892429758502) (lf 128654538801323) (lf 128654538801323)) (lf 57731273252903) (lf 1026915279751708683) (lf 11543707692)) (node (lf 9076626847213796245654) (lf 811091) (lf 125354526933016) (lf 8412670160794827784246))) (node (node (node (lf 10182981046451145187346) (lf 1053954470104973388) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1679437) (lf 3309861) (lf 128653330300956)) (node (node (lf 2214830105) (lf 101166881308680) (lf 2214830105) (lf 2214830105)) (lf 122060489244874) (lf 3490145) (lf 1053936877918650412)) (node (node (lf 1417386) (lf 1044939579503476798) (lf 1417386) (lf 1417386)) (lf 66527500738633) (lf 116553870213131) (lf 918844280247222324)) (node (lf 1564735) (lf 8121147495) (lf 6715389547731715719196) (lf 8633995063081749282874)))) (node (node (node (node (lf 581639) (lf 1035940071326974016) (lf 581639) (lf 581639)) (lf 11880144581317376917571) (lf 3260675) (lf 8043600157037493141532)) (node (node (lf 1269787) (lf 1026937271326900308) (lf 1269787) (lf 1269787)) (lf 16040714443) (lf 3359035) (lf 1026922976333217832)) (node (node (lf 10773348923201055662114) (lf 101166210138132) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 122610177917086) (lf 3424633) (lf 7527172396562072010796)) (node (node (lf 1450033) (lf 8781695136252470034526) (lf 1450033) (lf 1450033)) (lf 7315693645) (lf 702645108243398680) (lf 1035947767908483124))) (node (node (node (lf 1433745) (lf 15301640256) (lf 1433745) (lf 1433745)) (lf 13826064583) (lf 3326221) (lf 10469507100)) (node (node (lf 10478164982626875817996) (lf 8634103167064992415834) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6107603027) (lf 3260743) (lf 1035940071326973992)) (node (node (lf 57727649128457) (lf 101166881308708) (lf 57727649128457) (lf 57727649128457)) (lf 1876069) (lf 774704900767711243) (lf 94566053756972)) (node (lf 1387172460461703204) (lf 1908945) (lf 819738699360550936) (lf 100061330014262))) (node (node (node (lf 5436219409) (lf 1026930674257133640) (lf 5436219409) (lf 5436219409)) (lf 58829979623499) (lf 3195163) (lf 1035913683047989276)) (node (node (lf 6375858207) (lf 14496522252) (lf 6375858207) (lf 6375858207)) (lf 14564360344) (lf 3539285) (lf 15435874344)) (node (node (lf 26941055131661) (lf 999900283486847014) (lf 26941055131661) (lf 26941055131661)) (lf 9076870068535266394278) (lf 116553870114827) (lf 100061329932340)) (node (lf 12416630936) (lf 2023651) (lf 774704900767809564) (lf 8634058111277509328950))) (node (node (node (lf 100066162573463) (lf 981896877006602316) (lf 100066162573463) (lf 100066162573463)) (lf 12249124504285802504204) (lf 3309867) (lf 918828887084204072)) (node (node (lf 87045020344130017658339344) (lf 14497021960) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 761947) (lf 3457381) (lf 7527091331768779194412)) (node (node (lf 3288719399) (lf 1071965575314260038) (lf 3288719399) (lf 3288719399)) (lf 15638257893) (lf 981896874993221643) (lf 112155958018100)) (node (lf 35738356211759) (lf 7986667575) (lf 8633850931400998748188) (lf 1026922976333447226)))) (node (node (node (node (lf 9740205152083120300038) (lf 116554004594752) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15369674953) (lf 3547567) (lf 7822257242551085383708)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 8781650092566125297862) (lf 3277119) (lf 126450682822696)) (node (node (lf 15436529831) (lf 1044936278686892054) (lf 15436529831) (lf 15436529831)) (lf 6376005665) (lf 3539321) (lf 8043699245025388494892)) (node (lf 91880723694654925561987088) (lf 61030076833839) (lf 8486204919017992585240) (lf 125352379449396))) (node (node (node (lf 1695919) (lf 983104) (lf 1695919) (lf 1695919)) (lf 15436726471) (lf 3260687) (lf 109961632350236)) (node (node (lf 10738704538) (lf 128657491050586) (lf 10738704538) (lf 10738704538)) (lf 1744981) (lf 3391821) (lf 981901273039798312)) (node (node (lf 58827831894059) (lf 118760543928356) (lf 58827831894059) (lf 58827831894059)) (lf 107598678076773038304280612) (lf 10469212171) (lf 981879284820557868)) (node (lf 30239992635415) (lf 130857454665904) (lf 918817891968090136) (lf 8043681236124437119030))) (node (node (node (lf 1543675923) (lf 1053952272021405768) (lf 1543675923) (lf 1543675923)) (lf 129206509478091) (lf 3391773) (lf 8634058096983858167836)) (node (node (lf 14966595743) (lf 101165807435784) (lf 14966595743) (lf 14966595743)) (lf 52232909840411) (lf 3391835) (lf 819749693805723692)) (node (node (lf 59926672416781) (lf 8191246172719034187814) (lf 59926672416781) (lf 59926672416781)) (lf 9076870067985174806694) (lf 918834384642424843) (lf 1026922976333217844)) (node (lf 11585104751532957909018) (lf 1859763) (lf 918820090991149084) (lf 126456051843126))) (node (node (node (lf 1253401) (lf 125358016593996) (lf 1253401) (lf 1253401)) (lf 6376005711) (lf 3522861) (lf 1035922479140667432)) (node (node (lf 88521290514576) (lf 118761215098888) (lf 88521290514576) (lf 88521290514576)) (lf 761941) (lf 3441003) (lf 8412535047308448284716)) (node (node (lf 4228243499) (lf 127557845844072) (lf 4228243499) (lf 4228243499)) (lf 1925227) (lf 1026937269984591883) (lf 1053954470104891444)) (node (lf 105015911309471) (lf 206716307161204) (lf 85766202359836) (lf 8634103149472806371386)))) (node (node (node (node (lf 614411) (lf 14227767360) (lf 614411) (lf 614411)) (lf 1745101) (lf 3227913) (lf 918820090991345692)) (node (node (lf 102265185861787) (lf 14630469718) (lf 102265185861787) (lf 102265185861787)) (lf 5436416017) (lf 3408193) (lf 1026930672914726952)) (node (node (lf 22542605918217) (lf 828753601639006240) (lf 22542605918217) (lf 22542605918217)) (lf 6913040483) (lf 3391869) (lf 112161729380396)) (node (lf 97318457409680) (lf 16040943823) (lf 83567179005976) (lf 15704342580))) (node (node (node (lf 2214731789) (lf 954873080219074632) (lf 2214731789) (lf 2214731789)) (lf 57729259986953) (lf 3195157) (lf 8633995046589074866204)) (node (node (lf 2214846491) (lf 1053967665184194660) (lf 2214846491) (lf 2214846491)) (lf 14497259730) (lf 3178833) (lf 8053768232)) (node (node (lf 129204361732267) (lf 828755801064947750) (lf 129204361732267) (lf 129204361732267)) (lf 15571132642) (lf 837764092583575563) (lf 125355869110316)) (node (lf 101717107957927) (lf 974899) (lf 10201071640) (lf 8043699250522946633782))) (node (node (node (lf 46732801122323) (lf 8634031101774372962380) (lf 46732801122323) (lf 46732801122323)) (lf 128656686547147) (lf 3178785) (lf 125354795368476)) (node (node (lf 14966579351) (lf 127550328438792) (lf 14966579351) (lf 14966579351)) (lf 104576584816600607743361050) (lf 3342687) (lf 954857684640104492)) (node (node (lf 11068532857727317475340) (lf 118759605272624) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 57731273498665) (lf 954865381221548043) (lf 5771886644)) (node (lf 104466155454634) (lf 958565) (lf 1053928081825529884) (lf 1026922976333267002))) (node (node (node (lf 18143619751945) (lf 13691191372) (lf 18143619751945) (lf 18143619751945)) (lf 7449731143) (lf 3326257) (lf 112155286732840)) (node (node (lf 2885984291) (lf 101166210138124) (lf 2885984291) (lf 2885984291)) (lf 6241820701) (lf 3309935) (lf 8412553061706957799468)) (node (node (lf 11879702695) (lf 8191291226307494019142) (lf 11879702695) (lf 11879702695)) (lf 129207851638955) (lf 15301640199) (lf 1026937269984591924)) (node (lf 105015575691422) (lf 1007675) (lf 1026906483658752028) (lf 12483231802))))) (node (node (node (node (node (lf 73735) (lf 954875276826345536) (lf 73735) (lf 73735)) (lf 175926222913568) (lf 3162371) (lf 7527091322972686172188)) (node (node (lf 119309428007063) (lf 8412697198885266473044) (lf 119309428007063) (lf 119309428007063)) (lf 16040730831) (lf 3522869) (lf 918834384642424872)) (node (node (lf 55528357437477) (lf 91262015537172) (lf 55528357437477) (lf 55528357437477)) (lf 6376054815) (lf 3252619) (lf 1053936877918748716)) (node (node (lf 12819226791) (lf 1044953874765250640) (lf 12819226791) (lf 12819226791)) (lf 7315742821) (lf 983047) (lf 125351037157428))) (node (node (node (lf 253969) (lf 1035953265466703936) (lf 253969) (lf 253969)) (lf 56630687899719) (lf 3244301) (lf 1035913683047809052)) (node (node (lf 15944730714125) (lf 15435874390) (lf 15944730714125) (lf 15944730714125)) (lf 941365585509941392) (lf 3457347) (lf 112155958018088)) (node (node (lf 26940786647049) (lf 792724797103849508) (lf 26940786647049) (lf 26940786647049)) (lf 15504023779) (lf 3539325) (lf 116559775957036)) (node (lf 3959873587) (lf 16040927441) (lf 819738698689445912) (lf 900819985864589366))) (node (node (node (lf 5435957257) (lf 119860189937736) (lf 5435957257) (lf 5435957257)) (lf 14564335817) (lf 3277079) (lf 8634031075386093895708)) (node (node (lf 6375596059) (lf 15704457322) (lf 6375596059) (lf 6375596059)) (lf 12618104419007622332438) (lf 3424597) (lf 15301640232)) (node (node (lf 128655344124075) (lf 909828290939273254) (lf 128655344124075) (lf 128655344124075)) (lf 61029808136231) (lf 1053936877918584843) (lf 100059853537332)) (node (lf 9076653869361651826838) (lf 811059) (lf 126454038577176) (lf 116560447045686))) (node (node (node (lf 47832447000599) (lf 13690912844) (lf 47832447000599) (lf 47832447000599)) (lf 44535388921869) (lf 3522857) (lf 10469965852)) (node (node (lf 4362346525) (lf 1044931877552914440) (lf 4362346525) (lf 4362346525)) (lf 122060489244826) (lf 3514795) (lf 94566053478444)) (node (node (lf 1441965) (lf 936857586492899398) (lf 1441965) (lf 1441965)) (lf 66527500738601) (lf 524299) (lf 954873077803057204)) (node (lf 35738356244535) (lf 8121147479) (lf 7379472334386467536924) (lf 112162668904506)))) (node (node (node (node (lf 40134926082057) (lf 1053954470104891456) (lf 40134926082057) (lf 40134926082057)) (lf 14295867593) (lf 3416479) (lf 8412535038512355262492)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 3391803) (lf 1053944574500093992)) (node (node (lf 56628540153895) (lf 14497021972) (lf 56628540153895) (lf 56628540153895)) (lf 14967062686) (lf 3449251) (lf 8633977040986658373676)) (node (lf 35737416622121) (lf 7315693613) (lf 6715317487938654404632) (lf 1053962166686400564))) (node (node (node (lf 1695889) (lf 15435874368) (lf 1695889) (lf 1695889)) (lf 126457663258823) (lf 3162383) (lf 7822320292945868685340)) (node (node (lf 10478164980977407000588) (lf 125358956118106) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 6107619411) (lf 3342663) (lf 1053954470104891432)) (node (node (lf 10920940892388331913224) (lf 1044931877552914468) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 59930162520101) (lf 837755296490422283) (lf 11543429164)) (node (lf 1387172460461703188) (lf 1908913) (lf 7527091320773662916632) (lf 981884780365217846))) (node (node (node (lf 11879587985) (lf 125357748158536) (lf 11879587985) (lf 11879587985)) (lf 99739700883462732043010058) (lf 3244315) (lf 1053928081825906716)) (node (node (lf 10805829787) (lf 2416082952) (lf 10805829787) (lf 10805829787)) (lf 14564262040) (lf 3359063) (lf 128650914381864)) (node (node (lf 24741897609229) (lf 1044936279760633894) (lf 24741897609229) (lf 24741897609229)) (lf 8781695141208057757862) (lf 119852807651339) (lf 981884780365135924)) (node (lf 1515672) (lf 2023635) (lf 85765396955164) (lf 119858981978166))) (node (node (node (lf 10604445847) (lf 119860458373196) (lf 10604445847) (lf 10604445847)) (lf 14027432139) (lf 3326251) (lf 94563771711528)) (node (node (lf 88521357631641) (lf 127555697704968) (lf 88521357631641) (lf 88521357631641)) (lf 6241869909) (lf 3506533) (lf 7822239236948668891180)) (node (node (lf 4228259887) (lf 118761215950928) (lf 4228259887) (lf 4228259887)) (lf 15638257865) (lf 1026932871938015243) (lf 981896874993221684)) (node (lf 35738356211743) (lf 16577781943) (lf 774704905868115996) (lf 12482953274)))) (node (node (node (node (lf 106507) (lf 1026937269984591936) (lf 106507) (lf 106507)) (lf 1745097) (lf 3383707) (lf 8633913981795782049820)) (node (node (lf 120407194837147) (lf 1053958869091172436) (lf 120407194837147) (lf 120407194837147)) (lf 1712209) (lf 3326271) (lf 128649974513704)) (node (node (lf 126456052433063) (lf 828753601236353050) (lf 126456052433063) (lf 126456052433063)) (lf 193520355475536) (lf 3187075) (lf 8412634126500250615852)) (node (lf 11215841098488869093392) (lf 1648378493627121710) (lf 8633778871607937433624) (lf 15301640244))) (node (node (node (lf 113261375897744) (lf 8633995070778330677320) (lf 113261375897744) (lf 113261375897744)) (lf 1646665) (lf 3293455) (lf 7822338307344378200092)) (node (node (lf 10738704538) (lf 14630715482) (lf 10738704538) (lf 10738704538)) (lf 1531287651155091538) (lf 3457357) (lf 1053958868151468072)) (node (node (lf 90067113590792198824411146) (lf 1044943972181000228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13134604255219359170596) (lf 3489988619) (lf 119858310889516)) (node (lf 11437512784544503578662) (lf 1007735) (lf 83568655597592) (lf 109963377180726))) (node (node (node (lf 1812111379) (lf 128656283091016) (lf 1812111379) (lf 1812111379)) (lf 129207314784459) (lf 3440925) (lf 119857237147676)) (node (node (lf 10671579287) (lf 91262015537160) (lf 10671579287) (lf 10671579287)) (lf 104576584825608357357961290) (lf 3440987) (lf 837764092583641132)) (node (node (lf 59926403915789) (lf 1044953871946678310) (lf 59926403915789) (lf 59926403915789)) (lf 1908841) (lf 1026920777309929479) (lf 12482723892)) (node (lf 11585104749883086422042) (lf 1728691) (lf 954848888546983964) (lf 128655075131446))) (node (node (node (lf 18143619768341) (lf 126457528238156) (lf 18143619768341) (lf 18143619768341)) (lf 5302214727) (lf 3178801) (lf 1053936877918584872)) (node (node (lf 88521290481808) (lf 999913472794427400) (lf 88521290481808) (lf 88521290481808)) (lf 761933) (lf 3457387) (lf 8633895976193365557292)) (node (node (lf 7449468971) (lf 1044957171689521246) (lf 7449468971) (lf 7449468971)) (lf 109412288176133265261609034) (lf 14227767307) (lf 13690830900)) (node (lf 105015844192430) (lf 206716307144808) (lf 900805692213329948) (lf 125356808634426)))) (node (node (node (node (lf 42334217805837) (lf 125351037157440) (lf 42334217805837) (lf 42334217805837)) (lf 1876173) (lf 3293449) (lf 954848888547180572)) (node (node (lf 119857371906203) (lf 1035953265466703958) (lf 119857371906203) (lf 119857371906203)) (lf 12396576851988690042896) (lf 3440961) (lf 1035937872303685672)) (node (node (lf 57727112241189) (lf 118759605141536) (lf 57727112241189) (lf 57727112241189)) (lf 7181475939) (lf 3416479) (lf 954857684774584364)) (node (lf 1466419) (lf 16040943791) (lf 1026904284635398168) (lf 983092))) (node (node (node (lf 3288473613) (lf 116561655005256) (lf 3288473613) (lf 3288473613)) (lf 57729796874249) (lf 3227925) (lf 918820093944234012)) (node (node (lf 2214846487) (lf 128658162139236) (lf 2214846487) (lf 2214846487)) (lf 52232641470487) (lf 3244369) (lf 704552)) (node (node (lf 129205167038635) (lf 828759099599880230) (lf 129205167038635) (lf 129205167038635)) (lf 1892455) (lf 918828887084204043) (lf 126455380754476)) (node (lf 105015642841255) (lf 1007715) (lf 112160387203096) (lf 8412634131997808754742))) (node (node (node (lf 29139004497941) (lf 954875279242330188) (lf 29139004497941) (lf 29139004497941)) (lf 1053962173398221003) (lf 3244321) (lf 8634112140179386712092)) (node (node (lf 14966841503) (lf 792724797103849480) (lf 14966841503) (lf 14966841503)) (lf 104576584825607806998102042) (lf 3375457) (lf 94563771777068)) (node (node (lf 11068532859376786243596) (lf 1044936280431722544) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 66527500755017) (lf 981886979388424203) (lf 125351036977204)) (node (lf 104466155454618) (lf 958549) (lf 85769960357916) (lf 12482773050))) (node (node (node (lf 1261025489527685128) (lf 1026937269984608340) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 7449862223) (lf 3391797) (lf 119852807651368)) (node (node (lf 3422871587) (lf 14497021964) (lf 3422871587) (lf 3422871587)) (lf 6241755165) (lf 3342703) (lf 8633913990591875072044)) (node (node (lf 12819243183) (lf 999917877820375110) (lf 12819243183) (lf 12819243183)) (lf 130857656139978) (lf 15301640203) (lf 1035944469373550644)) (node (lf 35738356162593) (lf 1007725) (lf 1035913683047710748) (lf 918844280247222336))))) (node (node (node (node (node (lf 188423) (lf 112155958018112) (lf 188423) (lf 188423)) (lf 5033746499) (lf 3187075) (lf 7822239228152575868956)) (node (node (lf 119309428072601) (lf 119860995244116) (lf 119309428072601) (lf 119309428072601)) (lf 13893198023) (lf 3359031) (lf 1026920777309929512)) (node (node (lf 55528894308389) (lf 96760244764692) (lf 55528894308389) (lf 55528894308389)) (lf 12913148743045081579550) (lf 3375481) (lf 94566053576748)) (node (node (lf 16040452263) (lf 8560289163674697580624) (lf 16040452263) (lf 16040452263)) (lf 7315742797) (lf 983051) (lf 704564))) (node (node (node (lf 81605370723245044590002182) (lf 1053967664244621376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 98530627489893313900199942) (lf 3260685) (lf 1053928081825726492)) (node (node (lf 18143888187405) (lf 15704342614) (lf 18143888187405) (lf 18143888187405)) (lf 1728595) (lf 3162439) (lf 981896874993221672)) (node (node (lf 57727649128485) (lf 101166210138148) (lf 57727649128485) (lf 57727649128485)) (lf 15772459235) (lf 3383707) (lf 981879282807259180)) (node (lf 12550856883) (lf 1958097) (lf 83567179104280) (lf 918834384642506806))) (node (node (node (lf 3288604689) (lf 8486529204579442917448) (lf 3288604689) (lf 3288604689)) (lf 15638143177) (lf 3490073) (lf 116558702215196)) (node (node (lf 4228112407) (lf 87969184874508) (lf 4228112407) (lf 4228112407)) (lf 119311307448473) (lf 3473749) (lf 1053968763756265512)) (node (node (lf 1417261) (lf 936849888703545382) (lf 1417261) (lf 1417261)) (lf 108203214755541699262988326) (lf 102258474123275) (lf 918834384642424884)) (node (lf 9076653868811560468630) (lf 679987) (lf 128653061865496) (lf 981884780365398070))) (node (node (node (lf 84022336846697872777953286) (lf 8412697194487219961932) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12249124504285802504266) (lf 3195179) (lf 837764092583575592)) (node (node (lf 4362346521) (lf 108863999754248) (lf 4362346521) (lf 4362346521)) (lf 122060489179290) (lf 3391845) (lf 11543150636)) (node (node (lf 1433647) (lf 118760544862278) (lf 1433647) (lf 1433647)) (lf 57731139051561) (lf 13422362631) (lf 13422362676)) (node (lf 35738356244527) (lf 8121147447) (lf 7527046286976412385308) (lf 8486457139288823463994)))) (node (node (node (node (lf 9740061028098951421958) (lf 112158239719488) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 15369609417) (lf 3449251) (lf 8633895967397272535068)) (node (node (lf 85231410240267290920763402) (lf 8634112170965712289876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16040714439) (lf 3440955) (lf 12482723880)) (node (node (lf 12215238823) (lf 828753600967917590) (lf 12215238823) (lf 12215238823)) (lf 122610177917086) (lf 3473785) (lf 109962706092076)) (node (lf 35737416605737) (lf 7315497005) (lf 702645109048705048) (lf 119854821228596))) (node (node (node (lf 1433759) (lf 128650914381888) (lf 1433759) (lf 1433759)) (lf 15436677319) (lf 3211535) (lf 8633977032190565351452)) (node (node (lf 10478164982626875768844) (lf 126458467762266) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 5839151171) (lf 3457353) (lf 13690830888)) (node (node (lf 1400875) (lf 14497021988) (lf 1400875) (lf 1400875)) (lf 59930430971941) (lf 954848888546885643) (lf 8412697176895033917484)) (node (lf 1387172460461588500) (lf 15638077617) (lf 8412535036313332006936) (lf 1026920777310011446))) (node (node (node (lf 14027071633) (lf 1035937873511891016) (lf 14027071633) (lf 14027071633)) (lf 99740291233317385788735498) (lf 3277083) (lf 85769960734748)) (node (node (lf 10805829783) (lf 91262015406088) (lf 10805829783) (lf 10805829783)) (lf 119311240331416) (lf 3490135) (lf 15704342568)) (node (node (lf 26941055082509) (lf 1071957877524906022) (lf 26941055082509) (lf 26941055082509)) (lf 9076843046387410583718) (lf 425995) (lf 1026920777309929524)) (node (lf 1531963) (lf 2023603) (lf 819740897712603164) (lf 8634103147273783115830))) (node (node (node (lf 100066162573463) (lf 8634103159368411021388) (lf 100066162573463) (lf 100066162573463)) (lf 13960323274) (lf 3391789) (lf 981879282806915112)) (node (node (lf 88521223381137) (lf 118760543928328) (lf 88521223381137) (lf 88521223381137)) (lf 6241869901) (lf 3539301) (lf 819749695953223724)) (node (node (lf 7449485359) (lf 1044949475108126800) (lf 7449485359) (lf 7449485359)) (lf 15638241481) (lf 13690830855) (lf 1026932871938015284)) (node (lf 11732412989545260630046) (lf 1693419988264583272) (lf 94568469331996) (lf 119859250413626)))) (node (node (node (node (lf 221195) (lf 1035944469373550656) (lf 221195) (lf 221195)) (lf 1876169) (lf 3178761) (lf 102265050841116)) (node (node (lf 120409073885339) (lf 128657088397396) (lf 120409073885339) (lf 120409073885339)) (lf 5436465225) (lf 3350935) (lf 8053588008)) (node (node (lf 126456052433063) (lf 101165807468576) (lf 126456052433063) (lf 126456052433063)) (lf 193520355475488) (lf 3219847) (lf 8633995055385167888428)) (node (lf 11879702701) (lf 1648378493358686254) (lf 85772107743256) (lf 15435874356))) (node (node (node (lf 1187857) (lf 112163608428616) (lf 1187857) (lf 1187857)) (lf 57729796874311) (lf 3326223) (lf 918820091662532636)) (node (node (lf 1286298) (lf 1035953266674679908) (lf 1286298) (lf 1286298)) (lf 12544308438262509879316) (lf 3490125) (lf 14227767336)) (node (node (lf 90068884478223274941366282) (lf 127557845188644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13134604257418382426148) (lf 116553870016523) (lf 8634103141776224976940)) (node (lf 11437512784544503578646) (lf 974947) (lf 1026904284635594776) (lf 7822338321638029361206))) (node (node (node (lf 5570224147) (lf 13422755912) (lf 5570224147) (lf 5570224147)) (lf 129207314800843) (lf 3490077) (lf 8634103132980131954716)) (node (node (lf 12819095707) (lf 96760244764680) (lf 12819095707) (lf 12819095707)) (lf 104576584825608357357961242) (lf 3490139) (lf 94562295382060)) (node (node (lf 11068262641749675245580) (lf 8560289140584953397286) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 66527500755045) (lf 1026920777309929483) (lf 112155286831156)) (node (lf 105015911211163) (lf 135255098540210) (lf 85767678656540) (lf 12214796342))) (node (node (node (lf 13745439023113) (lf 1053954471044661324) (lf 13745439023113) (lf 13745439023113)) (lf 6375989323) (lf 3211569) (lf 94566053412904)) (node (node (lf 88521156264080) (lf 127557845188616) (lf 88521156264080) (lf 88521156264080)) (lf 761885) (lf 3211631) (lf 819749698234925100)) (node (node (lf 7449600047) (lf 1071984267011932264) (lf 7449600047) (lf 7449600047)) (lf 109412288167125515646877738) (lf 704523) (lf 116554004594740)) (node (lf 105015844192414) (lf 1007723) (lf 954848888547082268) (lf 126456320278586)))) (node (node (node (node (lf 9887652997286160605194) (lf 704576) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1876181) (lf 3326217) (lf 85767678853148)) (node (node (lf 119859250970779) (lf 1053967664244621398) (lf 119859250970779) (lf 119859250970779)) (lf 14027448525) (lf 3506497) (lf 109959216431144)) (node (node (lf 26940786663433) (lf 1044936279357980704) (lf 26940786663433) (lf 26940786663433)) (lf 6778806339) (lf 3441021) (lf 8043735273822407524396)) (node (lf 3691421747) (lf 131407411994831) (lf 10200875032) (lf 837769590544482358))) (node (node (node (lf 5435957261) (lf 1053952271081717832) (lf 5435957261) (lf 5435957261)) (lf 1477237857751474246) (lf 3162391) (lf 112160655638556)) (node (node (lf 4228128799) (lf 15301804132) (lf 4228128799) (lf 4228128799)) (lf 47834326425623) (lf 3342673) (lf 14630469672)) (node (node (lf 129205167055019) (lf 8560081975002093977638) (lf 129205167055019) (lf 129205167055019)) (lf 61029942616135) (lf 954857684640038923) (lf 1053936878858616876)) (node (lf 7010591510958326464662) (lf 1007699) (lf 8634031073187070640152) (lf 112162400469046))) (node (node (node (lf 46732801155093) (lf 116561923440716) (lf 46732801155093) (lf 46732801155093)) (lf 128657491853515) (lf 3178789) (lf 126454307012636)) (node (node (lf 1318945) (lf 101166210138120) (lf 1318945) (lf 1318945)) (lf 122610245066955) (lf 3408225) (lf 981879282806980652)) (node (node (lf 11812577450) (lf 1044953872617766960) (lf 11812577450) (lf 11812577450)) (lf 66527500754985) (lf 12482723851) (lf 8053588020)) (node (lf 104466155389082) (lf 958517) (lf 10469310492) (lf 8633977048683239768122))) (node (node (node (lf 1261025489527668744) (lf 1035944469373567060) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 14027448523) (lf 3424565) (lf 8053489704)) (node (node (lf 29139809902627) (lf 127555697704972) (lf 29139809902627) (lf 29139809902627)) (lf 1826911) (lf 3482023) (lf 102266124582956)) (node (node (lf 11745452199) (lf 1044953874094161990) (lf 11745452199) (lf 11745452199)) (lf 130857656139946) (lf 15435874315) (lf 116556286296116)) (node (lf 175926223028272) (lf 1007709) (lf 85769960456220) (lf 954873077803057216))))))
set_option maxRecDepth 524288 in
private def p17509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29360c080348887001c2214a4b81f6053409a413782d203ec0a4813680e303540384a49850e08b2523c1d71379291618d833294870aa415b40ad88b202b2520c19f090a06aa51fc4c90a3528f6175831694770ac415d49d5870a275251cc4c309ce0cc451bc3c3056928d617c82689467025c05b4a31894a13d41bb4a2f812e28b612a82e8945704f40f04a29943a0ada513c32706f9289612a82e29447115c28d4a2189be0c5250fc09705c928762648a1b8a220fca50cc18103f1280e17b8a02942f0ac417149f1832e27c24e8c2ed13a128564f1820085bb0ab416e4a1380c202b225cc4b908e6056a508c1e30401283e09e837e941b115422c850b1417100c1da83f2941304f40ed4a07834207524eac01b00322752502c9e107e527fe4ff84549407005c00a8a0181ca02aa26ac9eb09aa27fe28583f293ab0c741bb49d185560b6a4e1c243045526ae194837c933705f40cd490185060c42293c3af120114960be89c28a4727b4010452185d6102a28fc1a703c1147606e851c88c303ec09b8461021514760c489aa887b10f421245178892024228ac1a103a1000e22280028a1b0a041524231851e08c2282c9b3066d140e20184a1040114060c481fa88cf05a40a480fb08ce04da230c46108d1071625b851a837f06fc1e781c489ff00544e844fd87ce2752009c0050025003e002800e80230014008437787ee0dda1bac3f706e90b761fc82dc85b30fe416c42d587f20b5219ac3db06690cde1ed8336811f005c0474023802a008a09bc019026d024600b80908453002c114401f802a007a113c00b044d01a6003806880cf001c033424d80360932010c015004106b61ef81ac835f0f7c0d742b987ba0ae215bc3dd056d06ae1ef81aa849f006c12741d187f6074216dc3f905b50b5e1fc82d689f70fe44cd41d587f607520e9c3fb03a50fd61ec83f4856b0f7415a433987b60ce2198c3db06610cce1ed833289d3143427444e58a3a1402259c51d096511be28e846e88a7147422944618a0a118221ec505087912c628a8502880b145420244a38a2a12c2250c4a3094112462518490890b128c2424473894611ca232c4a308c91166251845889c7139427144d789ca135a267c4e5099d132627284c8896f139425b445789ca115a105c4ff041513d627f84f489e313fc27844b589fe12d2257c4ff095d13ae27f84ea8793149c1e44497892e13f226dc49709b512fe24b84be89b3136427d446389b2118a204c5170811100e29284028a37148c20145018a36100a252c5210805102e28f8402879314041e4420b894a082a001c40b000510262048002880b101400149fd817627f24ebc3df13ad27ae1fc89ea93fb005c02a80a3011d27ee240847189fe11c24fcc0d30621112628a8448807b005401e814f003d27ce06c89f293ef041c4d0443383060e82013c433004d27d615689a493e70144141803493a32744011442d894e105a203c027080e10b24f8c1990069110e013844300d110d6013843509b213ec1cb4437886e009a25ec41b0979140e216802689f3147428183c888f3106c23c449389f2124a4e7c003004e273c204446b89b211aa256c497095927464e88026885f10bc01349ef93c608124f6c41b084927ae17582ad06020b5a4f4c17d03f104d600c813493cf063c102448d8a3a1232215c4bf092e10aa4f2c281045510a623584d90851278e285849c8b7f16fc02e805f0c8916fe2df80610b290fc61f889e18806142428e851a8823104426449cb93720c5a269c51d09a5122e4e5848a8a17143428549df886a009a261c51d098527761ef80750359276e1ef81a1035927660ff8415882a122a4ebc1a103551036206840293ab0f640d081d30916149c28383f088bb117420dc505083511de1ef81ab09760fc2233c46708ee0652211c5170845146628c819493470f2420189a30a01274e28b846693a310b428a8420886310c401344a98a0a12a223bc51708ed110e2218505086110fe28a843e8913003c0138489082d113e27c844e8897145c22544a78a2a129a4e7c517085d10ee28b843a8a33009c23a84898a2a10b20fbc519080507d60fb802f03e9104e20984888823104428849cd87c60d741f749c5938a122a25dc50908fb147423e440f8a16103c24e81fe8933062c0ff4407880e12ec14e4415882a12624e5c41509320802243c527090d27260728200938f037c05949b1835a11fe20189b108fd0fce1ec83f2836f01940db44c58a1a1312223c411088d130626084d18a4e13424e2c5270a0d270e026819a899b149c26649c18286077a4dfc50d08fd26f60c08140937705fc0a149b98a16143427049b787ba0aa415a48f391e608dc477430b805200b4185444589f211124dac3db067226ce20184e91363143428f49af850e08aa4d6c28904c126ae148803481ef034c18540f181ee00a407849a9805e03ca186c28704b10c2618680310611269e136827f04b1265620181ff0a36147424d440d8a3e103c23f851b081a14244ca49a585de0fe4125838705aa100c26889a38a4e14624d0c3d907e20ccc4cfc50909cf1474273499d82b2100c23884ff0a41266e17582d693330f641f383f2932f0f644cac3f3077606aa4c9c3fb034a07940e8499182fe045a4c7c2eb07f20c0415682d4931b0a644c643ef87b20fba4c6c225047d) (ReplayFast.packedGroup 6 0xf0c595487596a228cc43d863f10ea0f8c03083f30a12130c521886496a30c941b5833a969f03944f74a37967a04bc1248775070e0fdc1ee851b099228dc5184b4d84fe096a15bc483090a132420183bf056d2bf6097824915fa223457c889696370f7c5024aab870e2aaa57ecafd025e28cc1248b1b15f2198c5a5c061118a2c865388b2096372bf459e8a3304922c6c45d889f1626195a58dc12f1636018445f83f707be29c450283f3070e14244308abd85522af258dc639070e2c6a5a4c28704b51e663c98af90f312d1e1c284e49347067c15689a2968b069c0f981da94bf092452f4b4387ee0c741c28b4193660cca59fc19f15012cf604d825115b2026459e437587ee0c741c28374967b27c40b0455f95ae157a59dc9db035a067c3d046c186d20d743604b3987ce1f2257fcaff0c452cde01881fa966b03942ca49b9862e26e41f74b3387b20f6c3c94b3183ca2c32597c3e514092cae1fb83dd147d28862698a20964f022c5034ab5956a0fd2585c3ad02c92bd602f81ac8137026c585812f043a2c9c5958af5165d27be4f783f295eb0f7c1248af504920aac1ef8af1156a0fcc1f288a2965f0924596c3df15e222fa595c21d025e0f7c1248af111592c9e04d88b3112e08745934b2981162742593c2ab118a2c9645e8ab507ea0d9436740ed81da00d257ec12f04922bf2591c3f706420f8c27c8b0094d30f7c534409d81aa0272590c3f3163f142423e84c315e513064c784c114852c7654083f493ff27fc0544b1b87ee0f7c57884e51462196428483b707e52c6628483f4962f022c0544a3f947e0ada58ac10d03712aae1908a3091e723cc5554a5f8ec21e443008a5f0f0d27de1b289f693c708144f183ee96270aa458944dd89a2137252fc0e514bd2bf63bf8afc81372c5404d4a29855228a258aca33028b05140bc8164962326e41fa4afb93720c6204dc09b05ca0f4457d812f04921e0444b8b0507be2bd257dc09b05ca0f441538b1115f62c141ee812f04922bc445188bf1626196a57dc12f04922c141ee8afa9623026c17282a70f36198c0308b10962701845144b11914e2314514c3e514512c3e0728b0d942a2662585c12f0f361dfc1248af1043a1e52584c9bf03591dfe1ec83dd0efd2c1e066803494630fdc5184af595e2223204dcaf501352c160b28b03875a0cea580c50907dd2bfe07185b695fb1e6c57dcaf10f29060e0c183b295eb094457a4af987b62bc257acaf915e902a607280a88b17039c2c5409b828a00bc04d4af98332059257bc04b0a312bd609c809900692bc61fb838515e12bce15b83c703592bc618e8a30815b0f7403080ac93c327841fa4aef87ce1d42576c793070a1e62575c9990ea12ba61fb879a949f03945274ae7819a03ca506c3d9141913f61fd84fc958f0d5c56342c587ca0b1252dc385152905f60be8a5a8bb303642ec4a55870a2952521c2f314852b9601c802295c705fc0a04ae182862b7e019825a95bb025c1734adb812e2b6617283d503c12b5e00b8019140d2b56148818300692b4e14689c282b704240ad4ad1812e27b2567c35b020a0e34522417b82f60452559c327067525e606e830e858b0aa416248f392f223ca555c8f712f32acc4bc49ed85620b922f0c03913da003a2ecc2891555172e2e585d90bc2041c2f445d9820604142fd45cb8b96176408485cc959b013407a4acb827a057a564c38b06612b1e1f1831b15320fba562c2ed05560ad2561c4c309be0c62560c509157f0bb41558abc949f293c18c4abd89860ad250dc2050632138c24f44cf81920b0403442c38586133c50d403b814e00ec010443d807610f255dc50f07e92ae60988992882310441fa4ab787ca0fca55ac411056912ee1f784bb03592ace11c823b13092ac604b8aa494e70bb4539497992f208f44bf48e588220fba470c31d070a0cca1a8c8e511c10d361a883cb069908fe28784af047d10f6053843c955f10444db4aad84aa0df2555c2e1061d07460f381d09503142453ec47d0355262e08389d693072a041fa443d804210f403148f9847208dc47c495985e60ad24abca7d035511e623c819492a7260c4ab8953067e25624c1c98b13020d044c1498b86860d144c548e582322392554c09701652a9e08f811b12550dee1bc837b06912a960d381dc95470e7c1948348954301340794a9f819605dc0f74a9d800e03244ef4a9b942a0fd21bac4a509ea0dd254cc50909ce0cc254bc3e307dd2a4e1c58a92952b0c741984a7187720eec5384a9386c60cc2526c0d114992a461338a8f896e13b2546c25304dd2a2e1c68105031e057223fc3df08fd2a2620589bf03552a1e1ec82f714092a1652783169507092c4c74a818a1211f44ed4a7f835a121428983f294fb13ac2404a7b833e01740d64a79833e06b2056c0ad080529de081847f88fe275a53ac31d066529ce15582b6836f0fac0db4a71856e29be0d684cb890a132a536c3fb09c9298e2428a6294d70fcc209c4130a2529a60d089b094cf28fc15a4a6587b20fbc28484e709ca0ef41994a638a260fba530c17f022105561ef847d09ca05540d74a5f931e0c0426984df062d101600480f90809297600d82770961296e0268a5981a200d252bc99f07dd295618e833694a70f64528c9e1133111b624b846c897b12f414e49ed93da007a527c4e30a35)) (q (ReplayFast.packedGroup 6 0x92407d840b0a162ad457c812f07be102c2858403158626643084ab593321f4254bc2f505ee186a447cad1111e0f7c408862b10560bf451b8b4306ca1a62447cad1111d2a3e4fb85d2911f223c52fc2f505ee18fa520c2f510e5223e07d81a707be0fdc12484e50936223c57c812f03b6078c43a81fe911f03ec1fb83df09ca126c32d80e5040a214e0c581648983016c568888f16662d241fb82490eea1e743b086010f2a0bf41ba8af908060e440978adf10ba0f3c1e981a709821d444298796815b0f7c520405b80b602b444b49b3831e26524d1c88705de217a38fc2eb0e3d127617589a2881f103c1f740ad815a127402d89b3015a297c443824905d60e141fb83df09af146c26b898f1105295e1c28a571529297e02d888c93a7062c54749b380b61e02450c38d09c919a608481070cd1196617682f910cd147e4d98a9489ef0bb417c876c8983043c1a9425d85e60f74459879b0e8223141fc838d04b9016e056805b093b087412f405b815a016c45988c505e60aac59244518bda2dac32c440d89d2127207dc387070a21ca047c3e31635016e047805a81370aac533408f843a02b412f405b81361304056824901f6103417983f707ba016c45f8743165a0e14084812f081607dc4df84d116ca27443eb808b0a3d016e15582f307ee0f740e784f7070a0dd457c8b53081607dc0ba805b0a16134416a89d104fa0314047845109b223041cb44f787ee0f7439d838903ee2c6c26883b707ce274451887d1011604bc28f440d85e60fdc1ee88b5115a1cd41c2825d8212103207dc2f307ee0f741e187950f221e7457c88a103ee04bc0d384d11651026e0568a5f01f60bcc04d816281f70fdc1ee824904ba09c407d88bf116a21c4176840b09d22a5c52a40fb839e03ec55a413580be2c8207dc147070a0bcc1fb83dd15f2102c1ba89bf0a1605d4460839709ee274c09a80fb132d2ad61ee88ad10e60aac4d283011145297e05687950f221e7417682ab0d020d9455a44c196d2297c056824909812dae0848b428983018445a84c111512da656c8a5e96a70fdc1ee8b5296bb0e243814b299652078252fc0ad05f6028452f4a6f87be2a2215cca6f05712bc608386789423037c50844f5833e0fa41e443c3870a0e2437040ad878602b427a8af10c8d13d6056881b015a0f0c12484f516b912660f18498950f0bdc27244f587be225c392889907ee0e2417b80e5080612942058a870942121427a850b076e08141bb8149132d2d76056878084070d9435b40ad815a087410141c3834e0fb40e14b179486207a533c3dd14cd080e58b88c5162e080c1e18249117e2d742ff85ed02120e141fb83dd05e6131258bc20307862c5c578866296b3042459fcb3f13312a06084819f15020fca58bc20307862d6458b4b5d95b604bc1798af896b30e141fb82f310712d2e2738a54962f196c578c09715b60b941ea818091430f743a883e705e62812262c4a509d629520c0c1dd0302050a101c3c30406131456c88c4898b0f0c10182fb07ba09245a584c515e204bc1fb83dd05f60e142018459081613a40308b57162d131603083f705f60f7439c83890816131452188a096a70e1420589bf098a2bca5a5c3c304062b6617d8b528407080c3cd4a8f81be0812101c20315d20bec1ee8795070a102c2858aeb0f39080e574876105f60f741248795070a2bc4201812f0942116456c808b034e04bc0ed81e305f61b9c0728a010296080a429c3e907b60d5c1f8463584d22a3c19b40ad96b22b6c05682f30c6a0bdc056cb5915b602b432380ad112e02b45ac83c307ee1e0442f8725070e00741ef840308b22d7440d40ad96b22b6c056866307862d6456d80ad10a62d4433283f70bde0e241ee865f07c62812429c3c316b22b6c05688530bda0fdc124863d16961962429cadb10a52d9e0848b65833e06aa429c3f710a52d5e0848a5496970e1c1ee851b08162bc425b84e904d205360a68a54815b0f0c0568b4b04922ba45ab40ad96b20f0c5b283f716a621ec1c38743003a02b40458ad8962f2b6458b87068e2b0e1438a4b6587862d8c1fb83dd0dce146c25b824916c21dd25b1c389070e1b625b0c01d04d12d7e028819a96bb2b640458a00948329042014b5b96b60e341c5871696b71cdc1c7886e8e2b0e241c3871496b30f0c5704b5787ba1b8c3b9838f16ab007428d84b704d12d4e0308b20967b0bcc59e4b2b86aa0eca1e1c3c314662cac59ec2f70c8d2cae17983c295fb0bcc17b863585ea18d257dc0e50a052b0e25080e510ea0812555c0e504092a5e08386d0946f041c34c48c186ae2a5a44ac387070a2022447c387070a1dba42ec4a101ca21740ed43c38786058a42ec16103c62172438c387070a21c243ac18b02bd21760c5820290a7198441cc3dd0a36281426483b9056919861c383850c710f0e59e8afd078604bc5198b510cc2206444a885b0c8a223c072821710720a6457d89cc8cc3092433083df10a62174555889090a70f7c1fb824910be0e1c5558a31076e2a1c32146618efe1da4555877c87872bf459e8a3307861e6c43a88770cc20184417821701ca214c14c8ac3057121d657e83c30f3628cc3318b5102ca0eb419d83d105ca022c418806111820f8c4ff43c395fa2cf451b812f146609245a88875070e0f0c32f83dd15550f0e1ee80611462) (ReplayFast.packedGroup 6 0x28dc44c82f30f3a04242624a37871a0e1439f474d871a0f6c3a6878d821228da3a6c78d14a21d3255dc4eb1575267e4cf83f495130e341c2872294eb0fbc4cfc99f14e9299e0cf8af4936304244d849c185e60bac44340b3811602ca4d8caf10dcd268e084818f02b11c7e179871e8a3f025c4e08a1e89df0fdc28f447388e613ba472c2f305d61de2458c3f907ee1cc23ccc95714e91e3e1fc83f711551e0e0848a888e2b1c545ad44c587ee0f7426244d587ca135222cc0e715090ee610e845907711dce1fb88c488b3025c22c818107aa1c6617487138512096a26bc3e511ca26da22cc09708b20b9a1dcc21d043e131c1dc877f0dc6135c3c7878d165e1e0a26bc21f043a0ee43c084c70ee50ee610e83b909ae22d20c3c187021d1c460cf89b089af087c26383df11621c643cc43b9843a135c388821f098e1c4c1ef89a113460ee450249a38e2626845334711843e221a26bc21d09ae087c2638a950135135e4d1821f0e220fe41ef84c7112e092c26b49a3843e217a263c2f3134512d614c82b504ce12d426347118e220e3c1c387228e23216c1c487108ee7026c371cb630ee61b8a584c70f06ba1cf24d0c3f7134128de505848503560f041dd8a048e2728dc1c383890e2526260cf83e7036926160c781fe92472614491831313112bb61f383e30fa506fe03681be95cf0f64272478d87f20fdc3c64ae185120c4256fc79106021e1a568c3d913c11dce1c787728edb0bd4175876c93630f7c4d848b187f20fdc4584a0b8a26282a563c2f505d61eea561c2b115a2025c4e0c2e9051227041884a95952a0e1c1c4871a952b1d041c78878951f0fe40fb84d1060227ac5428a4b8116271a3ccc87b118a07dc12584d10f3128861808a21131d1c66525838707121c62525c73f071e21da51bc731071e21a2518c103035526ee4dd81de93ff0d3c1a589e3851e08aa4e0c02f01ba27024d0c3f91165265e0818b6492330f9c58d409b87f2026a44ac4e50b03126c102445995b608745704409829e06ba12fc2f705ea18ea105c3e5163505364d08509078a29f2080c3bb12ad008e011825e80b71d041c688bc8047008c3cd802300b6225410f88c505620b9456886631062022c12480e5029a017451d825b005a09fc5738879117a171c163885504160a640808918829b0bdc05489ff029a115218fc3df08aa11644df8403078206b2054c2f70151088e1c68ac6815b0e34056420b9062231445e86630b06160442a80e505ee0d8c1fa85090a1e1444289845309c612840548a01062e0c644e4820500b200fc065827302da10bc20488a7063e0abc111820a91830ab416a48a585ea0bac433486b85d60bd4435488f91e6215a056c10901591e664c788a88e0f04240838676801b003403f46d794a21d4233dc2eb0f2106060c081e08c6f00cc59b462987b22812011c02304bf225412f462185ea1efa2ffc2eb05ea21b218ac299062917b61b189a08bd30f9444d45e587c60f9445244b785d618821f8c3d907e111b607289e288a30f4c0ed442989d20cda1c8c1050cf50dd600e8a00839f0bdc314414d87762c22011c023043e016a011c05b0722008c568866480470bdc01140fb935e0d32011c05b15a203ec15882e5072205341ef846d096e0834011863108a20d9c2ee40239066092415882e504c6022c0e7838507be0fdc205851b06ea2be4274845702ea28045278a55007e04245258429004512de236838500b62b4407d82b105ca0e440a683df07ee12dc2f68109098912de02d82b115a20b94236831d070a03ec1c8814d049212dc4078707003a042431a44b780b60ac456882e501f60e440a682b105ca022c447446d872222fa0a6c08b04921b9456185ff0f261d7c5768b3307ee102c28d879901ca13a422b814d01550e4607d839108da100402d8ad10bd212dc10686370bca14241fa83630c6517962738b4b021217941b18a948c6f2b4432d45e985ee0e4225bc2f70c720c7420082f50c6e0f94547446d80b62b4451b439181f6016c23683910dae016c56885e907b212da2f4c385071217a236bc20d0dae20ac1ec870916d60d8c401476f870a2d7236bc3d907ee092436b840b137e142c3b7899707ea04241b1870e8edf0ac4172808b07ee0f64272849b0a36115c58d873b076e03945008a310296081236bc3850cd30e2439d439180b62b4407d846d07220f6438a84b787ee102c28589bf0cb6265c08485ee872303ec236824907ee1c541c884b707b2102c274866914a912de1ec880916aa1c0a1c8c71507b2016c1fb82490816146c27289bf0a16115c24d84b706ea0e4407282050316096c13f8b2b07e912de15882e5011603945008205132e053c39d446d80b62b4430080fb00b60ac417281cf04360f0c1ec808b07ee0924205851b0a1613a422b84b70dae28043b7837515f2096c0ba8271118229541cb846d14951b5e3ab8b610dad1dbe3b7801d0dc12b0e17b85fe946f0bdc30040fb81f6225610d805a8983069c0f881da81f7016c15882e501162b4426080fb146e22544194a3785ee0bd431e489585621994447c87107ee0f7c28d84570152017415d8a4f10f6172414c82c710ad03ee260805b15a2223c07d8a9701f622541ef83f710561ec4205819f137e28dc0d540fb80b62b4452f80fa8c730bd417b863881f70f7c02d8ad107ee))) (q (q (ReplayFast.packedGroup 6 0x81c1134a0b80aa02ec048449b9416126a265c9db0996290a528c2ff062d28861948a0e942b0bd4272437986f2096a505c48d130d27ae04689ea940f018453c49c7833e23da4c3c1a103a526061638a3a92bf06940da445d808203ac22e801092ab250c160894a926f06940f281b48b03069c5044155941e04f4228407580ea0552204c3df1665055605e877e82a710241fe815302aa1602204c4e50816126c4df8409040922861ed88a0925f0bbc205491185f226da481ca1507dd23de02e8a7e91c7039417b83168ef30dfc57183528897112c20c4071816201c404445e1870e023e17a82028103087c5a8808f01021782066c0cd013d0206040808f02ca02dc05c809315991cf64c388328e630a7c5464081811e02042f0cb0b06760c9c0a24081811e0b2403981470142058c0b28a61075a0cec1e983cb016e02e42f081d70102271a2f0c8eb125e178408d89488da724dc47b811b12a905160a281628d1f04c40ac44f789ee1de41778768898f08944544149829207fa25ac3fb07ee1fe224ac2eb1441023e10f808e861f0fe41fd87ee84cf0e641bf41c5871e0e24406408f811e07040e2805b0ee623143ce874311321b443fd838905e629da0e2cab3011e087442b88990e86070443d838f038a09243e541c585320bcc25a8267077e0712077c30f0bb2026e06e81dc811f2d44077809b0da6023c24a82c912be240c0a7893681df026c1aa836b07ea142423e84c3092a016c47180ef13ae040c35b88b10d7903be3f482f301dd125602d873c81372acc10e87cb06aa0fd428984a10a12123404d8259064e0e8c05c80b706fe037c0458097025e24441028981140e1bfc4f3868e81370dac124835507ea095c26387310a26128428484d3013602e405b80df0116279c24a46d3843a1b4a3a0c3b104dd1b4e528818b07b21b4c05c80df152a081425087831415023e3a0808f06bb0da41ae86ca8da729445a8805b0da5066e019819a94a30c9c5814a2782f2050224bc0d500d9125639289d10e69066e016819a80d703540354395872a125c24a477f80a601a20e0c3df0efd02160e08085038d28160c28110874306241d049cd851a08b24e3c1c70391261e3fd81e50fad2606340818f0dcd09ae14c826a813719e435b86bf0d5e0e3c04d489790be0e1c44b408f907a2154428876705e60fdc1c4808f10ad2586428835f0d41256e1c7826985ea09a2488c761140e1f7237bc6f711b22a9c49341578206063c0ab48fd8206275a473c6b7158a1afa471c7810f0e22c617989b690d7260447c8986846f08dc11e88e68e832c243a1473d8e4a1cf4154872c8e7b1bfc3a187410dce1cf40d0882d87b22c8a3e5c3a3144d1d3639a83010e591bde3a686f68f1b0a0c15246d38f1a1b4c41947c781ce1ece17a829906311e3641987dd102220c41ec83fb05ea0e1c502478385e60bd442f474d824a046446f473391da257408f894c8bc323ac2f088fc8e6320cc41688031036208c56089cc8e4f25844ad81fd12391bde49e8aa711c503be3f689b70fd103b607780ec83f303440fc467b8cf624f409188e28da70f8c41641cd87ca21920dfc1cd037d1ace2f283ee8cf7048409588de8cdf0c9c09e837f07520582334c13d07060dfc14582588a3f025c174449d805600a40fd43b980ca24420fbc3f7112d016e1dc805b117a016c1dc81f705d6127456188ac893b0bcc02d83b9111907de0fb83f700b60ee4334820311450fae179888c84070f6459741f794a2016e1f58203034e12740fb8a3300b60bac3e58b590e61016e10183eb093a07dc51981a7033a0ee402d83db141612140d581091162271a24ec79b07d70fac10181a70da61274337851f05d61f1c3d987348a3f147c337c6d30cf6080c0d383eb0da619bc35986de8cdf1b4c1f58203034e19bc3a6449d8da6270424e851f8da60fac1c28203034e06745908727070a0fdc262c3db0f05127636983eb07ee080c0d388e515d50fae3ce831d070a0fdc10181a707b6131437b872b07d6147c24e8732898b1e74262831d070a0fdc1ed81090852102c369821b10d51b4e28f820282030404199420b812e0772101c20b0da6080c3c681f6938f246437a49a1871a2bc23c6c2eb0e820f6c1c6878c84171b4c10181f7070a0bac1fc820b070a1b5a105c20b0e591c9e1fc820b12321bba36bc3db0f191b4e3cd8203070a0bac1ed8a8f0f0d1ace17586dd0da60c044cc84d50a22022c27189c7062d19be1c282eb07f20f6c36b45ff95760cca2f6c2f30d65080e57a81f70772080c561805b0bda1cc4393831d07ca27dc33745ed8772080c561805b15ea07dc08489a11166226c18e83e50bda2c6c422820d0bfd1ece1c681090e9a2a0418e85ed14aa2b1c10687b294ab0e34084819f03561204275833692af255c52a4a818f8e2a043e54b218f8e1d344588b1a95eb080c561879095e30f6c084840b09a313a44df81ab078a0cda0fbcaf1016e022c17583f9146e0f6c0fb84d113d622a2578c4c5158622d253ac38514e91f1e1f283e70f8d09761b682cc80b70e1402d4203898a0f6457889a11382080c12e8385094a13ac04d873516ae1e42575c3d9070a129427584e50a122bac48c8b570df1080e4e083d90e4a225c3c0820316d52bc604b8180898b1314528c3b9117d13163a184c51189147e1ea851e898b) (ReplayFast.packedGroup 6 0xffc1fe813d0e1e1d9c36b8856916f28b4512825503ae0e0428e82a304dd114609e84510705213e030876690970bfc51140cd819a02e236ac165032e066405c80b7160e0a7c13782530512008c0a246c98716140208dc90911a2046c483414983ca05244c9450187f224ba1b0c19f16110096012801086b70bec4db435985da2bc21a7c13d1456077c1e981a701ba1404507434986920d3c45b8367109d0d3e1b0835b10950d2634f86c306b21b220c3c3d3079e0d3c0c38348856f0adc0d683c1078e28fa209c1e50daa104c4ac4b2f84ca2b92445c3db07ba222a596c3e516712cae0c58aca96530fec3fd444b859a28ea007c9e50896003a1bcc02d00520c42145c28b06f12b0e5618616946f0c044204a238046285a4d8c9b10d02041408386e6801f010403d800e815302a417b8a2286970f3c1e9834a917728dc39c838911752c960928204964709544d5448b81ca02342454b21811a2b1a277c3db09dd122e0f2848b158d2c261f384ba94c7298c4ed43b786c60e2c1db495987c60d7c1f744118822256224dc49b04012c0e0d78afb8eaa185c03087e895872b0c3154ac783ca074a561c1e50c211e660d081070f3129a607281b494ab0bec0308a68914f0bcc56147a985861e523c5c38510f117a631f8ad910bd125656c87a88587223456c865a84970e141f8423f858e26bc11789d9047e0b1c10d8221092a17a416182eb1082219414c824b0f16087c45145e98442229c161c3e5055a0c0416144959152231443d88570532092c24a423f858e08ac4d7828d142e08bc4f1822114aa211445a823f06d21afa11fc8b5108a08fc14c886c847f17a411f83ee94ab285c163821913562114459889b115a2b1c45a4a39871628e205dc0bb14a91a3e1c4868e94270bec5094a0185ee280207cc0cf01f1282e01c801093cb028c505409f81aa027a077c28901dd1e661c28798856f0f7415b4635871618d20adc38d02b51b061b186c08a1b26bc4f2826e84830904286414b8296007a2dcc2e1135910d6065843481c716e407180e70c4d16e659a85b895270fd428484e70a160f6421943b787b2102c1f884e9076e2a4a57ac2130101089e0728226834b07940d241d983b205824e5c9cb156d2abe17b840a95330f941798aaf07e506de1f883ef077a2a620d2c1a5036d2bc615580b305ad28e617c8a3895d707940e980a31619264608b899103b52b8640d80610c5506161078080822f061408b44a5811a074a242c3e707e10cce08383df094a100c2758485066529fe1c6810909ce11f4199ca7f0665236646c83d114590c5617a831494ab01ec52a4a9186de2aca52ec36f067529660f288028867102c1de8330874310cc1d081da94430e2c1c388bc8d431a841b2884c8f170e1c1b1831d15222b22314c3fb0c511e2609e816288ef041c0d084768dbf0f7c4ca467d8f1219f436f8acf0f150dee4ec8267061a0dea50fc3991441286e08386be93c3069c04f48dd834e147e50f851f01362b821c1c13d0705236612a838291af09cc06584b08313062452c446384a626aa20ec28313f103e6041806c8027046c07c80130216118c20e48d5848a0a922eac0c114b903de14480f685230a441884431817e05b42584173803205cc2184013808a004a130c28904c117461368b4c8b370e341c5871a8b131f4441581e50fe910ae38486f903ca1bfa14ec42b0539089e17b8a1a82530e644f040018002089a08ec11d1262253408d88ec823b04a4091811d11b104a6493812911bd04ae0bd847904cd035e0f080d703b5049e095812686a30bcc17b85d48257039c07185d0824f166c072858882430d44093812b02420d44093812b11ad1f263f687c903ca207a093c351024e04a408e88dc8243048446a497b87f61f8247ac8f5047625ea4e2c999138a264a1a4c3cf07a60d22492c2f715f504ae091812b0252249256ec2ad05ad225617b83fb01ca2252527c2f7149d2b361fb838705fa1392563c36307ca295a561c2f70c392b06200892986ca24a255dc2f70ca912de17b84b6954f068c02c81ac88e70e340ae8473066d29f6273833594fa0f1419a40f785c203da54ac38b020103f607c80fd03552a3e32d81070bbd2a061f38a6316c929fe1e281aa885b10b4521492d871a24b24afc04d02c913be1c284ee927f0f9c4814875834204c40ea42df825e21d2130c2df04c124b60848100837b0f5c1a98185037a043a494c1070201236e12a8adc8137036404d46d5821a257a1a8c6d506a2236a36ac6d5023e046c49646d59252049449f46678df61b54083866684cf0ca413349d9873226aa1f4c3e9021a24da399c99303ca276233dc67b0e6529de1ee82fb09c91e4e361867f021219da22ec103020a1e4a05ec28904b101e605e807908b916ee12089e48b2f081c13a822883a706940e945938b26039c312447982fe043a0a6c287046501a603485bb01c618aa034c0e701ca165a003c007001206e2001c1b900d2001c0014101829a0edc080414d829a0fba021c04308f2004a51ec301147929961758b3f065e24620dac2f71509031e1ed8a65076e0ed45a04069836a06e4063806893c30ca41a542f185e2139243bc3d905fa27821a2c345068225a225fc8bb071621da23dc13f0272016a0cac04b032a0a7425f847a94ab015405180410122112c0084a4384ea)) (q (ReplayFast.packedGroup 6 0xd7403785af15ea039c5688387030a16b2037c06f0b4901f6341874500de1eba006c00d0006049c03e835d039603c403f80e1161d01fe48e807f123d0036001812700fa0d741fa8513094214442718447026a10041c2838701c61a1c2aa85570c1a1d3c18b8a9b040a017418c80cb02da09cc006413587ea142c1fb83d90be22b44363806f077e173a093c07d00060d743a28603092a1a0c03787af0c060fdc1df838704321e9a03ec07d00062bd40738127070e06143a381350f6d049e001807d06ba2bd434880e7830a1f3a03ec35d000601f43a8806f0fa101f61fa850909ce296c343406f863a0e1408385fe80cb0f9c5b2840f02322622001c07d00ca0d74073800280d326b40114057864204341128346800703c40e58003059e01a448e400396a203c40e5806f024e000c2c589a8800703c40e589a907ce0fbc284847d16ca03fc0cf8507090e143c27883f70b260694190810d09ea0d1c0dc805704120afc2948002834b067c2c989dd1629049e07881cb024e26a2037c1cb07ce0fbc284847d059a16d410c806f0b1e16cc59985a681cf0d74032836f039625cc10982ca80ff0dbc166407d80ca0d7457a81cb01020dbc5444013929a0914476801312dd003603f800d008a101a035c2cf12e501960e5835d00d60ee4032879507ce0fbc284847d16ca01f42e58a7b0b42265c2ce407d828e0f9c1f7850908fa2d9428984a101e2164448e8205161a0b340f582350b6e234a032c3b90f2a01ac1dc835d14ee0d741f383ef0a1211f45b28513094214442238507090e123402d8b410b6201940d280e700fa2c943454a7787ce244e1f788258a2612844cf45b7824a010a1dfc2f715a10ee61ae86ec80d70d741f383ef0a1211f403583b9077e16da348c3f715a109763ad875712221d62035c35d07ce0fbc283848703960ee434885b70eba067c40e83e700ca06e4035810d04ba20921dcc35d1611097603283b904ba244a37ac35d07b21bd427286c7156224b42f8490d8f661c5a468cb6715fd1f1e46886568b2b18bc2ca87c70c751bb61f38a568b63168455c85b0877f1d7453d862285f30e3c17c83be85531d243e1892d0dd906ce15483e703651bae1c483870dd520b617a8484858b0e1453b41b3864220b4112834703660b12037c3b900de033c48645f1955e17c25a0c72915721faa2c5c0e50b152ce61c48a868b6b16d43ad8a7b0c3d2c3e5878602966f195c2e08b3594f61e6a599c3df15990d2634d834888270f8c209414b8072052a445c3d91115054e1ef815288670f6c2194489800a1222532c3f914c911de1b2847696330bcc1f84431808e10c227ac3df09e911fe1fd847e93470e344d1437585ee0dd2589c2f50f712bfe0a487f28dfb079437e40e381c60e142c8c59101ca2bfa2c8c62301ce1642587c0e70b192c261fa85091603139c52d48d186ba18ec468864495e30bdc3224abb85d62aea558c2f70bc52aa617a87bc95130b2c4b9464985ee1922535c2f70cad246617989188157022c0554a53841a18e24ccc2f305ee190a42dc85b0c8a0be431d485b85f60bf442d488591122b6432b410f821e0d2a42cc9d716ca1e82349c3f7133207dc5748a070cc50b9e04c869305ce0f5404d469381320ba232cc2030f550bbe32c885905de2212307c35706ca1a4a302c605070e183a3e7c2f505e61eda303c2f305ee181a2e9c2f505ee174a21ac27d08691bd63e786f3070a1bd23e7c389071a1f3a4f7c389117926661fb87d48e432a24390838911111b1e17b860c8d5703944f346738ce61aac3638689071e294a4b2c38f123120d617d806105711c2e41a870b070e1c3241ac389071e20d2474ca6b13110a5e4cc85130942144427183e71392039417b81eb03da27bc18c829b052e146211bc23711d208ec4b243bf877e20e236dc79b07121b6a1dfc3bf0569294e1fb8a52954704c44e249ff938a20aa4f0c3fb07ee1bf20e3c9e1038d1a8607680b88bef0c944ff418385e60bdc2fb4143828605e40c1435d8d42085c1ae47e987f61fa22c9c0e50b25296607287b28e271c4c011490d91d6243403d891c86bb29641ae496185460a7c01a435d86ba258252ccb510d412856016803101e528465088ab0908f0e2c50a46cb871a102a360c69d0d8a0d7c45c469d86ae0d94365469b8d821a7436088470d3528fe0a0838091630bdc2e546bd85620f5a350c6a1042a28fc1f9850909861af44588a5894c728844394a598d6e0d9444641f183e207cc01a4a3f87ca1af645183650d7928a6184831101b20ba2350c6a106d20d8c36243c387861e6a508ca11155124261758908944b0bec5894497892e071a3f0c3f711791e9642b81d383a61e943da8633161e200a0e9c7b50f4a1f8440189991662142406f848d0166074a4d5c2ff011627b207dc47901f51f6603084ba8f4b28943d28a2514b21f62143c39f15460a1c4d54a258fc207943da4907920e26aa04ec09d038d274e02e8a62908f0d7c42349a9859a2472015c02b1351033606680b6933f02e44e9816492f7267c3cd406b80d602da497c0e51479242618089ca920f26bc1a948d194722c023bcc3290ef11a761b283570d39215651c8b18909f215410f883d10aa0ffc420808110ae28a4427863290ab0fdc42a884d11a2099c428885707fe0ff41ab8a9291a30fdc42a897b109a) (ReplayFast.packedGroup 6 0x1e6c00685da81fb1f6440c405980b20d74009879b07ce0fbc284847d01fa04340858a0708da2d440c581c90d6a044c37b410b8216004c03283e706ba0fbc284810d0802130c3228115936e1932086c0fd00b2004c032821307ce0d741f7850908fa1e6c53c851109c6123408a863b10c60394575810d11c5045608a83e706ba0fbc28884e301ca2cc447187b305fe20fc3ef8a3d1446210a08ac35d07ce0fbc28884e30a0e121c326862f062a2d4417f83010bb6197432983e914461852085c06500260d74085885b090a0f9c1ae83ef0a1211f4349410b80b20d7400983e707de14442718065021618ec43182f701ca238c314810d947a0bfc3f18a2310d1042e02c835d00260f9c1f780fd0426019428884e30cc60bf424280ff81ca1ecc42740fd80ca004c3cd8059028e000c047840101fe0f9c1ae83ef0a0e121c0cf80070a26128428884e30a1211f4229863b10de218c07289c908da003418b831903d603f4181819481ff000c009806500b22884047c3e706ba0fbc284847d0f36139c285808f10b61f1c50384331111023e1f3835d07de1424273850b011e18ec43782f70865023e12f83e706ba0fbc28585090a22138c2738485077a023c07f8a3b058e0cc452c884c81ff0f9c1ae83ef0a12142c1ec850109ce10cc455408f8866195a032c3e706ba244c02cc013106100ae4f881648027023c032805906ba03fc0098263022a083c164812716a20724015822f12ce04341fb83e716360e24085412787ce0d741f7850909860fdc0c1848507121b6c4db86dc822b004c07f808f00ca0f9c02c835d07de142426181150306083c16481c912e60dac1178967024e26dc3c341278eee1d94112877c822b051c1318b51041e0b240e4822f12ce00ac085810d933204341a8402b87ce23a44a481e302f60454015872682170f9c1f785090986042c56c89b70c9604342eb410b87ce0fbc2838487033e001c540851109c61424229810b11c611b40728279023205ac18c80fd0329042e3208643044a18b202bca030a5d004e07f808f00ca0f9c1ae83ef0a1e13c41fb8afd0366042c00982c9039225cc1b58127070e21dc02b85f482170d74085401380ca0dbc1ae8147039225cc1b7823506562d444988113002506ce07f808f15fa0f9c1fb8b1b070e17a2093c3e707de141c266850f09e21da43b5876303661dc2085c6e3090903fe03280e3842e020202bc5f90bfa015c2e6408f843e019604783e706ba0fbc28484c300ca03fc0c180e30bf61e141ad877a81ff0194047835d0dda0b0a032c05907720f9c1ae83ef0a2612844cf805b00c9023e07f83e700b20d741f7851109c614241fb83d90216049c032808f15020f0c54385fa811f172c04788e30e520bfc1808a230e5d049e1fb83e7070a29d4458848482170d7402d86ed00cb01943708aa30ea501961f383ef0a0e121c284847d1502042c55181e500ca19c2085c667132e1a2a07fc05906ba000c53b83b90f2a042c52980ff0c91042e1f3835d07de144427183f71636042c451835d01ff21341f383ef0a1211f45408507090e067c00381470a26128428884e308a60fdc1ec865b154e11b407e89c911c6280c0c68191023203fc0f683030372273c15e83230791042e1c382c7041a28ec3308861125e219a07eca03052d038e1fb83850909023e1fb8b3880b3038c047835d024e042c45383e707de142426180590eb626dc3ac405986560f9c1f78507099a143c278850908fa0fdc1ec8a7916ca13941c48b510496281c02c87ff1026158c40b8321044a03f427a424b8c32187c30e81b30c49042e093835d07ce0fbc28483d9021617cc56682190ead042e195835d07ce0fbc28784f10a1211f428383f716ca08645a8810b152e0fc2085ca7907ee0e241c387fd0ac2201c405861b0642089427a805901fb0d1c157810d080a03f422f810a824f0d74584882a81c7023c1ae80e30426083c1f383ef0a120f6409385f3159a1d5a093ca9708fa049c55e8a070c3d049e30e8b331009038e04783f707ce0d74071820d07de142409385f30eba0b143ac4127914e092c1fb83d9168d038e04783e700060d7407183ef0a12130c12e8a9707ce049c125c81515b2188a093c3ef0a120fdc1c28203057d038e1638a3b152e0fdc1f383ef0a12134c12580e2811f049c040808e8597145c21c4127811e083c1ae83e7024e0fdc1658b19070e2a6440342cb87ee204c2f08804811f049c047835d07ce0fdc376881516321b543b7408f824e0fdc1f3835d011e205440483871631023e1f7850907ee0e1415f8b19011e201215fc8071472204a093caf5024d0826158871913d9049e1ae86ed1055038e404881d15062082037c3f7165a0fc2001c0030faa000c2e380e300de000c1ae83e707de1444271850908fa1e6c53d8b6514f2176c08385bf166e0864109859481c701bc1ae83e707de142423e8003166a189a037c0e300de0d741f383ef0a26128428384870a12123423e80030f36049c0d2cb6506ba069403289970df9069633a81490d19049e02d80e380de0d7453b407f9112003435a406f80060d741f383ef0a1211f4037882715ea1e6c533881880df000c34a835d07ce0fbc284847d0f3600360838b6480070d74001800d0b56072c071858d00de16bc07880e500fd01be037859881c7000c006859907ee)))) (q (q (q (ReplayFast.packedGroup 6 0x73410d8359071a0af41798a9286b31c942f78ad90dcd0bf61f382fd15dd0d461f78509061e22843928abf0e690bf649686f8847b09541c1845107a222da100c2f705d6182a0e6c1f7039a21cc10081cd03ee18e41ae882b0f2a0d641f283f107de0f041fb851109c608f4442878f0cae23dc52c8a3b0b820b1c424423d83ee0734100863910560d741ac83e507e20fe411e865b115a07340fb86390402042c3c480e50e76272c50689ab06e908060fb82fd0402288217ec1f7039a10041ae882b06a2196c1ac823d0fea0f941f785090a22138c26982fd01ca27ac3d988ad130221321acc1cd03ee228a1a8c1cd03ee1e520f5c1eb04cd08f611e888c867f069c1a341cd839a0d4449485d3067d0d0617b8a92839b0d041c28879039a08060fb878902f507361a081cd0fca297c1fd820310c907361a083510c7e0d042008811071a0d043f2835d039a03942b8856f07de11b428485110a2611f427184a11316080443281e903ce272c18c830315ed0d461a08774868f282424c8aca86870184579405d80ba260a1a0c2f507160cfe1ae8a9286630e2c54942c58e6a1cb42f782c5144a26043924323840618220b5c38b02d5031e08480c682d705ac1db43118f0221543ba42fd8cb6170c4e987f4859705dc21a42c58df217bc37389c70b450afe04d831081cf26bc07342bd925a1e02157c6790d8a24b434042a98cf21b145b38680847b196c12f8794845b134c273822d06b219f44568a7f0e6908de11e823683ef2d4410b808103ed0a5e0d3849703b907de10f81f684d7063c23641f78bca0d7457e826b052e225c0fb429784d617941ae83ef0a1e12bc54888831126217c4c6883c84d717941ae83ef0a12130c57e89b70ca22b643c3423995c21d820fbc3f107ee2ba40fb825f0cc5071e04f81c680df0c244b8896712da23ac11c806e84bf01845388b1f07dd05c60b8846084bb0bf45b0409d813a0772125ca5d010108f61c5838d0cd508de338838f0d5108b6449888d045a1ada118c39904ce276423c830d069908b6567872483f72924118838083df0ca4483415987fa05620f6c871097d07ae09789c483a3039448441c585d60bd435341b9898e215a0dbc8811122089441d41b387b614120d2c73f09de1ce20bdc59b02f5065616a88c103230aac43e4183958e264c097808b11b105ee439838f0e75035e0ed80d703f505ae1da81b6826b23d411e88f911e104ce1fc888682630fe4411412787f21f32019c22d046229240198a3e822b0c04456410d85120e02085c3fb0fe903fe45a8301115103f64668119119d03ee1cc89d901f6099a073c3990ef101f603e88de811f023c1a0834312d5023e4a1833f129d01f64a18239128d01be51b884480cb08dc476896f047225a2009c96b129e0d0c4bb400782660742001c003000e1f52001c065000e004c001821901ce181a001c07d00ca001c1fb800306ba0fd4284850b0dea016c175806f05e60aa2037c0a100e601bc159848d08fa2c043a786f30f422cec43a813100aa145403181e9059501f6032800706ba100409a807d104a0fd2037c4e714b61eba032c06f00ca004c003835d07ea1424261808f0e9226dc3a5408f830a01fe03f87c115b2182203fc3f50a12130c4db87c480df004c10c8065800e0fdc1ae8ad1070a1f42009c0070c420d74003801307ee2b441c387b709ae1ee2009c35d000e0fdc00986eb15a1004e0a3835d000e004c57a83f715a20fd41c386050a12144428987a70aa6154422984e30942039447189c9040a0c6417f82730d0a032c0b68191004e124c27f8a01011627b43dd808d03dd004e003835d00262c4c1f28a571551004e003801306ba01ba02ccb2d07dd004e1c283870f79001e003801300b21e6c1f3835d07de142423e85130942141c243848d034a1c144cb8694800f004c02c879b000e016c032840107fe097c10c891915e101960098059000e1e6c1f3835d07de1424259847d16ca016c032851109c601fc047899702a211b42ed408f8bd62b6407287230432084c486870a80ff004c02c80070f360f9c1ae83ef0a1212cc23e805b00ca1444271848500fe265c04780fd00260164003879b07ce0d741f7850908fa12cc03284850a22138c03f89970bb503f650386b4811f004c3cd835d07ce016400383ef0a1211f410c851109c6016c2598065090a01fc4cb8213109e004c02c83e706ba0fbc28784af000e2d4433986b9131a1ab203fc5eb15b21c8c10c8717042603fa032c7050c4e2b6417b8819043220340e2801d042609ac400400780260164032879b011e0d741f38a8107de142423e807f00b6001c32b873714d60394503846d11120544242889f0f1e212c4e5400787ce0d741f78507090e067c003850908fa24b400685450bd62b64391820d052e1c32047c3e706ba0fbc284847d091a141c24385130942069203fc01300b21e6c03280030e2a01fc02d808e80ff1c541ae8a8107ce0fbc28984a10a12123423e88d106ba1c5c4f0882c80cb004c413801300b21c141ae892d0f3501661f3835d01fa0164429846c80b3004c032805900fe086432282f306ba0f9c1f785090986045207ec01300b21e6c032807f0432067c1f3835d01fa189a03fc0130f36067c032805907ce0d741f784bb0a1211f410d810b00c201fa085c65707ce0d741f7850908fa) (ReplayFast.packedGroup 6 0x268a096c18f02061004284851308de11f4096815c82a70954556838107a204ec516815302c902ce0598782834702dc0978b2681d3025c09e81ee8167039c059823102ca068c20080e883471d0412881a313e103a6472892901d108de1ae80e684632cf40c283ea83472cf404a80b6825b28c40d781a3031e128423289e7025a01ec179843c82a709bc4f982e281e3021c07840af82a602bc22a8457063e26fc24f81af02a208120f7c34f15b5072e4af80b8838b0f7c1fd840309221b7c16f851483530f7415b419b827205820c9c3df14d905e61688308828b05dc13e8395153d03ee3c980fb08ba1c1c37240fb8d86117439c40e193de1cea050c4c308fa0bec1a14071831e040c34789fb11f9011e0728664807b011c0a7803d01c2064a010c35d0042000c10d807101420ac446e81448143008410d83f50a12139c07d8a5b02f22a4a038c32b0e2a02840384179871621e2050c0a105ea2a4a050c0a107221b62050c92d125219aa038c10112f500861338021065201c41f681a707ae0a9c09e86bd13b2092410d80fb016e022c1fa850909a60b6c05040fb8eda2b040e2402180e208544ec8267004204ec0668165017202dc12b8199160d00861f6802080e301c4133839901f611e4004834d046226040e5824312e501c61b6826708f20cac00481c913b201c412c80cd027a066c37b8237038a2a4a038c9d907320ca4133847903de06a41f083ef0a22138c284847d039228cc12b87a5089601c406f80ed0f6604ec0bc87bf0dee0aa20d4c35307ae0c3451981a883df0f340f7422d86da0dec1f68230822b0454451420184aa27620faca2b07a60e0a0f2c1090342255a000c43f094e0b0413c8001099d074e09d816283a328644f481608373298450281da831325841374135826a21aa0c1c21903ed05661fc889a8263196c3ca80611119049e1ed8846820b137451e40e985d617b2073c2f31131035e0dc88c2818f0bd443d40b385e61c92050c7350f220e34063406f85e61e02035c0ad00b5008607389d88013000c00480211596065c1d480d707a6283a010c009004201661d881648043000c0048165075a09bc12981c90422074c11580648013000c1958009054200841aa80fb0691008603f8003001201ac02c83b1074e00840e588ed12ba072c1958931024a0aba010c0ad053e269c010406b80120a840e9836300b207d419581c912c624c42158105055d016600482a10656000c1d283710652276455689a680430e0423d86a08013000c00483550d3a084407d4009824e01fc001832b03920024108802106e202b403789d88043084400481c9043601aa004c32b039201fc0018127015a016428884e304c6028409880e906e225bc0ac8963043602e40898a8d11fe1a8405980df129a005401f802102ce0c5c00488d7084105664b78637093a25e44cd897507660c4c0c4891e81d301fc001812701d204c613389d9017211ec12980ec81d3083403f8003015a02cc17e832b00b2142407489b901be08b2037c2cd135e01ba093c00303060bf410d89c106a103a656f892d0e990236246808c815b28bc1e880ac81671c7c49688e4815b095455688db05ce0a42046c0b3130d01fe046807f06aa000c0e680e907320ca450f8267155a04bc0f282a107662cb40c58131024e074455d80ad14ca0b12056c0ad16ce0424240847102b10746300879103a21e1a093c7510402049c15e830f0de20744377430f87b60e34084899c857b0c8c1c685e28263000c0748399011a287c0e6807f06522ab425b82bd0ec20c3c09880ac861f299438042bd824e1ba41c6865883cb000c0e68329155a01fc1b1884f0f6a1d9c3878abb015903a603f836506ae000c0e680e903ca1a243cb8a65115d0796150818384aa09ba074c07f06ae0d8c428408d81d2023403f836303a60d5400181cd0542060c1cc832904ce0ecc556812f031607943998a650fdd079653288228307073403f836303a6000c0f280e9011a0d5c30781830fee122c457418386ae0f6c1068999057a0fec0c1848f092226fc201832f13ad0af656c87e6811b023403f41e580fe02341b181d3000607341ab83550542197c1cc8267076604bc0c5862b0e66185a046c1cd06ae0d8c0e9861106aa000c15081e504aa02343e9839907662cb40c58b4e811b1e7c3d6808d09aa1eaa0f2c36506ae000c4ec868881d3073403f875100060d8c0e9835706aa0a843b087970732099c1d9812f03161ccc3aa407f857a000c0748a1f15da067c0f1807f03b32cac207407f857a01fc1b080e90006287c57683ef0a1211f43d8800d0d31067e09e81551412077c1d481d881d30af403f836107b60c3c55d8a9306d603a4072837507ce2a040cf893f07de0cb40f2850909f21fbc24682ad06b10dd607287cd0f46242404687c9093503a600183731586184430b893f07ce2a04074840f020e119c4e2436b90461ec431587dd011a13543e484fc86c3000c57783ef0a2612841b087610c020394595820486c32bbc1f78509091a1d843c887550c022c843a8407f839a000c12a807f0562285c516835b81b208e6480826e80ff000c0e6825513b22bb41f785090986123415e823d00fe000c3aa876103061d4203fc003047201fc1b0818315f501fe303807e8473206c11c8b1686b31f243f684a50ca1035e09e80d6857b)) (q (ReplayFast.packedGroup 6 0x16f418d838b0b5227dc2cf403783e2000a007c0610351002e0d3809c8003086c037800100d6003c1108037043a222c10880390076174401181430b7206040ef81a7030e078c0018349001500ee01c800100d60b9c137874105460e9c4b080f3007e130401d403f911608840bf8121069a0d2402182e3054e00fc022403984aa00e4173826f027e258201fc06f0bca0fbc28484c3007e139454987e0808b230c35d82250d3d00de1d5803704dd00fe03782b50e4100de1d1800f0442000412a821d04220dc401185b904c206041e783d306a606f44dd400f80de0004035803f06aa0eb41d183ab043a08441b8826f1646008c17f85b90302069c001800f039203ec0d28037031e24aa021c2e7047100fe000821d0422143401f4041874e09ba005c8bb034a1dcc01b89b3001500fe164893312fe0d7407d400f80061b3433b867f0d2e0fdc1c4800e807b26c4362873b02061e5201dc003039203ec00289168073095446c838101320e740c44037905e20a40e784ee804f0bec12f40018002009a002c04710650006128803705c209540b283a9032e27c41d680dd01362a940ef810f039211e4001814d000200144614037847a008c013c2e704de1d040cd8960804b083c0fb401f8116078c55240138c9e089431840118346058a007c5dd07be29a2005c6cd07ee016c49285dc800b0d14009400192920004121800a80032524005822b13c608bc000891b01f2002c146894b11be16ec4a38045129e09c401f89450036010c48780c9000a24f40b786f7091100164a7800b051a252c46f8045067a0014000891b007e251400d800f05962502007c0310a4a07440e186368017000448d8083121e250c01f89451216010c46f800b0022003c521401191be250c01d807c8017237c005890f1286000448d82c11296034c008890100f9004601f8945128609d4021801f128e011425e8010803f000420e891a801f12ac2568445083e00943bf400b921e002c4a38263128623ec46f89490072242c029803f128a09d400d8043006e09143c68237129601cc064823b001e110a005c03f128a099447d40018016000401e400f929a0ebc1d280e68003002c06f890b008601240008235001e243c029801f00ea110421d89490112018c15982ce803f0b04026400f800200fc4a2800b04ee030400d804311be0104007891501aa01444a6801f05a2027c01380770911009e01b8167006a0a144a7817702ea013c4a0401f8002237c028894d001e24540208005007e251400582770182006c2dd8943004e089400f89df09b20e941cb894e804f000446f8051129a003c48a801f007e251446f8041000a002c13b80c1003610dc26d8306803f035401b8167006a0a144a7816f0295003e46f804112160014024803f128a002c13b80c10036010c169800f13ca113c2248427004e116c0b380eb031a24f45af8147003e23ea000c055122a000406a88df007e25140058277008600dc00280410022105c25384a30baa059c01a82850502253c4a182071486165c1808393049d00060058043121e237c0208011082e00040264055801600fc4a2890b05a602ec46f404982d2242a005c94912962b4c005807d1296002c569894311be00ee11d806c8017252c005890b008600dc46f804100221064211804905060a94131803a809323ec48580a70121002e11a803f128a2b4c4a1820704ea002c00d890b008600dc1228247128e237c4a68049002201ec20b844d094e10fc114808f0a3a250405f843102e624ec56a80d901b624544878055014627f403c873300cd00fe4a4890b008623ec0678943017a251c048803f014e029448d891511be01f4008841701f2243c00080b2817b030c4a440b381ee252a048c949128e242c02188df018a282c059841704c609942248945019e250c07a894b0bb202f448a82d113ca024448d40f580860c4c000891b0106243a067c243135d031611a807d059208fc16640c384da053a048c90b014a015420b84190892108c048890b014a00dc06280c3129625041448a4d02fa04da041c0cf01062522067c0cf006e03d211bc03704821e344aa4169814e23ea0a7c27f006e235201dc03b11f5052e1d7893c826f24ec0a5893c81cf253c0b7893c8167282c01c852280f7237c021841b002101de1d786f680e710b4505406d87562532028c23b009b16ec4a140439292010c48d804d11be01dc485404d81f2243a021c8df00f6242a01ec313128d00de1bc8037128600b44e18948806f00f44a3894b0626246c47d88df009a24f402880b3128a00dc036894f02de01cc37b804280e701cc49e4037807a251c189891b11f6013449e8073007a251c47d88df04e6014401b829d15c902ce01e89470626246c026893d11f6237c1398051040e09940398b2f084a108425484a314860c041264073829e249a036c04d127a237c00a803d128e09cc0288037005a00a413180b3127605a412d837301ce11a4235841b153a282c487807300d9039e09b89268167098c14540519292014401689c280a301f401ec03d074e253a027c1d7127500f62dd894304f6014449e816f11f6013c48d80370166005446f8005096211d42178423127a1bdc493803d091102ce027891b01820de44a5406f846e1e0c59e81850166039c1f5892d00dd08c61b7808083df1034567415d825e) (ReplayFast.packedGroup 6 0x1fc41581cd00960cf41f3800d0a120262006c1b100fe1e54006865b00960cf400183e708fa123453c81310f1208342c487f50d36019c481400d836201fc32d804b067a0f6439d8091001a026c284851308fa00c4250879516ca0544555409b87ce026636083ee812306c403f804b00021fd420986c4809706c403f80030096196c0e689d904aa003407289091145012e0d8807f11710126158851e802b024431982f70092215c42780910c66213403b88030a26128428884e30a160d741ec840b071621041f2856701ca2724471846d0632032c181816d00960052048c8570092024404c86d50e1d010612a804102a5026642b8049109a01dc284884f024e20da048c0211099023e1938b048093215c0c1808100921d9a036c0970411003e17d800e80b31d743a789c50ea500de49b814902e22712018c3f905e100b65888316802f231c07888c88027087c005879d096a1fec047866514aa2262005c00b00260f4c582401396a206e2005c21700160c2400083790f1a2c2c00981f7043e0b24447401396160a3415f83cf042e17dc117400b96160cec10b80e307a6005c0ed8139064a0f2c08880130006002c00081f6802708bc58588c3043e20cc16481650316215c4798295044e1774009806c802f005c018802d07a2008c58582e3006e0a141478217010203cc02c80ff026a215a02cc35d00b2060c16440599616248a01bc023002e0c9401b8217045d00de02c8292802f0f4c19283d100462c2c11982e300560e8401481f3006e264400b408f90f60e1c462408987f21482041c385032501f64eb8b02804b0094040407b80ee14241ec84e507f2015a03cc21d03ed01de1ae83f4802b00542034075802a1462032c011082a267a02bc8b5001b1e441ae8057115a00344438065030a009c32a406580ae07dc456400d80ae22b400682131089015e50d800d108a015c4438a95041a21b2006c6bf116a0da41fa85090a26139c23e84a100ca22b400687cd0f22041c4eb8a7f11c21fbc39a88b3034e0d1c411400d80ca22b435f88b506d20fd4006850880cb1afc45a836907ea1e4428884e3046a208c040865515b22964443821910d90036006879080af1afc3c88107116a0d9458e83c70821006e02d801984622aca00bc0ff12a6230a00ac587002a142400b4015802a161c00bc3f307ca15da00ac54f002a12342af4015802e015c2c384b308de006c00a801903ee01940ad853d071609a2032c4b3003600542a1895b0ad9005e10d801680af1e240414017891a114c041856500f601dc00b856900fa156c11e80650ae6061402b4065802e01ec2b480770a26128403a401780f601dc28984a100ca006c00b84d313a21234041858700f207342b580e90ab22b5c2a440798036005c26989d100f215e403ac0830b0e159403a833f001101e604185870036005412a816504de0d74293406580ee123403c80830a922b5c03240798036005c26989d108a600540c280790a9a284c2984079830a020c11e80790a9d01de03b846f0aca00542be80890a7e2a2c29b40898afa11bc2b28015003202240ad8a8b0a69022629e85390036005c26989d10a8212342298083002a2b5c509853b015a14aa03bc4530b0e005c00a81f700ee11bc2b28015003202242a581570a6d0226246854f15ae006c00b84d313a2161c0fb8083064e114c2b2824b011200045018530811301e42a3407b8b0e098c03d81f70af901ee259807b0ae9020e041858706ba160c04489d48107160c2c3835d01060226279850b07e9020e041857f16a215f2041c5870aca006c00c83e306420fcc1bb857d0a120e1c2298571030a280c299407d95ae152a03dc01b002a0e2c51a4079891a114c00b801515ae01e203ac4d3091a005c00d807500fa2b5c03d407d89a612342ad8ad700e901ee4e8855c80eb005c00d807480f3284c29640778a7214fc50981850a5501d62a589d10a9901963c4855880a3000c03b805100ea1e2403287a480eb014401080770e1e019617a836302d5014601080090e3601dc00187890f4a01fc001800900ea01e403b80cd0576074c0b280b903960b34076808704ae285c02889cd0f1a0eb4032405180a201d203cc3d1056219a4066406b89aa01ac4c74077842a01d6004807506ca01dc3528ab70a12130c004836500de26dc351407786ca0d5c03783d9071601dc03d8079156e14243f484e480f71ac403b838b00de20e41fd87ec80ef000c03f802100ee01e403d866d01d2056203dc38b00de20e203cc3e5143a244203bc38b00de000c03f802100ee080c43f8a1f0e3901de03b872480eb01bc198807480ef03a4099407580120fd428484c300de217c4db886480d7022c12481f480430d74496807500d60084111879680eb0d7403a892d0c0101ae037838d0dae051c0378075071a1e1c3008781156e080c28483f907f6130c3c88755122201ac3ba407586ba0e341a040738c7a0394407406d92fe254409188ee80d3046c07e8125023e2412033c9870146276a031c1ef130901561c582f50665014e273810706690146010807e807700ec389404f871e0972026c39f08c5012642b863315b220f2023c1f10b01011603785028087065c0cd400d88fa003201cc2c70072172201fc31d036500e610982c70072170a01dc00100d100e610681cd041a0b1c01085c50bca))) (q (q (ReplayFast.packedGroup 6 0xc01286b30a26128400886010d561d82012c021000600441af879680430094010800905850096010802500121cea012c021039a083403b850908fa000c1b883490012001c008810311fa00940008115061224e2012c20d002a00cc3f88935044a1faa010c0210022040c0e680770a1211f4012821900f900960e680210002015c10c8011020601dc284847d03560eec0d7835d004a0184135881a804b01dc28484c3158a191a010c1cd04321c9456c85ee80072d440048021000608545a88009004a01440108003000e07341338399045a0db4097847902520d2c1e6851f00b2042c03f80b280a32d4400480210006001c1068ab50a12134c4ec806f0492095402b8115032900be02b806f022a0b5c56e8190804b001c50f8024805b002404d4025800e0e645a880090042001c194837f025e00944ff87f4804b00243e8402196a201dc284847d00420094016819d001200bc0d68794805f002436a821b026100b6012800707322c8c0108267034e0fb45a889bd15c6289c0a0802f038e004400480b7043604c403440258042069c03b850916a200241ec8025005a042c0bd84e4805b001c0108051005a069c133813b03f204bc1cc819d07aa01dc284848d07da0d740d8837316160a1c1bd897712c627e41728975011607540a2402d800e27641cc802107da0ca40dd802c80a30fb40b28007075a0734143837b016a02544f8402d82520d4c1b689ae804b2d440124021800e2d44010802d00de001c19483ed07ae0a9c03b850916a2002426182b5111900b619483ed07ae0a9c03b850909a6002435e8057114a2764124811505a900860038b5104360ca41f683d7054e01dc28884e30a12134c00480510402015c08a808c800f01e400480210cb60bdc00380770a1600243f083d901c2102a003c0210012196c028800701ca20aa003c00911461f843ca835d077e298c1068015117a0fd428884e30a121234229838705ee15ec0a3802d06320bfc08a8303060a0a6c51189ed0fea022c41581a11402001c27f405180121ea2020c73b11fa1e52010c0210daa009403b850900121f841ec8a6309c900960048a408043016c03b850900120044012826300420f0c02087f307121bea020c0770a1211f400488fd0e75008628480090fc20d7400883d909ca0084020882a8043002437d80210ea5010600488bd0e7601c43ca402580121f841ec871514821392010c50908fa002409688fd0fb5004600486c503061a0401285df15b21ada004c35d00ee1424273800915920ef4093400980820d7400487e5001200444328051034e0f941f7850909a6142c010805700920732010c00900420f64035878b01110106004804110ca0f9423b86ae808300243ba401180de0d740048011008224a419886ae80830d7418840118022008400481cd00ee142423e838507161dd443c86af131603a43f24011801201dc284847d0a160cac1ec8057017a1b2400887750d5e262c3f24011870a00843c48878801300840b28011001200ec3a0401180ee1424273835d14b60104029835d0802040403b85091582002424680210022086c0484011802201ea029c053001212d2029c00900ee14240298ae7070a1fe2029c0770a12010404180770a1211f402089d7020e00243674047845e26bc4ec40098436014c00480210142066436a809f143e04f4023806703f6094c1cd829f0525027e0c5804100ee144c2508509098611f40518057158a206c102809f01ca275c05340a384aa1d02050c1650041027e03b85090986010408388e681231ad405085da80a70d7403b8509008229f40298091041a1adc284832b014202b2048c6d5004101ee083868c8083008403d80770a12010402b8abf04361e0203dc0770a12139c3cd835d14b500de17180568043008401b86ff013e008423e86e7131619e201bc037039a000401080770a22138c3a685ef11c61c2201bc03700f6008439240379466086c03b850b0a120d7401b407b80f60d74159802110aa024405c80a28123179c56c86d880f70144010805b00ee144c250809100f6015c508870880f70acc03782d10b3601ea048c0770a12130c04840bd80ae01dc28583d90a0201ec17784f705da2b0435140bb82fa059205cc0770a12130c01085ef0dce1c940308a72816701bc3ae87af1012259438140ad951e1802053cac50c25005e00b88ca814b04144f540a38002015a04fc50900ed02763ce81a10ff5023617584fb14960c5a033c581027a011c28e810c806f015c1fc83d90b362b44280876d14fe1c6a006c051000720ac033808d0fa21e5439d83e7001a000c1b983d9156a2cfc28485070a26142c081848d090e128401b87f51466015c044821b02f50236046809b801a1f42046c7d10006023404d8a1f0d35026e04680030fea07ac34d408d965a000c1f785090136240c06f81d90f2a02343fa409b80061e242c440998e762614362406780ce0034306874f15b21f0a033c82b0f2a000c033807f156a1424261888d0e760be44398091815a2b1402b407f8b12000c1b98ab50a12141c289847d091a121c25088590fa207fc1f38989023200dc3fa406780ce162455a85090a26123425081ff0316057c09785150fe9019e55a8509111a000c0748abf00ad012e337800a806b069c0f881db03ba04fc049803480630e34262400d8362) (ReplayFast.packedGroup 6 0x24106838d00e211fa01fc0210342000c01a8109007e255c006403f80f200cc0108003006a04244eb848108e2099c0ae8040804f01ec1a48a448027008401380390026000c017838b010a11fa009c013008e009c0bd803900060024019802f003200d401e801d007e010c03d831b0c6a06cc19b847304920fe427681fd000e0112023c02702f600e40178019006a00f40198003007e010c03d80630081011622b80ab00ad010e00e89d904ce092409784b9009d009e0138043008a00d4001838d007a0ce2022c02709d2011401c800307b61b2c01a4045801208341fc8059008a01e2013c0270087000c004820d006f01ac0204027801208340018021002600cc03c80190082262c3cc8483001a138c012806d11c50096026801b800e0144514800f80a2001c01b40098042003c012806f001207041fd851b099226dc014400f801e006c016400f8012009400780188013009c004838f00690026004802e804f0024017838b070e000c00fc08f0019002600f80270012000c1c2800d080200840d08025106a0ae400c805f03a601f439886a0804f0024001838d002600d200fc00900060e3401a4013800200b2004c18500120084014802500320184265802c801300240068389000200d2004c20f059206140478047002600445a8802100f601dc034800880272acc02887ca802301b40bc897c801310041fe80110012207c030808080031e240198013003e000402580030f1200341c280590072009c010401f8066000400c804b00061e24006838500b20f6c00f40278086009a00fc043003d009e38880268093014402b404580a22762021c073004900fe0068059007d00ae01e89b48037000400d8023800200ac1fc80450086000c1c6802307f20f141c684c500410116175802a8087000401a403b9342000a015c045016d000601d802b008a012c00182f50002077c0ee812f027a0f54006805704922be2015c043001a04f4000815503be0e6c049802a8087010c01dc03b005d010e1b9804b000601241ed8025055601b44d2403b8002067c01d80430312024c05b40738042018400c406d860200a200ac29b002901ae1b3801480d3089400a405785d2015a028c25500ad011604b8056803f02a400f892480730bdc00c4023807a06ca000c00102c5002e14c8014800300040eb8023016a04f4005806b02ca062c00681e307ee102452f89950065000609e8000804700e4068802300d2037c0f18aa100961e24001840900a2003402c8049070a011201cc0d1004601a40c581e315421e240258003001a0164024838500de1b7c0194023807205840eb80b7004501a606881d08073034450c81608047285405d40138026102400683f700060e14024800100d200e4011801480d30bfc511806880730034009840900060e14024800107ee297c01c8a3b00d900e622c803880db01a4014805701060032011ca5f0a36138c542831500e50006000830900461d040b240498436012202dc02d00ca0082024c00d0026000c1c2804900da00cc02d8021005a01c40e2406d805e004c204806d0052003402b806913e90126010800d0026000c1c2804907ee01fc0388a6f010b041c0204049802610240068029034e012402b806901070ab44d2802e8027086457a8012810303940574003800622fa03fc0030139004e001801280fb000c2e44073800601ca002c003000901ee00188c280f3000c06b4077800606da038c003018d01ae00181ec80d3000c07f4067800622ea02ec0031651016e001873c80b3000c3b9405380061612028c0030ebd010600186d0806b000c3a14033800620ca017c00310f500b600187fa8053000c454402780061f5a012c00311310086001879c8033000c332401180061caa006c00311890026001864e800f0ac402b400380f2002401080070006004445c882b104a2562003c021000e006403b850908fa0044004804100121fd4003800d00320082006c00d0006004401281c9004e298437b4027804a003400381c90006004401383d302260dfc1d1867a804f076c08b86f6804b001c006812b002207241d6811c801b01dc28484d30042069c003800d0012009401380290415009e00480070042003403b850909a600940d3802703c607740458215005d00a60f18026804b069c074813d1456015c5a28acb011627c41cd8381042a09244e8888c801b001c3c48025001a069c0018371002200541b48029079606e40168297010a1b4a016c025001a069c001802103720dc40088051005a001c0108025001a01dc28484d3034e00241c081e10492022c04b8057005e045410d8032805300840038025001a069c00181b900a60e741cd8027006a078c01486a1037d014e012800d034e000c01081b9000e01dc28484d306e20044004837d06fe092452480510416077402b80ef022a022c4a982dd1139014652380b10a4a0482019c8a505b100b60108007004a00340d3800306e2004400a836900120e6c01a802703c6082c1858115007a24e2013c0770a2612840048099105500960408021839a0874012800906ba008432d8027111900861ae8021004a000c00488b90cb61fd441588a300ba170c0e6820d002a0dc4117822512d225fc04380e51241008601680770a2600240038021027a069c32d885d1055009600480790f29008601086e70042)) (q (ReplayFast.packedGroup 4 0x40048213000200240018219005d000e01c80030002002c00c80050632137c0108b33003d000e0198003001a003c010802f000e00d4002801907be002c00e8017149d003e0048213000100360048af50001001e01a838f005d000e0008219001100060048215000600dc0038003001a0004011817b007200bc0158039000e05ec00183bd000a00f4214800b09c20c62006c05d000e000c010804100aa00ba003c00d006a0044010800707f200e401d400d802200a400c8001000e004401680050149001e0098009001a0004003806700a2003c1ad805680270044004800d0002008401c8003006a00f400289a109a201642708a51001d0036010805d0012001c008800307b600cc00c802d000a004c492849b070a022c024800c80270024014820d00220014016801900a600cc012814700ba00e400183db03d2079c009800d070a11fc0da8895149e041c181801500e9004e008800500120834009805113b2006c1a4822f142a0dc4490402580ba00440018039134200d2008c0210066008c001802d0022003403281e500690046004820d004601fc016805d002600940e9850d0e62006c35082cd00210096004820d000600d401e838d0062275c1758481004a13ac0138002802700cc009802300b6004c011802d004200d40018109007e) (ReplayFast.packedGroup 0 0x800915ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17509 : (runProg 6 (evenMask 217) (s17509,get4 s17509 0) p17509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h66 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s17509 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5594 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u62 Z3191 62),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z578,(R (R Z5759 u107 107) u124 124),Z578,Z578⟩,(R u71 Z2010 71),Z3568,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z873,(R Z7025 u70 70),Z873,Z873⟩,(R u48 Z2402 48),Z3833,(R Z5239 u96 96)⟩,⟨⟨(R u71 Z1169 71),Z7830,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4717 u63 63) u127 127),(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5626 u96 96),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1765,Z3372,(R Z4983 u96 96)⟩,⟨⟨Z652,(R (R Z5805 u107 107) u124 124),Z652,Z652⟩,(R u120 Z2068 120),Z3619,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z977,Z7472,Z977,Z977⟩,(R u57 Z2518 57),Z3877,Z5271⟩,⟨(R u57 Z1242 57),(R Z2877 u127 127),Z4778,Z5425⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u98 Z1845 98),Z3424,(R Z5012 u107 107)⟩,⟨⟨(R u7 Z714 7),(R (R Z5865 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2207,Z3707,(R Z5178 u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z7588 u28 28),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2620,Z4223,(R (R Z5309 u63 63) u127 127)⟩,⟨Z1389,(R u57 Z2944 57),Z4890,(R Z5464 u107 107)⟩⟩,⟨⟨⟨Z459,(R Z5719 u107 107),Z459,Z459⟩,(R (R Z1923 u69 69) u97 97),Z3491,(R Z5052 u124 124)⟩,⟨⟨Z770,(R Z6816 u68 68),Z770,Z770⟩,Z2336,Z3760,(R Z5202 u90 90)⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R Z7737 u28 28) u44 44),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,Z2676,(R Z4427 u96 96),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3018,(R Z4921 u90 90),(R (R Z5531 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5602 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z1674 1),Z3319,(R Z4957 u107 107)⟩,⟨⟨(R (R Z593 u68 68) u74 74),Z5775,(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,(R u71 Z2018 71),Z3579,(R Z5097 u84 84)⟩,⟨⟨Z882,(R Z7096 u74 74),Z882,Z882⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3859,(R (R (R Z5246 u63 63) u96 96) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z7849 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2781 62),(R Z4733 u84 84),(R Z5391 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5641 u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1788,Z3378,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u57 Z2086 57),Z3645,(R Z5142 u84 84)⟩,⟨⟨Z986,(R Z7499 u82 82),Z986,Z986⟩,(R u121 Z2544 121),(R Z4015 u107 107),(R Z5279 u107 107)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u128 (R u120 Z2913 120) 128),(R (R (R Z4798 u63 63) u90 90) u127 127),(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5694,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1871,Z3441,(R Z5023 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R Z6063 u28 28) u70 70),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3713,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z1077,(R (R Z7593 u28 28) u44 44),Z1077,Z1077⟩,Z2660,(R Z4271 u90 90),(R Z5317 u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R u57 Z2948 57),(R (R (R Z4903 u63 63) u124 124) u127 127),(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z515,Z5728,Z515,Z515⟩,(R Z1949 u34 34),Z3521,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u48 Z778 48),(R (R Z6843 u28 28) u68 68),(R u48 Z778 48),(R u48 Z778 48)⟩,(R (R Z2346 u110 110) u125 125),Z3778,(R Z5209 u96 96)⟩,⟨⟨(R u7 Z1132 7),(R Z7752 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2686,Z4515,(R Z5363 u90 90)⟩,⟨Z1556,(R u57 Z3033 57),Z4931,(R (R Z5550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R (R (R Z5607 u63 63) u96 96) u127 127),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u98 (R u66 Z1751 66) 98),Z3337,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z621,(R Z5781 u124 124),Z621,Z621⟩,(R u71 Z2023 71),Z3596,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z7253 u28 28) u44 44),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3863,Z5258⟩,⟨Z1199,Z2825,Z4745,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1816 u67 67) u107 107),Z3385,(R Z5000 u124 124)⟩,⟨⟨(R (R (R Z700 u70 70) u74 74) u110 110),(R Z5833 u124 124),(R (R (R Z700 u70 70) u74 74) u110 110),(R (R (R Z700 u70 70) u74 74) u110 110)⟩,(R u121 Z2115 121),Z3661,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z1032,(R (R Z7529 u28 28) u82 82),Z1032,Z1032⟩,(R Z2581 u34 34),Z4091,Z5288⟩,⟨Z1341,(R u128 (R u120 Z2924 120) 128),Z4820,(R (R (R Z5442 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5701 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1899,Z3447,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z6737 u68 68) u74 74),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2295,Z3733,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127)⟩,⟨⟨Z1089,(R Z7614 u44 44),Z1089,Z1089⟩,Z2664,Z4325,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨(R Z1469 u30 30),(R u121 Z2961 121),(R (R Z4908 u84 84) u96 96),(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R Z5741 u124 124),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,Z1977,Z3531,(R Z5067 u84 84)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z6866 u68 68),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R u62 Z2358 62),Z3789,Z5214⟩,⟨⟨(R u7 Z1141 7),(R (R Z7763 u28 28) u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4551 u63 63) u127 127),(R Z5368 u90 90)⟩,⟨Z1590,(R (R Z3093 u28 28) u64 64),(R Z4937 u90 90),Z5572⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5613 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u98 Z1755 98),Z3352,(R Z4979 u96 96)⟩,⟨⟨Z641,(R (R (R Z5788 u63 63) u124 124) u127 127),Z641,Z641⟩,(R u48 Z2041 48),Z3614,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127)⟩,⟨⟨Z971,(R Z7406 u82 82),Z971,Z971⟩,(R (R u48 (R Z2480 u44 44) 48) u64 64),Z3873,(R Z5266 u124 124)⟩,⟨(R u120 Z1224 120),(R u120 Z2852 120),(R Z4753 u84 84),(R (R Z5413 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5668,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1825,Z3412,Z5006⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R Z5856 u63 63) u127 127),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,(R (R Z2162 u34 34) u44 44),Z3679,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨Z1051,(R Z7564 u82 82),Z1051,Z1051⟩,(R Z2586 u34 34),(R Z4191 u90 90),(R Z5301 u124 124)⟩,⟨(R Z1365 u28 28),(R u57 Z2940 57),(R Z4834 u96 96),(R Z5455 u107 107)⟩⟩,⟨⟨⟨Z446,Z5711,Z446,Z446⟩,(R (R Z1919 u69 69) u97 97),Z3458,(R Z5045 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2319,Z3756,(R Z5197 u90 90)⟩,⟨⟨(R Z1098 u30 30),Z7631,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2669,Z4379,(R (R Z5342 u90 90) u96 96)⟩,⟨Z1490,(R u62 (R u57 Z2966 57) 62),(R Z4915 u84 84),(R Z5509 u96 96)⟩⟩,⟨⟨⟨Z551,(R (R Z5749 u63 63) u127 127),Z551,Z551⟩,(R u7 Z1995 7),Z3547,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6881 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 Z2365 62),Z3823,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u71 Z1158 71),(R Z7823 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2761,Z4627,(R Z5374 u90 90)⟩,⟨(R (R Z1603 u96 96) u127 127),(R u62 (R u57 Z3130 57) 62),(R (R Z4943 u90 90) u107 107),(R (R Z5583 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z5597 u63 63) u96 96) u127 127),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1630 u30 30) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4953 u96 96)⟩,⟨⟨Z579,(R (R (R Z5760 u63 63) u107 107) u127 127),Z579,Z579⟩,(R u71 Z2012 71),Z3569,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨Z875,(R (R Z7032 u44 44) u70 70),Z875,Z875⟩,(R u48 Z2406 48),Z3835,(R Z5241 u96 96)⟩,⟨⟨(R u71 Z1171 71),Z7831,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4719 u63 63) u127 127),(R (R Z5382 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R Z5631 u63 63) u96 96) u127 127),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1767,Z3373,(R Z4985 u96 96)⟩,⟨⟨Z653,(R (R (R Z5806 u63 63) u107 107) u127 127),Z653,Z653⟩,(R u120 Z2072 120),Z3620,(R Z5138 u84 84)⟩,⟨⟨Z980,(R Z7484 u44 44),Z980,Z980⟩,(R u57 Z2524 57),Z3878,Z5273⟩,⟨(R u57 Z1245 57),(R u128 (R u120 Z2909 120) 128),(R (R Z4783 u63 63) u127 127),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5683,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u98 Z1846 98),Z3425,Z5016⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2210 u44 44),Z3708,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z7590 u28 28),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2623,Z4231,(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨Z1391,(R u57 Z2945 57),(R (R Z4893 u63 63) u127 127),Z5467⟩⟩,⟨⟨⟨(R Z462 u2 2),(R Z5721 u107 107),(R Z462 u2 2),(R Z462 u2 2)⟩,Z1924,Z3495,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u48 Z771 48),(R (R Z6829 u28 28) u68 68),(R u48 Z771 48),(R u48 Z771 48)⟩,(R (R Z2342 u110 110) u125 125),Z3762,(R Z5204 u90 90)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R Z7739 u28 28),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,Z2680,(R Z4431 u96 96),(R Z5352 u90 90)⟩,⟨Z1553,(R u57 Z3020 57),Z4922,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5603 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1680 u34 34),Z3323,Z4958⟩,⟨⟨Z599,(R Z5777 u124 124),Z599,Z599⟩,(R u71 Z2019 71),Z3589,(R Z5109 u84 84)⟩,⟨⟨(R Z887 u2 2),(R (R Z7097 u28 28) u74 74),(R Z887 u2 2),(R Z887 u2 2)⟩,(R (R Z2449 u107 107) u112 112),Z3860,Z5247⟩,⟨⟨Z1182,Z7852,Z1182,Z1182⟩,(R u62 Z2789 62),(R Z4735 u90 90),(R Z5392 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1813 u67 67) u97 97) u107 107),Z3380,(R (R (R Z4990 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z676 u30 30),Z5824,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u57 Z2089 57),Z3647,(R Z5143 u84 84)⟩,⟨⟨Z989,(R (R Z7512 u28 28) u82 82),Z989,Z989⟩,Z2560,Z4055,(R (R Z5283 u107 107) u124 124)⟩,⟨(R (R Z1310 u28 28) u30 30),(R u128 (R u120 Z2921 120) 128),(R Z4800 u96 96),(R (R Z5434 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5696 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1879,Z3443,(R Z5024 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z6087 u44 44) u70 70),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2291 u107 107) u112 112) u124 124),Z3715,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1079,(R Z7594 u28 28),Z1079,Z1079⟩,Z2661,(R Z4275 u90 90),(R (R Z5318 u90 90) u107 107)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u121 Z2955 121),(R Z4904 u84 84),Z5484⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),(R Z5730 u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R Z1950 u34 34),Z3524,(R Z5062 u84 84)⟩,⟨⟨Z779,(R (R (R Z6844 u28 28) u44 44) u68 68),Z779,Z779⟩,(R u62 (R u48 Z2351 48) 62),Z3780,Z5211⟩,⟨⟨(R u7 Z1135 7),(R Z7753 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u120 Z2693 120),Z4523,(R (R Z5364 u90 90) u107 107)⟩,⟨Z1558,(R u57 Z3034 57),Z4933,(R Z5553 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R (R Z5608 u96 96) u107 107),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u98 Z1752 98),Z3339,Z4969⟩,⟨⟨Z628,(R (R Z5782 u63 63) u127 127),Z628,Z628⟩,Z2024,Z3610,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z7255 u28 28),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u48 Z2463 48),Z3864,Z5260⟩,⟨Z1203,Z2838,Z4746,(R (R Z5406 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1817 u67 67) u97 97) u107 107),Z3386,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5834 u63 63) u127 127),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z2136,Z3672,(R Z5149 u84 84)⟩,⟨⟨Z1038,(R (R Z7548 u44 44) u82 82),Z1038,Z1038⟩,Z2582,(R (R Z4119 u63 63) u127 127),(R Z5290 u124 124)⟩,⟨Z1355,(R u120 (R Z2927 u118 118) 120),(R Z4827 u96 96),Z5446⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5703 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1900,Z3452,Z5032⟩,⟨⟨(R u71 Z740 71),(R (R Z6783 u28 28) u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2310,Z3735,(R Z5193 u90 90)⟩,⟨⟨Z1092,Z7615,Z1092,Z1092⟩,Z2665,Z4327,(R Z5334 u90 90)⟩,⟨(R Z1470 u30 30),(R u121 Z2962 121),(R Z4910 u84 84),(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨Z546,(R (R Z5742 u63 63) u127 127),Z546,Z546⟩,(R u7 Z1986 7),Z3534,(R Z5068 u84 84)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z6874 u44 44) u68 68),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u62 (R u48 Z2360 48) 62),Z3805,Z5216⟩,⟨⟨(R u7 Z1143 7),(R (R Z7764 u28 28) u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2719,Z4567,(R Z5369 u90 90)⟩,⟨Z1591,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4939 u90 90) u96 96),Z5573⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u98 (R u66 Z1756 66) 98),Z3353,(R Z4980 u96 96)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u48 Z2048 48),Z3615,(R Z5132 u84 84)⟩,⟨⟨Z973,(R Z7413 u28 28),Z973,Z973⟩,(R u57 Z2509 57),Z3874,(R (R Z5267 u63 63) u127 127)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u120 Z2854 120),(R (R Z4755 u84 84) u96 96),(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5670 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1828,Z3413,Z5008⟩,⟨⟨(R u7 Z707 7),(R Z5858 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3689,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨Z1053,(R Z7568 u28 28),Z1053,Z1053⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4199,(R (R Z5302 u63 63) u127 127)⟩,⟨Z1369,(R u57 Z2941 57),(R (R (R Z4837 u63 63) u96 96) u127 127),Z5456⟩⟩,⟨⟨⟨Z450,Z5713,Z450,Z450⟩,(R (R Z1920 u69 69) u97 97),Z3469,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z6804 u68 68) u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2320,Z3757,(R Z5198 u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7693 u28 28) u44 44),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2670,Z4383,(R (R (R Z5343 u90 90) u96 96) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u62 (R u57 Z2970 57) 62),(R Z4917 u84 84),(R Z5515 u96 96)⟩⟩,⟨⟨⟨Z557,(R (R (R Z5752 u63 63) u124 124) u127 127),Z557,Z557⟩,(R u7 Z1996 7),Z3551,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z6961 u28 28) u70 70),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u62 Z2367 62),Z3824,Z5229⟩,⟨⟨(R u71 Z1161 71),Z7824,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2764,(R (R Z4689 u63 63) u127 127),(R Z5376 u90 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R u62 (R u57 Z3131 57) 62),(R Z4946 u90 90),(R (R (R Z5586 u63 63) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5598 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3317,Z4955⟩,⟨⟨Z582,Z5762,Z582,Z582⟩,(R u71 Z2013 71),Z3570,(R Z5091 u84 84)⟩,⟨⟨Z877,(R (R Z7082 u74 74) u82 82),Z877,Z877⟩,(R u48 Z2408 48),Z3854,(R Z5243 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R Z7844 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2777 62),(R (R (R Z4729 u63 63) u124 124) u127 127),(R (R Z5384 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5638 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1773,Z3375,(R Z4986 u96 96)⟩,⟨⟨Z657,(R (R (R Z5810 u63 63) u107 107) u127 127),Z657,Z657⟩,(R Z2078 u112 112),Z3627,(R (R Z5139 u84 84) u107 107)⟩,⟨⟨Z982,(R Z7490 u82 82),Z982,Z982⟩,(R u121 Z2535 121),Z3879,(R (R Z5276 u63 63) u127 127)⟩,⟨(R u57 Z1248 57),(R u120 Z2910 120),(R Z4784 u90 90),(R Z5431 u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5686 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u98 Z1855 98),Z3427,Z5017⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2213 u44 44),Z3710,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z7591 u28 28),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2632,Z4239,(R (R Z5314 u90 90) u96 96)⟩,⟨Z1392,(R u57 Z2946 57),(R (R Z4897 u63 63) u127 127),(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨Z503,(R (R (R Z5724 u63 63) u107 107) u127 127),Z503,Z503⟩,Z1928,Z3515,(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨(R u48 Z774 48),(R Z6837 u68 68),(R u48 Z774 48),(R u48 Z774 48)⟩,(R (R Z2344 u110 110) u125 125),Z3763,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z7749 u28 28),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,Z2681,(R (R (R Z4467 u63 63) u96 96) u127 127),(R Z5353 u90 90)⟩,⟨Z1554,(R u57 Z3021 57),Z4925,(R (R Z5541 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5604 u96 96),Z161,Z161⟩,(R u98 Z1749 98),Z3331,Z4960⟩,⟨⟨Z609,(R (R Z5778 u63 63) u127 127),Z609,Z609⟩,(R u71 Z2021 71),Z3591,(R Z5111 u84 84)⟩,⟨⟨Z926,(R (R (R Z7133 u28 28) u44 44) u74 74),Z926,Z926⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3861,Z5254⟩,⟨Z1187,(R u62 Z2790 62),Z4736,(R Z5393 u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1814 u67 67) u97 97),Z3382,Z4992⟩,⟨⟨(R Z677 u30 30),(R (R Z5827 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u57 Z2095 57),Z3651,(R Z5144 u84 84)⟩,⟨⟨(R Z996 u28 28),(R Z7520 u82 82),(R Z996 u28 28),(R Z996 u28 28)⟩,Z2567,Z4067,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨(R (R Z1311 u28 28) u30 30),(R u128 (R u120 Z2922 120) 128),Z4802,(R Z5435 u96 96)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5697 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1893,Z3445,(R Z5025 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z6734 u68 68) u74 74) u82 82),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3716,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z1082,(R Z7595 u28 28),Z1082,Z1082⟩,Z2662,(R Z4283 u90 90),(R Z5319 u90 90)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R u121 Z2956 121),(R (R Z4905 u84 84) u90 90),(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z5731 u63 63) u127 127),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,(R u98 Z1951 98),Z3525,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨Z785,(R (R Z6846 u28 28) u68 68),Z785,Z785⟩,(R u62 Z2354 62),Z3782,Z5212⟩,⟨⟨(R u7 Z1137 7),(R (R Z7759 u28 28) u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u120 Z2698 120),Z4531,(R Z5365 u90 90)⟩,⟨Z1559,(R u121 Z3059 121),(R Z4935 u124 124),(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5611 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u98 (R u66 Z1753 66) 98),Z3341,Z4975⟩,⟨⟨Z629,(R Z5784 u124 124),Z629,Z629⟩,Z2030,Z3612,(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7322 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R (R u48 (R Z2475 u44 44) 48) u64 64),Z3866,Z5262⟩,⟨(R Z1205 u56 56),(R (R Z2849 u56 56) u63 63),Z4747,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5659,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1818,Z3388,Z5002⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z5837 u63 63) u124 124) u127 127),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R (R Z2157 u34 34) u44 44),Z3675,(R Z5153 u84 84)⟩,⟨⟨Z1044,(R Z7550 u82 82),Z1044,Z1044⟩,(R Z2584 u34 34),(R (R Z4127 u84 84) u90 90),(R (R Z5291 u63 63) u127 127)⟩,⟨(R Z1363 u28 28),(R u57 Z2938 57),(R (R Z4829 u96 96) u107 107),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5704 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1905,Z3454,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z6793 u68 68) u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2316,Z3737,(R Z5194 u90 90)⟩,⟨⟨Z1095,(R Z7628 u44 44),Z1095,Z1095⟩,Z2666,Z4345,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨(R Z1472 u30 30),(R u121 Z2963 121),(R Z4911 u84 84),(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨Z547,(R (R Z5746 u63 63) u127 127),Z547,Z547⟩,(R u7 Z1990 7),Z3545,(R Z5069 u84 84)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z6875 u68 68),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u62 (R u48 Z2362 48) 62),Z3806,Z5218⟩,⟨⟨(R u7 Z1145 7),(R Z7766 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2740,(R (R Z4587 u63 63) u127 127),(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4940 u90 90),(R (R Z5576 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z5619 u96 96) u107 107),Z267,Z267⟩,(R u98 (R u66 Z1757 66) 98),Z3357,(R Z4981 u96 96)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5802 u107 107),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z2053 u56 56),Z3616,(R Z5133 u84 84)⟩,⟨⟨Z974,(R (R Z7449 u28 28) u44 44),Z974,Z974⟩,(R u57 Z2512 57),Z3875,(R Z5268 u107 107)⟩,⟨Z1235,(R u120 Z2855 120),(R Z4762 u84 84),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5671 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1837,Z3415,(R Z5010 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5859 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2202,Z3691,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127)⟩,⟨⟨Z1058,(R Z7578 u28 28),Z1058,Z1058⟩,Z2613,Z4211,(R (R Z5306 u63 63) u127 127)⟩,⟨Z1378,(R u57 Z2942 57),(R (R Z4858 u63 63) u127 127),Z5458⟩⟩,⟨⟨⟨Z452,(R Z5715 u124 124),Z452,Z452⟩,(R Z1921 u69 69),Z3471,Z5047⟩,⟨⟨(R u71 Z751 71),(R Z6807 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2321,Z3758,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z7695 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2674,Z4391,(R (R Z5346 u90 90) u96 96)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u62 (R u57 Z2971 57) 62),(R (R Z4919 u84 84) u124 124),(R (R (R Z5520 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z571 u28 28) u44 44),(R Z5755 u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u7 Z1997 7),Z3564,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z6997 u28 28) u44 44) u70 70),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u62 Z2368 62),Z3825,Z5231⟩,⟨⟨(R u71 Z1163 71),(R Z7827 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4691 u63 63) u127 127),(R Z5377 u90 90)⟩,⟨Z1614,(R u62 Z3181 62),(R Z4947 u90 90),(R Z5587 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5599 u96 96) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z1672 1),Z3318,Z4956⟩,⟨⟨Z591,(R (R Z5767 u63 63) u127 127),Z591,Z591⟩,(R u71 Z2016 71),Z3572,(R Z5096 u84 84)⟩,⟨⟨Z879,(R (R Z7084 u74 74) u82 82),Z879,Z879⟩,(R Z2427 u63 63),Z3858,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u71 Z1174 71),Z7846,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2780 62),(R (R (R Z4731 u63 63) u124 124) u127 127),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5639 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1787,Z3376,(R Z4987 u96 96)⟩,⟨⟨Z663,(R (R (R Z5813 u63 63) u107 107) u127 127),Z663,Z663⟩,Z2083,Z3642,(R Z5140 u84 84)⟩,⟨⟨Z983,(R (R Z7491 u28 28) u82 82),Z983,Z983⟩,(R u121 Z2538 121),Z3881,(R Z5277 u107 107)⟩,⟨(R u121 Z1274 121),(R u128 (R u120 Z2912 120) 128),(R (R Z4786 u90 90) u96 96),(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5693,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u98 Z1858 98),Z3437,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z6043 u70 70),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2283,Z3712,(R Z5183 u84 84)⟩,⟨⟨Z1076,(R Z7592 u28 28),Z1076,Z1076⟩,Z2637,(R Z4259 u90 90),(R Z5316 u90 90)⟩,⟨Z1393,(R u57 Z2947 57),(R (R Z4900 u63 63) u127 127),(R Z5473 u107 107)⟩⟩,⟨⟨⟨Z514,Z5726,Z514,Z514⟩,(R Z1945 u34 34),Z3519,(R Z5059 u84 84)⟩,⟨⟨(R u48 Z777 48),(R (R Z6841 u28 28) u68 68),(R u48 Z777 48),(R u48 Z777 48)⟩,(R (R Z2345 u110 110) u125 125),Z3776,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨Z1129,(R (R Z7750 u28 28) u44 44),Z1129,Z1129⟩,Z2682,(R (R Z4509 u63 63) u127 127),(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨Z1555,(R u57 Z3022 57),Z4926,Z5546⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R (R Z5606 u96 96) u124 124),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u98 Z1750 98),Z3333,Z4962⟩,⟨⟨Z620,Z5779,Z620,Z620⟩,(R u71 Z2022 71),Z3593,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z7217 u28 28),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R (R Z2451 u112 112) u127 127),Z3862,(R (R Z5257 u63 63) u127 127)⟩,⟨Z1193,(R u62 Z2792 62),(R Z4738 u96 96),(R (R Z5395 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5648 u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1815 u67 67) u97 97) u107 107),Z3384,Z4998⟩,⟨⟨(R Z678 u30 30),(R (R Z5831 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u57 Z2097 57),Z3656,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z1023,(R (R (R Z7527 u28 28) u44 44) u82 82),Z1023,Z1023⟩,Z2573,Z4083,Z5286⟩,⟨(R (R Z1314 u28 28) u30 30),(R u120 Z2923 120),Z4807,(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5700 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1897,Z3446,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z6735 u68 68) u74 74),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z2294 u112 112) u124 124),Z3722,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨Z1088,(R Z7596 u28 28),Z1088,Z1088⟩,Z2663,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z5321 u90 90)⟩,⟨Z1447,(R u121 Z2957 121),(R Z4906 u84 84),Z5495⟩⟩,⟨⟨⟨(R (R Z544 u67 67) u107 107),Z5739,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),Z3528,(R Z5065 u84 84)⟩,⟨⟨Z795,(R (R Z6865 u44 44) u68 68),Z795,Z795⟩,(R u62 Z2356 62),Z3783,(R Z5213 u107 107)⟩,⟨⟨(R u7 Z1139 7),(R Z7761 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u120 Z2704 120),(R (R Z4549 u63 63) u127 127),(R Z5367 u90 90)⟩,⟨(R Z1579 u63 63),(R (R Z3092 u44 44) u64 64),(R (R Z4936 u63 63) u127 127),(R (R Z5565 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5612 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u98 (R u66 Z1754 66) 98),Z3351,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z635,(R (R Z5785 u63 63) u127 127),Z635,Z635⟩,(R u48 Z2035 48),Z3613,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z7401 u28 28) u82 82),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R (R u48 (R Z2477 u44 44) 48) u64 64),Z3868,Z5264⟩,⟨(R u120 Z1212 120),(R (R Z2850 u56 56) u63 63),(R (R Z4750 u63 63) u127 127),(R (R (R Z5411 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z334,(R (R Z5662 u63 63) u127 127),Z334,Z334⟩,Z1824,Z3390,(R Z5003 u107 107)⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R Z5855 u124 124),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,(R Z2159 u44 44),Z3677,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z1046,(R (R Z7562 u44 44) u82 82),Z1046,Z1046⟩,(R Z2585 u34 34),(R Z4151 u84 84),Z5299⟩,⟨(R Z1364 u28 28),(R u57 Z2939 57),(R Z4832 u96 96),Z5454⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1911,Z3456,Z5043⟩,⟨⟨(R u71 Z745 71),(R (R Z6795 u68 68) u82 82),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2318,Z3739,(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R Z1097 u30 30),Z7630,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2668,Z4347,(R (R Z5341 u90 90) u96 96)⟩,⟨Z1487,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4912 u84 84) u107 107),(R (R (R Z5508 u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨Z548,(R Z5748 u124 124),Z548,Z548⟩,(R u7 Z1992 7),Z3546,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R Z6879 u44 44) u68 68),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R u62 (R u48 Z2364 48) 62),Z3820,(R Z5220 u124 124)⟩,⟨⟨(R u7 Z1149 7),(R Z7768 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2744,(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z5373 u90 90) u107 107)⟩,⟨(R (R Z1602 u96 96) u127 127),(R u62 (R u57 Z3129 57) 62),(R Z4942 u90 90),(R (R Z5580 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u98 (R u66 Z1758 66) 98),Z3359,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5803 u107 107),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u120 Z2059 120),Z3618,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨Z976,(R Z7451 u28 28),Z976,Z976⟩,(R u57 Z2515 57),Z3876,Z5269⟩,⟨(R u57 Z1239 57),Z2863,(R (R (R Z4767 u63 63) u84 84) u127 127),(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5676 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1839 u34 34) u44 44),Z3422,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2204,Z3696,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z1064,Z7586,Z1064,Z1064⟩,Z2619,Z4215,(R Z5308 u124 124)⟩,⟨Z1388,(R u57 Z2943 57),Z4864,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨Z456,(R (R Z5716 u63 63) u127 127),Z456,Z456⟩,(R (R Z1922 u69 69) u97 97),Z3488,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z6808 u28 28) u68 68),Z758,Z758⟩,Z2332,Z3759,(R Z5200 u90 90)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z7728 u44 44),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2675,(R (R Z4419 u63 63) u127 127),(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4920 u63 63) u84 84) u127 127),Z5528⟩⟩,⟨⟨⟨(R (R Z572 u28 28) u44 44),(R Z5756 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u71 Z2007 71),Z3566,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨Z866,(R (R Z6999 u28 28) u70 70),Z866,Z866⟩,Z2401,Z3830,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7828 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4707 u63 63) u127 127),(R (R Z5380 u90 90) u124 124)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 Z3182 62),(R (R Z4950 u90 90) u124 124),(R Z5588 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17509 ok17509)
