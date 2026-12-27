import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s39376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 891813892429758502) (lf 57349)) (node (lf 2886000675) (lf 1080983766396960858) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1117004865827602484) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 1103500665894404116) (lf 6913024067) (lf 6913024067))) (node (node (lf 1122437) (lf 3424615) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 778319) (lf 9371900852629469298742) (lf 778319) (lf 778319)) (node (lf 1941733) (lf 1103492971191943216) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 116553870016523) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 918839882200645672) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65426780905495) (lf 1144039658134208570) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 7969786148149640167432) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878684649324680) (lf 981884783385329718) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823216705591) (lf 7896161321232462676012) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 9372062999808240975958) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 6125057705276382412822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335429) (lf 3162439) (lf 909834889216999492) (lf 1335429)) (node (lf 29140078370853) (lf 774704901304713244) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 1144031961552699444) (lf 127008023044291) (lf 127008023044291)) (node (lf 125909316706469) (lf 1103472078994309146) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 9150593952646429409308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510190609) (lf 9371981917422762115126) (lf 6510190609) (lf 6510190609)) (node (lf 13503521126143398363182) (lf 1103490773510832196) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 94561892663307) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1008923970718318632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 9371900858127027437632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783927) (lf 7231790286609372577804) (lf 17114783927) (lf 17114783927))) (node (node (lf 981870491076804746) (lf 119855827861562) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287656622) (lf 9150593961442522431532) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701903) (lf 9150666049822886068324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 8191327228716233981974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175202411205714526218) (lf 1080990361923141684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007335) (lf 1103473179177041956) (lf 15504007335) (lf 15504007335))) (node (node (lf 385035) (lf 9060024331) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1026932871938015290) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452495) (lf 6124949611188743929864) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 116557292929076) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 1008900880973856812) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 9371927886321861476428) (lf 136903762043093) (lf 136903762043093)) (node (lf 16376496348) (lf 855760899175350284) (lf 16376496348) (lf 16376496348))) (node (node (lf 120956816408724) (lf 136348770959418) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 1035927976698888244) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 1103490769484300296) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 891803990382395424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 954848888547131420) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 7527136373262611120182) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712081637) (lf 1103490771497566246) (lf 16712081637) (lf 16712081637))) (node (node (lf 1433759) (lf 1026906486007955484) (lf 1433759) (lf 1433759)) (node (lf 62125695639569) (lf 100059450884136) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531272257522401300) (lf 1080981565829988410) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1666396739890462770) (lf 6493992579054663139336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 131950455947316) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834533905444192282) (lf 1008900880973905964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909840411) (lf 9371981933915436531796) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 738671705165398036) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 954868679756480564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1103492968776024076) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 1071957877524906022) (lf 548869)) (node (lf 11208532131) (lf 1117015862219309152) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1008922871206674484) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 1103472078725873686) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 8855392004271011168284) (lf 3020251149) (lf 3020251149)) (node (lf 7449731147) (lf 9371909859828724056118) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 134702926594110) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 125353386082344) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026926274868150312) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1117024657037197370) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 8191246156226359771144) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 1116992772206690358) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672799) (lf 9150539918246993887276) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 8486529214475047567450) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8191093041535610290198) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3293511) (lf 999917876880851032) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 7527046286976412385308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630405) (lf 1080983764853276724) (lf 1630405) (lf 1630405)) (node (lf 9003074083391570215076) (lf 134701180551200) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 9371981903129110954012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271052682756112) (lf 963875879145439290) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16175194343) (lf 1103512763743715396) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1026943867054456872) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 9371909865326282195008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957162926262) (lf 8191020978444014092300) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143888236557) (lf 123151745237003) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 9371972904725949218860) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364418591) (lf 1103458883646619656) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 855768595756744730) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1026906483658752028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 1144046255204073524) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781959) (lf 1103486373316771876) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723245044590002182) (lf 85765396856839) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 100059182432296) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1144026463994478650) (lf 14430134467) (lf 14430134467)) (node (lf 7584210993) (lf 6051198663690790535176) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256632915856606773254) (lf 119855827861556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1116987273641361452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 8412679184486756958292) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640382) (lf 828759097855049740) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 963875882433953856) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 105557411708980) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 1103512759717183496) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 118759604551712) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 1026906483658801180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886871693) (lf 8412580088802280210486) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355549855972) (lf 1103512761730449446) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1026920777309929512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406084) (lf 1026940568519524410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 7453223270889304653832) (lf 2007219) (lf 2007219))) (node (node (lf 12416376981) (lf 136347495333899) (lf 12416376981) (lf 12416376981)) (node (lf 483357) (lf 1116987273641410604) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 9150566962934502342742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 972858889278324756) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 981902375571374166) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 1026926274868150324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510288929) (lf 1103464382010146836) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 909828290805055524) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 8191327237512327004198) (lf 548875)) (node (lf 11476983971) (lf 1144050653854679160) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 1117009263874179124) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007331) (lf 1103486372377247766) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3408241) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8412679153700431380508) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8412724203990356328502) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 134704671424600) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 139647037456424) (lf 12013707411) (lf 12013707411)) (node (lf 100067571941522) (lf 1117004865827602472) (lf 100067571941522) (lf 100067571941522)) (node (lf 119311441649815) (lf 8043699256020504772672) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 112155286781959) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251522628260181950494) (lf 8412679162496524402732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 7969741119849947774998) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 8486276978811053899804) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630345) (lf 1035951066443415604) (lf 1630345) (lf 1630345)) (node (lf 65428391780423) (lf 16443179040) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 819749693805658152) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1035933474257109050) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 1103500669518282826) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537312403) (lf 9060171828) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 1144039658134208552) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 8855419045659984740416) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 6051225687487578062860) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 125353654517818) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272048) (lf 9372062976718496792620) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424395685918) (lf 134699301470216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326231) (lf 8191210137324945391642) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1144000075715215388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 954863182198292534) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941383) (lf 1103500666968145956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 819740903148535836) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 116553870114856) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 1026937269984591930) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177905) (lf 6051207670890045292552) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546408279781031942) (lf 123154362794036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 8412724220483030745172) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 972878683977744396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 1035933476472012864) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 119852807700532) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 134699569905676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227943) (lf 999917870841004064) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144000075715264540) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 8043699250522946633782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040681643) (lf 1103492970789290026) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731785) (lf 9328558120) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 116553870164008) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 1144034160575987770) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859795) (lf 7010510420318724866056) (lf 1859795) (lf 1859795))) (node (node (lf 14564139159) (lf 139646432870411) (lf 14564139159) (lf 14564139159)) (node (lf 434221) (lf 8412580083304722071596) (lf 434221) (lf 434221)) (node (lf 122610245066907) (lf 9150593984532266614870) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 1026938371845161046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 1144019866924613684) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958095064) (lf 1103473178103300116) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244337) (lf 7969849213937586257956) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8191327243009885143088) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 963856087935942684) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 1026938369496236084) (lf 15503777987) (lf 15503777987)) (node (lf 195719848542276) (lf 1103500666028621846) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 9371954895824997842998) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 1103490773108179006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 94567328546860) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 1026937269984591912) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 7896161332227578953792) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 6272559594774731063308) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 116557292929082) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117039) (lf 8412697176895033917484) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 9371981940512506298464) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 819740897712701468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777801) (lf 1035953265466703924) (lf 1777801) (lf 1777801)) (node (lf 13208400238163494748198) (lf 134703730999328) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 954875276826345530) (lf 5704933395) (lf 5704933395)) (node (lf 16040911055) (lf 1103512765488545886) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 105557411659787) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 918828887084269612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248956297302) (lf 9371972915721065496640) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1121531563521802424) (lf 7969687071156861091852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86322065875085) (lf 131950455947322) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953518256) (lf 954863182198259764) (lf 12953518256) (lf 12953518256)) (node (lf 140202833862875) (lf 1103478674856214536) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 101166075904032) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 8486322014807327686684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996997) (lf 1026920777309962294) (lf 5167996997) (lf 5167996997)) (node (lf 1892581) (lf 1103478676869480486) (lf 1892581) (lf 1892581))) (node (node (lf 1695883) (lf 918820094950866972) (lf 1695883) (lf 1695883)) (node (lf 62125695688745) (lf 125351036878888) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 1144030862041055290) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 738665108095631368) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 125351036878859) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 864785690750566444) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843417) (lf 9371954912317672259668) (lf 1843417) (lf 1843417)) (node (lf 140204243271870) (lf 6125012668180596998164) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228112407) (lf 1008922873824018516) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 131948912001076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161194654) (lf 1103478675124649996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3408169) (lf 7969741127546529169444) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740061023700435124228) (lf 3506533) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994520702000933650442) (lf 9150449837458353291292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062970472097415308) (lf 7896161326730020814902) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130857723052202) (lf 134702523875376) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 270353) (lf 9328607272) (lf 270353) (lf 270353)) (node (lf 864788446912544912) (lf 125351036928040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1117015860944044090) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 8781397851398063046664) (lf 2040053) (lf 2040053))) (node (node (lf 14564139145) (lf 864791193073483830) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 8265060173910305767468) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 9371972927815693402198) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 8191246162823429537812) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516209168) (lf 1117010364661170262) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13758931077) (lf 1008918473160097844) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 1103486372243030036) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7305703377987562766374) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 909828290939273254) (lf 90117)) (node (lf 3422871587) (lf 1144034161180262490) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 1144026463994478644) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 1103503964429336596) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (node (lf 26941055131685) (lf 8043735265026314502172) (lf 26941055131685) (lf 26941055131685)) (node (lf 909391) (lf 8265105215404137693238) (lf 909391) (lf 909391)) (node (lf 1941709) (lf 1103500667773452336) (lf 1941709) (lf 1941709))) (node (node (lf 96766755176584) (lf 117656804573224) (lf 96766755176584) (lf 96766755176584)) (node (lf 3691421747) (lf 954868679756480552) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1080990361923141690) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 855785093397463048) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605059720) (lf 1026920779659116598) (lf 118759605059720) (lf 118759605059720)) (node (lf 69823216705583) (lf 8265096202707324796972) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 8412724223781565628506) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597573) (lf 3211591) (lf 972885284000301124) (lf 1597573)) (node (lf 55528357437477) (lf 6715389547731715719196) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 1008926169741606964) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 134702523695130) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9371954881531346681884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583932433) (lf 9372062982216054931510) (lf 7583932433) (lf 7583932433)) (node (lf 13503584177088541343790) (lf 1103492972534120516) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46731190509587) (lf 94567328596012) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 1026938369496236072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 8043744292016778559552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7305577262904345001996) (lf 16577781975) (lf 16577781975))) (node (node (lf 981871590588432522) (lf 119852807700491) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287656606) (lf 9371954890327439704108) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451415) (lf 9372063007504822370404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 738675003700281370) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 963856087936040988) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 1117019159478976564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577847527) (lf 1103475378200330276) (lf 16577847527) (lf 16577847527))) (node (node (lf 385055) (lf 9060122635) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1080958476085461032) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1035940071326974010) (lf 14295916739) (lf 14295916739)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371475) (lf 116553870114827) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 1026915279751774252) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 9150666036628746534988) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 972854491231813644) (lf 2089087) (lf 2089087))) (node (node (lf 120956816408716) (lf 139647037456442) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570617411) (lf 1080963973643681844) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862863) (lf 1103492968507588616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 972868784883023904) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 963856087936090140) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 7896071254737473241142) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974501) (lf 1103492970520854566) (lf 1974501) (lf 1974501))) (node (node (lf 1695903) (lf 1026906483658555403) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 864791188308672552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1117010363385823290) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 828752500516749320) (lf 2023669) (lf 2023669))) (node (node (lf 118209782210711) (lf 131948911951883) (lf 118209782210711) (lf 118209782210711)) (node (lf 532539) (lf 1026915279751823404) (lf 532539) (lf 532539)) (node (lf 1558297154224275530) (lf 9150666041026793046100) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 747678904554356756) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150469) (lf 963875879145439284) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510338137) (lf 1103500665357533196) (lf 6510338137) (lf 6510338137)) (node (lf 3244331) (lf 7305703376888051138596) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3162431) (lf 8191237165519779430438) (lf 155655)) (node (lf 11476967587) (lf 1144037459715145824) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1026937269984591924) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8265123229802647207990) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 134703329247300) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 126452897726504) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 1144019866924613672) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 1144046255204073530) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8191327221019652587528) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 1144014369970962486) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 9371900847131911159852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 9371972930014716657754) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 6494001593950499291158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191327250706466537534) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277897) (lf 1117012562409111604) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 134701314785312) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877428752) (lf 981890277923356730) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 17114734831) (lf 1103500669249847366) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801122309) (lf 100064618266676) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 8265123235300205346880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8781316788803793485836) (lf 2039929) (lf 2039929))) (node (node (lf 2214830107) (lf 123154631229498) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 8855473077860397006892) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664186958) (lf 1103463281693196296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227927) (lf 972862187813208090) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1035913683047710748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1144050653250650164) (lf 13758980291) (lf 13758980291)) (node (lf 16577781927) (lf 1103489671851704356) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 85770967089180) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 3892740136) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 963886874261880890) (lf 14430134419) (lf 14430134419)) (node (lf 202317723713584) (lf 6124985639985762959368) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256777031044682629126) (lf 119852807651339) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 1144008871808237612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777879) (lf 8855401042256591503444) (lf 1777879) (lf 1777879)) (node (lf 1720444884563509310) (lf 855785093665898508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 981890277923356679) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 112155286782004) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1103463281961631756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 972881979022753824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 1035913683047759900) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121509793800333) (lf 8486367065097252634678) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906463915) (lf 1103478677137915946) (lf 15906463915) (lf 15906463915))) (node (node (lf 1140957193) (lf 1144000076319801372) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1144014369366392872) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406036) (lf 1035947767908483130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023651) (lf 7969732104954111623176) (lf 2023651) (lf 2023651))) (node (node (lf 14563860629) (lf 136348770959412) (lf 14563860629) (lf 14563860629)) (node (lf 532533) (lf 1144008871808286764) (lf 532533) (lf 532533)) (node (lf 122610379350219) (lf 8412724221582542372950) (lf 122610379350219) (lf 122610379350219)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391))) (node (node (lf 999903581552459926) (lf 1008923973335646294) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758931139) (lf 1035933474257109044) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315872) (lf 1103466581033435156) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391789) (lf 972878685588357156) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8781650069469870669862) (lf 286739)) (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1144030862041055284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 1103489670912180246) (lf 1859779) (lf 1859779))) (node (node (lf 1400971) (lf 3441009) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 9150548916650155622428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8486511180285328752694) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 134705074077790) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 94561490010119) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 1144026463994478632) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 8265060184905422045248) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 666609712812425228) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 112159246352442) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 8486466138791496826924) (lf 106115691372719) (lf 106115691372719)) (node (lf 8265136760400524181660) (lf 9150612004428334268512) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162383) (lf 8191102048734865047574) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 8855211860285916020764) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777861) (lf 1080987063388209204) (lf 1777861) (lf 1777861)) (node (lf 61029808136231) (lf 134702925594656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 94561892663336) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1080969471201902650) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 1103512764146368586) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408787) (lf 3892740107) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 819749693805723692) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 8486511185782886891584) (lf 66526963769431) (lf 66526963769431)) (node (lf 25233924184) (lf 6125012663782550487052) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214830101) (lf 126452897726522) (lf 2214830101) (lf 2214830101)) (node (lf 106115624272048) (lf 100059450884148) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658223678075989245982) (lf 1103472077786349576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162395) (lf 8191327230915257237530) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360931) (lf 819740897981153308) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504387) (lf 963870381587251254) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 85770967138332) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 117653515960360) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1035944469373550650) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 7305586267904576503816) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671546515) (lf 123151745187851) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 8412535047308448284716) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 8486511196778003169364) (lf 16711885013) (lf 16711885013)) (node (lf 140204310257855) (lf 8191327223218675843084) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 1144019867529101376) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 123151745237044) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579551) (lf 1103472078054785036) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260711) (lf 6494001601647080685604) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 7527136358968959959068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15235375275) (lf 1103500667370799146) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 100059182333963) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 117653516009512) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 1026943867054456890) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 12416360585) (lf 100064618299446) (lf 12416360585) (lf 12416360585)) (node (lf 434205) (lf 8486367059599694495788) (lf 434205) (lf 434205)) (node (lf 122610245001371) (lf 9371954913417183887446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7305658332095684329492) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 1035945571099918422) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 954875276826345524) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313244) (lf 1103475377126588436) (lf 15101313244) (lf 15101313244)) (node (lf 3309873) (lf 8191327236412815376420) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 882809992917844030) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1008892084880736284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101703) (lf 1035945568885194804) (lf 14430101703) (lf 14430101703)) (node (lf 195719848542244) (lf 1103503964563554326) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 9371927859933582409756) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 9150611981338590085174) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574799) (lf 1103492972131467326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 819749699241558060) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1035944469373550632) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8043735284817523802176) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 116553870163979) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117023) (lf 8855419034664868462636) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690001999) (lf 9150666047623862812768) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 85765799706652) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760544960648) (lf 1080989262411497524) (lf 118760544960648) (lf 118760544960648)) (node (lf 13208400242012120989734) (lf 134704670638112) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 963864884028997672) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 963882476215304250) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 112159246352436) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 954857684640104492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297300) (lf 9371981922920320254016) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2007277) (lf 738667307118886924) (lf 2007277) (lf 2007277))) (node (node (lf 121506572230805) (lf 131948912001035) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 963870381587218484) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 134702523547656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 999889283538255904) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996941) (lf 1035927976698921014) (lf 5167996941) (lf 5167996941)) (node (lf 16712081639) (lf 134702523793446) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302663) (lf 954848891969896476) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 131948911951912) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531272257522516036) (lf 1008923970718318650) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811091) (lf 747672307484590088) (lf 811091) (lf 811091))) (node (node (lf 14429708439) (lf 126452897726516) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 918828887084318764) (lf 4228341787) (lf 4228341787)) (node (lf 16711950553) (lf 8486529211176512684116) (lf 16711950553) (lf 16711950553)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596055) (lf 1008922871206674443) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 136347495383092) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 134702523580428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457321) (lf 6494019616045590200356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972292462395396) (lf 3539301) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745468587) (lf 9371810766343270563868) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 129757540335786) (lf 1103486374122078256) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 401425) (lf 105562176487464) (lf 401425) (lf 401425)) (node (lf 1080969475564880044) (lf 131948912001064) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 1144037459110920250) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007269) (lf 6494019600652427411464) (lf 2007269) (lf 2007269))) (node (node (lf 101165137297544) (lf 918834388602028086) (lf 101165137297544) (lf 101165137297544)) (node (lf 69823350956091) (lf 8412634126500250615852) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253801626) (lf 9150621006130030886998) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 693636808134836246) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 1026932871938015284) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7969786164642314584102) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 972878685722574886) (lf 155653)) (node (lf 6644097059) (lf 1026943867054456839) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 963886874261880884) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 1103512760522489876) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3539303) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8265096193911231774748) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8486466144289054965814) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 1103503966308384816) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 119855827861544) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 981890277923356712) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1117019159478976570) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479))) (node (node (lf 118759605043336) (lf 1035927978913873974) (lf 118759605043336) (lf 118759605043336)) (node (lf 69823216705567) (lf 8412670155297269645356) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853149) (lf 8486511200076538052698) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 7231862349700968775702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3227975) (lf 972886383511928902) (lf 1204359)) (node (lf 55528894308389) (lf 774704901707366428) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1026940568519524404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 1103492969715548186) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 9150611967044938924060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096273) (lf 918839882200645690) (lf 7584096273) (lf 7584096273)) (node (lf 110621361578709332299202606) (lf 1103500669115629636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801122323) (lf 981879285827190828) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503480342) (lf 1117010363385823272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 8265105220901695832128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 119856096297018) (lf 1286173) (lf 1286173)) (node (lf 1144019871287591070) (lf 8855464070661142249516) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 9372063008604333998182) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 747682203089240090) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 981870486713958428) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 1144040757645852724) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 1103478676735262756) (lf 16040911047) (lf 16040911047))) (node (node (lf 647199) (lf 117656804573195) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1116987273641295912) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1080976068271767610) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 5682263782215928414216) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832446984211) (lf 116557561364532) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 1035922479140732972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 9372062994310682837068) (lf 15101272279) (lf 15101272279)) (node (lf 69826438225983) (lf 828752500785184780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990878240020267148) (lf 139646432919563) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1116992771199516724) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862815) (lf 1103500665089097736) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326241) (lf 999890383049900064) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 981870486714007580) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 8043645207327418089526) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040037) (lf 1103500667102363686) (lf 2040037) (lf 2040037))) (node (node (lf 1695919) (lf 1035913685262712860) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 963870381587218472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237829) (lf 1144031961552699450) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007267) (lf 7231862342004387381256) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 131950724382772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483381) (lf 1035922479140782124) (lf 483381) (lf 483381)) (node (lf 1558297154224275482) (lf 8412697199984778100822) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 765693303332274196) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1117009265149542484) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 981890277923356724) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018337) (lf 1103503963892465676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 7453277329477995986980) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 7969885243834116915238) (lf 155659)) (node (lf 12013838499) (lf 1080989263955099748) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 1035944469373550644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892579) (lf 1103478675795738646) (lf 1892579) (lf 1892579))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 3020201997) (lf 8043744272225569259548) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 8412697182392592056374) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 134703463465030) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 126453166161960) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 963882476215304232) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1144050653250650170) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 8781650052977196253192) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 105562176487482) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 8043744281021662281772) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 9371981937213971415130) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3162443) (lf 8191327255104513048646) (lf 1335435)) (node (lf 125905692565667) (lf 8264916049926136627228) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777863) (lf 1144034160575987764) (lf 1777863) (lf 1777863)) (node (lf 61029808365639) (lf 134701583253536) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 9372026939125384740892) (lf 3288719403) (lf 3288719403)) (node (lf 1513271053890732048) (lf 1008911876090232890) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16175194319) (lf 1103503967784779846) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931262867980292) (lf 100059182432267) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 1117015860944044072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8412697187890150195264) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 5682272791614206427148) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 125353386082362) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 9371981911925203976236) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 1103464381204840456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1080949679992504348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 864791188308705334) (lf 14698520779) (lf 14698520779)) (node (lf 15503777959) (lf 1103490771363348516) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187975) (lf 85765396856843) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 105557411659816) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 981901273039798330) (lf 14698569923) (lf 14698569923)) (node (lf 16175194349) (lf 6493920521460625080328) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777044238822162438) (lf 119856096297012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 819749694074175532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 9150548947436481200212) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884026638398) (lf 882806691430170636) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214846487) (lf 1008911876090232843) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 116553870164020) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 1103464381473275916) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 999903577189629984) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 1080949679992553500) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130305886822541) (lf 9150449851752004452406) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040878283) (lf 134702523826218) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731789) (lf 9060122664) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 105557411708968) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1080983764853276730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 12416376969) (lf 139646432870407) (lf 12416376969) (lf 12416376969)) (node (lf 532525) (lf 7527136367765052981292) (lf 532525) (lf 532525)) (node (lf 122610379350171) (lf 8486511197877514797142) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777233) (lf 1008923970718318603) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295802051) (lf 1080969471201902644) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212121) (lf 134700106776596) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 999900283352629284) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 855785096081817648) (lf 548883)) (node (lf 15235080355) (lf 85765396955164) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 981902372551442484) (lf 13893165251) (lf 13893165251)) (node (lf 1859747) (lf 1103490770423824406) (lf 1859747) (lf 1859747))) (node (node (lf 1663115) (lf 3457393) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 9371909845535072895004) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 8855446061760190873654) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 134706147819630) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 94567060111404) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 963886874261880872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631447) (lf 8486421113790339317824) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 6051198665889813790732) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407194837147) (lf 112155286781963) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 9150548925446248644652) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 9371972933313251541088) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7305676347593705472022) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564237449) (lf 1117015860944044084) (lf 14564237449) (lf 14564237449)) (node (lf 13208400242012121219142) (lf 134703328296992) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 864785690750451752) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1116998268757737530) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 1103503968992739416) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670547) (lf 9328607284) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 94561892728876) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130777) (lf 6272586616372495335436) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214830093) (lf 126450682773515) (lf 2214830093) (lf 2214830093)) (node (lf 12953567416) (lf 864791188308672564) (lf 12953567416) (lf 12953567416)) (node (lf 123710025195735) (lf 1103473177297993736) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 747687700647411744) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 7896026204447548293148) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 981884780365168694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 1103512761596231716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 85765799510027) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 119852807651368) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1080980466318344250) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 123154631229492) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8855256905078282829868) (lf 16711622839) (lf 16711622839)) (node (lf 1777877) (lf 8855446078252865290324) (lf 1777877) (lf 1777877)) (node (lf 140203773386943) (lf 5682272796012252938260) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 963886877550231636) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 125351036928052) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194702) (lf 1103473177566429196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309863) (lf 828753601907441700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 8412580074508629049372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062970472097464460) (lf 9150503894947532996662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130857723248842) (lf 1103503965905731626) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139273) (lf 9060171816) (lf 139273) (lf 139273)) (node (lf 132503030833297) (lf 119852807700520) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1035951066443415610) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 7969741112153366380552) (lf 1728691) (lf 1728691))) (node (node (lf 14563844233) (lf 100059450884107) (lf 14563844233) (lf 14563844233)) (node (lf 368669) (lf 8855301941074556616748) (lf 368669) (lf 368669)) (node (lf 120410684874907) (lf 8486529212276024311894) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 8191102047635353419796) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 1080981567373705302) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867589) (lf 963882476215304244) (lf 14295867589) (lf 14295867589)) (node (lf 15101313240) (lf 1103478675661520916) (lf 15101313240) (lf 15101313240)) (node (lf 3326257) (lf 828755801064947750) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 891817192172601406) (lf 1138821)) (node (lf 1351717) (lf 1026906483658653724) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1080981565829988404) (lf 15503843527) (lf 15503843527)) (node (lf 1603336999258325028) (lf 1103512760656707606) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 7584096335) (lf 9371972910223507357750) (lf 7584096335) (lf 7584096335)) (node (lf 69826572574767) (lf 1103500668712976446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 94561892663303) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 1117009263874179112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068439) (lf 8265096213702441074752) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 828743704692031500) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 116557561364538) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833759) (lf 8412724198492798189612) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 9372063005305799114848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 8191210135125922136086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 864776894657495068) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1117018059967332404) (lf 1663051) (lf 1663051)) (node (lf 16040911075) (lf 134705073340448) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 981896874993221690) (lf 5839151123) (lf 5839151123)) (node (lf 17114718415) (lf 5682227753418909384712) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 112155286732811) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 963864884029063212) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 9372062987713613070400) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007261) (lf 747674506507845644) (lf 2007261) (lf 2007261))) (node (node (lf 121506572181645) (lf 136348502523962) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1008906378532012084) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1103486371437723656) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 792724797103849504) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 864776894657544220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 1080963973643714614) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974503) (lf 1103486373450989606) (lf 1974503) (lf 1974503))) (node (node (lf 1433735) (lf 963856091224653852) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 136347495333928) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 1026938369496236090) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811059) (lf 792708304429383688) (lf 811059) (lf 811059))) (node (node (lf 14429905047) (lf 126450682724363) (lf 14429905047) (lf 14429905047)) (node (lf 3959775259) (lf 954857684640153644) (lf 3959775259) (lf 3959775259)) (node (lf 2040025) (lf 9150611997831264501844) (lf 2040025) (lf 2040025)) (node (lf 140203706269886) (lf 7010456383720266088468) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375858207) (lf 1008922874092453972) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 139646432919604) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371954918370892693662) (lf 1103489670241091596) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522857) (lf 7010528450110397169700) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1188972292932182022) (lf 3359079) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11611234467) (lf 7896125283639350624284) (lf 11611234467) (lf 11611234467)) (node (lf 647243) (lf 8412670160794827784246) (lf 647243) (lf 647243)) (node (lf 130857051963562) (lf 1103489672657010736) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9731940489) (lf 112159246352424) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 136347495383080) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 1080989262411497530) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007253) (lf 828759097586614280) (lf 2007253) (lf 2007253))) (node (node (lf 118757323341960) (lf 954863185621057590) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356211759) (lf 8486421102795223040044) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 9371981935014948159574) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1144031962425442390) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 1035940071326974004) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 1103490770289606676) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 855785095410728998) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 999900283486847014) (lf 286725)) (node (lf 87650737709102135901454371) (lf 1117015861950873696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172895966150788) (lf 981901273039798324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 134700240994326) (lf 1876195) (lf 1876195))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8412670146501176623132) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 9150548930943806783542) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 1103512762401538096) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 123154362794024) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1008911876090232872) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 1144040757645852730) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 7969849198544423469064) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1080963975187660854) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8486457131592242069548) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3260743) (lf 999907981276201030) (lf 1335431)) (node (lf 55528894341157) (lf 7084324429206577840156) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 1035947767908483124) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 1103500666297057306) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 8855473069064303984668) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256589733904) (lf 954868679756480570) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 13503584176538181550126) (lf 1103503967650562116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46731190509573) (lf 1026915282100977708) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091763) (lf 1026940568519524392) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 9150548936441364922432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 7969660049559096819724) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 123154362794042) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588483047582) (lf 9150611975841031946284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364451359) (lf 9372063014101892137072) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 765696601867157530) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 1008892084880834588) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 1117024657037197364) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 134702523777060) (lf 16040911015) (lf 16040911015))) (node (node (lf 647215) (lf 774704907143184412) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1144008871808172072) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1117004865827602490) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 666607513789169672) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 117656804573236) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1080958476085526572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 8265105231896812109908) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640414) (lf 828753600296828940) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120956816359564) (lf 918839882200645639) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 1144014369366392884) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 1103503963624030216) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359011) (lf 104465953177632) (lf 3359011) (lf 3359011)))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 1008892084880883740) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 8265006136212335362102) (lf 121509793849485) (lf 121509793849485)) (node (lf 2040049) (lf 1103503965637296166) (lf 2040049) (lf 2040049))) (node (node (lf 7600842271574581133446) (lf 1116978478555529244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 1008906378532012072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330671253) (lf 1008926169741606970) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 136348502523956) (lf 10134659209) (lf 10134659209)) (node (lf 483373) (lf 1080958476085575724) (lf 483373) (lf 483373)) (node (lf 1558297154224209946) (lf 8486484176279750525014) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227907) (lf 855765297221861396) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1144030862645379156) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 1008911876090232884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6510338081) (lf 1103512759985618956) (lf 6510338081) (lf 6510338081)) (node (lf 3326251) (lf 7969786163542802956324) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 8191246172719034187814) (lf 286731)) (node (lf 15235063971) (lf 1144040758518464614) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 1080980466318344244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8265105201110486532124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 8855419040162426601526) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 134703731900490) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 131950455947304) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1008918473160097832) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 7822338327135587500096) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 105557411708939) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 8265105209906579554348) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 9372063002007264231514) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3195211) (lf 8191327257303536304202) (lf 1597579)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 1026943867054456884) (lf 14564253833) (lf 14564253833)) (node (lf 56631493189671) (lf 134701985955872) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 94561490010152) (lf 3288719399) (lf 3288719399)) (node (lf 1513271053890715664) (lf 1026926274868150330) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16175194287) (lf 1103512763877933126) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 100064886702132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 1117018059967332392) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 8486484164185122619456) (lf 53332287348821) (lf 53332287348821)) (node (lf 25233924214) (lf 7305586270103599759372) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946378261) (lf 125351036928011) (lf 1946378261) (lf 1946378261)) (node (lf 106115691389105) (lf 9372026947921477763116) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 1103466580228128776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 8191102050933888303130) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1116978477548339228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 918834384642457654) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526599) (lf 1103492970386636836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 85771235524636) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 112155286732840) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1008922871206674490) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 8191020976244990836744) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777044239291965446) (lf 123151745187847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 9371909876321398472788) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 1026926277217255488) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 117653516009524) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 1103466580496564236) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211559) (lf 999907975236206624) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 1116978477548388380) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062970472097464516) (lf 7822338321638029361206) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040878251) (lf 1103489672254357546) (lf 16040878251) (lf 16040878251))) (node (node (lf 139277) (lf 3489988619) (lf 139277) (lf 139277)) (node (lf 132504104607919) (lf 112155286781992) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 1117012562409111610) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 14563860617) (lf 139647037456436) (lf 14563860617) (lf 14563860617)) (node (lf 532509) (lf 7822284272944942678060) (lf 532509) (lf 532509)) (node (lf 122610245066955) (lf 8855446079352376918102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 6494001592850987663380) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293661) (lf 1008923973604081750) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 1116998268757737524) (lf 15369543875) (lf 15369543875)) (node (lf 123709958095064) (lf 1103472078591655956) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178801) (lf 1071957877390688292) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 8781541988576371720240) (lf 548899)) (node (lf 12013887651) (lf 85765799608348) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 1008923970718318644) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 1103492969447112726) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8265123215508996046876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 9150593966940080570422) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897103) (lf 1103489673596534846) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 94561490010123) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1008922871206674472) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 9371864829330008408128) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 112159514787898) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117047) (lf 9371909854331165917228) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034775) (lf 9150621011627589025888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 9371720694350722990108) (lf 125355399856260) (lf 125355399856260)) (node (lf 1613961) (lf 1144037459110920244) (lf 1613961) (lf 1613961)) (node (lf 13208400242012121219110) (lf 134703462531104) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 918828887084204072) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 1144019866924613690) (lf 5704933443) (lf 5704933443)) (node (lf 17114718439) (lf 1103512765085892696) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312389) (lf 105562176487476) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841255) (lf 864785690750517292) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549291054346977364) (lf 9371954901322555981888) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16711884985) (lf 7010456379322219577356) (lf 16711884985) (lf 16711884985))) (node (node (lf 1946329101) (lf 131948912001031) (lf 1946329101) (lf 1946329101)) (node (lf 12953567408) (lf 918834384642424884) (lf 12953567408) (lf 12953567408)) (node (lf 123710025195727) (lf 1103475376321282056) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 792723697592205344) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 8264961085922410414108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1008906378532044854) (lf 1679437) (lf 1679437)) (node (lf 16175128805) (lf 1103475378334548006) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433739) (lf 85771235573788) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 123151745187880) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 1117009263874179130) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 693629111553441800) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 125353386082356) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9371765739143089799212) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 9150593983432754987092) (lf 16711885013) (lf 16711885013)) (node (lf 140204243271902) (lf 6051225691885624573972) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596059) (lf 963886877818667092) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 126450682773556) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 1103475376589717516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3457381) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994520702001000833034) (lf 8855301932278463594524) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 9371864823832450269238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723248810) (lf 1103512761998884906) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288604689) (lf 3892641803) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 123151745237032) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 1080987063388209210) (lf 52232775720983) (lf 52232775720983)) (node (lf 1108019663920054450) (lf 8191102041038283653128) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139157) (lf 100064886734902) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 9150611998930776129622) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 8191237155624174780436) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 1117010364392734806) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369609413) (lf 981896874993221684) (lf 15369609413) (lf 15369609413)) (node (lf 15101296856) (lf 134702523645972) (lf 15101296856) (lf 15101296856)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 972881985465417790) (lf 1204357)) (node (lf 55528894275619) (lf 1116978477548240924) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503909063) (lf 1117010363385823284) (lf 15503909063) (lf 15503909063)) (node (lf 195719848296484) (lf 134700509429786) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 8486511165991677591580) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096333) (lf 9150620988537844842550) (lf 7584096333) (lf 7584096333)) (node (lf 69826438291535) (lf 1103503967247908926) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 94567060160556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1144030862041055272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 9150539929242110165056) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7010429357724455305228) (lf 17114783959) (lf 17114783959))) (node (node (lf 981871590655615114) (lf 117656804573242) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 8486511174787770613804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 9371981942711529554020) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178773) (lf 8191246163922941165590) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546787) (lf 918820090991247388) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 1144039658134208564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007367) (lf 134706147213344) (lf 15504007367) (lf 15504007367))) (node (node (lf 253963) (lf 3506559) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1008918473160097850) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 630578716770140168) (lf 17114718383) (lf 17114718383))) (node (node (lf 954848892909928580) (lf 112159514787892) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 981879282806980652) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 8265123241897275113548) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 765688905285763084) (lf 1941725) (lf 1941725))) (node (node (lf 86321998758028) (lf 136347495383051) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 1026920777309929524) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 1103489669972656136) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 101166210138144) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 918820090991296540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167947789) (lf 1116992771199549494) (lf 5167947789) (lf 5167947789)) (node (lf 2040039) (lf 1103489671985922086) (lf 2040039) (lf 2040039))) (node (node (lf 1695879) (lf 1008892084880637959) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 139646432870440) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 1035945568885194810) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 679987) (lf 6125057697579801018376) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 126453166161972) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 981879282807029804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9371972926716181774420) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 7969687075554907602964) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 918839882200645684) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371950412022486253726) (lf 1103490769752735756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907717) (lf 3408231) (lf 9731907717) (lf 9731907717)) (node (lf 783720904639398026) (lf 8486421093999130017820) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 647239) (lf 8855392018564662329398) (lf 647239) (lf 647239)) (node (lf 1974509) (lf 1103490772168654896) (lf 1974509) (lf 1974509))) (node (node (lf 11879456909) (lf 116557292929064) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 139646432919592) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641372183) (lf 1117018059967332410) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7305703361494888349704) (lf 2023543) (lf 2023543))) (node (node (lf 118759605059732) (lf 963870384875814966) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956087) (lf 9371864818334892130348) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 9150666042126304673878) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8191048005539336503318) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1035947770123173978) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 1080976068271767604) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 1103492969312894996) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 882806693175001126) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p39376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464636484a8a31f0eb40f85185890a46128c6c64704b1462e04590fea313039c07f81c6a30f20843bd518580c602343b8915ea30718d48c0c89b10fd45fe88e81f6a2fb0f0422150e3a1c60322858c2b5216145ee411882f916220ba8bcc0930582039a03cc06301921e4c457877b00f2001c8a7517785ea039a872c06322ed209606490e502951e5e06487930f2e22bc44f877b104a45de03b8009081945d619e83a8a2e715142fb517181fe45be03782c301cd45b603e910103ed45660319158a2d717842565169906e129a8b3c31b0fa9459606982fea2c70c5c1d45161807602728afc47d00c60f04207515d80c6103a8adc8af106e12a286ec209053243728acc00900ed1e763ce80c8a2af018c0a551398bce44e28aac77f1075454e3c980c8a2a3195c119514f8476092a44dc8b311361b828a6c37b15c1452e0318263007e01d23f8c77f0fe14526856807ca28f05dc2fb514581e2099415787d4a1d30eb417450c18bce12b23eac06321d2219c3ea82490026001c86050e980c61e0c3d790e8a1c7438c127480f9116203a862c0c9218a07da8a1c28105f1432600c80c921921d923f2c8670fc9206e44f881aa283082c152482b902620aa89fc6cf05fd44f602a82972277082c11847958f2a0322865c35f0192432c0c65049819241242535139819212b4824d0490f251e8601e806301e2069c03b87a1025944de07f82f8a26b44040f851338412435a898c36519f944be03180eb013201dc896c77f0f1544ae085814884e70d7c1394cf199e20d9461651298976165c2b251278b2e3652854c06f2151449616283a4a24712d426d51218fb60e8a88fd11511511f6e45488970fb609a2404c8b3101144763d587c0a237210440987908f1f1f94433878ea23303fc14c82f8a1f3023c07f829921f11db63b68840a22f0b0c12b5115912e1f6a889c169076944461ab83b48eeb1dd442550a9858642a2435c86b0bd5443e16a83b690bb22cc42e48bf8bd621ac39848a5914e22923cdc79b01912146428886f117d21164598844a21b1c2c2ce874aa21707841d448b5916e22d484747a18f4222c43be51098936176a3e6c0fd0f9928961b28a24a20f0da45b547e1819243243f047df915e1f7a882c3651695440e100863304a11f4644f87d0a2031f043bfc89f0efd43fe03280c921ca054287ec0e307511e2645887888fdf1fbc17250fb8c3642de37090b710e143e602a80aea1ef22c43f050e3a1c61f42875c06721d5437e0e581a90192026c3c988af0f0d1f36047804d015d1dc6415876d81921dc43ce47638f9a1f543b1876d0ef620a486f50f58f2e032286fd0df00f143ce1de90f18192103c3cb90ef913e2092876c7d510ce20a2875c201049543a603a80050291438687080c8a1cf4394064476b8ed603223d5c89f0f5543963d590e3913e1e5a3b5c76b0f3143863cd82e70fe71db43f950df8012103a86ec05504611e9e45787a6a1b7019401f80f121b301d4856c0c9215a1dea86bc2cf00de0cb412b47b991161ee286ac2251ad51eb641087bc8ed71dac3d68148a17b42f43e650d383a60522868c659046d433e45787cca19b0d441dc47b591621ed2410c8af1041432e3da90c991621e52863c7bd03e5431685687bc833f02440cf50c3819e0be23e9c7ad11161f4a860c14900ea42fe3d390bd915e1dea85dc7bf217322c43d050b7916e226285ac76d0fa942ce0b483b884771f54064876d0f3508ce11980210475068e04881a2a163080412441a3822a068a857c2e30fdf03243f790ad915e1e4a855c06f059e42a61048256912b22f436587738ee62252853c7010ef21d22852c023006a08c2851c091034535be3808d6e87471c0439743a1874603841d050a18d621d6284fc72706a205741868348900f1bf41fa858d09d11dde3bb8806a13b1bf42a08738a137084c10a86f6a0cf1644833509989ba425e42587310eeb1dd44555095a1021de63bc88b4a12705741a55091814611e2847c7010e95423645187f991661fe23bcc77911421cc2845c71b0df20d4c39c508996c60d945a150878e021cc2842d051006d420e105805504694206386874a8fff22dc3ff507f8272070283ec6fd097e150c2c7813909d541ee0a0817ca0f312d426e5077945e0dcc5a150758606091418f489d913a1b82423c8a7108d41ce39b85f690b722dc42d507190b622dc450506f8b16070a836c6e110be229c44e484d916e2132835c3b720d30bdc17780e68d9b1b343a050678146070a832c6e52085418e165827ea0c31a0c2c1844d08dd21ae45288a710d5417e25984daa0bb146c289811e8a530f3c294505b892e079c28d85d6901722bc405400180120014000847f09f210340a59059904e415e44587ac8c9318fc32486f6a0ab079c28e85d50e420592829c0d901be00da828c20d041e1bda827c49b01cd21864578860a09b1be438a8738a097129c4109049915e20da2ecc2c70d8914a604a849108a9148e29486ed0a4517562ec80e30ba9411e34890458dce410e2c88740a083084413f503f8e5e186c81ec8a310e722cc439503b8b121d0281cc6f50dda077c0f083489adf1cbc3a488a11aab22dc45a4d4b9a9635542988d6e9a9714cc29a8d4aa06f1c1c3984a7794ee0d8c1b78a6c94ef29dc1b48cb2a06b130c2628036a067165c818c4bb0ac5) (ReplayFast.packedGroup 6 0x181c33a52898b0611342bb45678b32159a943c2cb07494a164518730a507182c3048036a50314d426d83db08f145de1769176a4ff1ad4073527d827213aa93dc6810e8149e617983b6936b05dc0e0495d92ba0d944da527785e61b4a93ad12924e7217c4528730a4e312d42b4510b8596442a937c067105243bc85a90f5001e092a936c08d091221ba935c01f046149a62c8906701ce499e04781c2a3d7160c2be5181a30218da7d8c1f123d602627cec05701610e461af83909eff016411b4f7d9efa074c7ce4f7d9efe3df40ed8fb09eff07640ea81dd1efd3e760eb81d51f3949963c48822a4c7103c930d18700e9497e021806501da497444b87a70f0d49760d88098a4b71bec11b52598c1a19d292bc58b038d4956020840f24a7461c03b5251809a02c2927c5c7098e15da926c1df022a066a925c69108ed492638f8758a48f15642fa5245813247ac0f9524383b20c6c0a452418c4e101c219858109d548fe0b2850d03091e3e15a82010f1d0276077804708be02728f3c68123cd48f60cd819f023a15da91dc03f00e946ce30a91b28ca300cc0888113084a193e32786510ded48e62c692378dfa1d0291ac08f038948ce2c7874087a716fc2f743d187a60f4437b50cb81160adc86547e181160adc1af87e0a46342f4125512b863644ac3e98248a45f1acc3ab522d8b2e07ca915c365031948a61638758a44f07f48a590bd0491489624b8424a4471204437522180da0794073521f8e3e16fc3ad521d8076117c03b921ba25a026a90cc6830cf5485e35e8756a42b117c2545213875e0e7a863c7a7218d48460f282c5075e0cbc1cf520f8cfe48363558678a2b70b1c8ad520b887205fa904c4830191481e15c90f4a40b0d7c0ea818ca4071ed43df81f0a4031a2c15351ff83d2413a8fec6c523f7183433d51f98a7e12fc40351f78bd2129a8fac3bd081947ce35680e6a3e31a1415351ef90261f5a8f6c10d02c947ae3c487bea3bf126c8ef51e986820ce437b504f85a6413a8f3c6070cf5479633f867aa3c7455425351e18bd201f488081f2a3bf1d548e651dd88be026a8edc035046d47663228424a3af052c3e98250a3ab415c3b451d38df21d0288ec5e509ee07cc88e814aa3a313fc0a851cf90de431a8e6c2d30d89472e26c812ea3931d541d451c7834a04fa1a6c281069947163aa83a0a3870f1c21251c1804e08c28dfc4f30c56109214fc29f0e8146f61de840ea3771c7c3ab51a58d0a0a8a8bec6830e8145b604c90e90f1545863bf807c8f1f02643c78274a2bb21bc3de91578bd207ca8a9c3cd07961bda8a7c055053e11b4059514583ae21ba897c075220742fc86950ed8e3e16fc3ab50e98efe01d2871c58f03850d360d280ae868b0d14377834ca1bf43b420750db80c645b2860c067229d415603390e2916f03b486f476380d21d8a459c1cd21b509ce0458272916303d425348af89024302453c2b121d1227e046917c913b01a488147a182121e8244cc087225d225e0e691a4911f07348ab488d839a4512445c47f22b9221e0439160910701b482a407580c601d203dc06300f501de031807680fb018c03e418d81120632124c06704910276043809c84eb022c13a418f8112063a0c9c0890325103e034840e8133021c04c4441811a1102206c0690819104e0348412882301a4208419181120642126c0670499094603382508497019c125424f80ce093a0a8c06502a1052e032814a829b01940a6414f80ca053a0a4c065029110fe046843e8137021c04d4279811609e2221c08d088509de04582769103229c44e487d914e2202427c8a7109d200e453880290eb229c43a4835916620d23f5c8b30fd51d9e44f876690af227c42b47a3913e1e8a437c8af22a51d864578760905b22bc4434815915e20b23fec8150ff91f7640a87dc90db21bc436484b90de212a43bc897110521a644b88768dc322dc3704207916e081a433c8b710f9204e409888e90cb204c43448419026210240fc813103d2166433888c8f97219c3e54819911621923e4c88b10b11f0e44587c28ecb22c43b247c7916220623b7c8b10f911b8644c86e0840f1f1c10340198ede00623b4c76900311d9e3b380188ecb1d9400c47618ec200628dbc0f100c646da1c5c35f03aa0adc1c550b180ce42c2869c10b00ca434a8dac1cb2369445e0379116a13b1c6484e50638126418a22ac09508a902ce04780b284af01bc12b425f80de097a12dc06f04b50966037825884bb01bc12e427f812609fa820c093208113ae37e84ea82cb01b40b240b1811e02c2057c08f015d02d604780b48c531bec31444f18dfa13c2276c6fd09d913a637e84e889df1bf427747398df21ce20cec0910339066e048819a834302440d051b98f8207c28dbd13500e946d60448109034e06328b6c5e922d946ce3098036a3630ac407b83ad05c546be348846ea2570754033831b225510960388424a35b176c2ee84c70af946ae34282a4a3531aac3ae481190ce20425c6c59d171920ce40988328f6722bc3d951a78bd207da8d2c1070291468e0198406a34306cc0f9515b8d9e0bf23c9c225207d0326064915b0f25467e10482d1231b01bc8c6519d806a101a8cdc209046d466620f85268fc31f8413c5197892e19528cac5e103ed1e663cc80c8a32715642fb513f858e44fa3d2c88b0f49)) (q (ReplayFast.packedGroup 6 0xf2e1e584bf0cb2101a984c63308214c1e0858824a60b0234243886ea6070aec0ee90f48453098c0fe8228a603178c2d852ff81fe0a4c05952fd83c2066a97dc7090e914be6160829125ef082c13f48b5916a228297ac61f207b40f439752f3882e00da974c06d25d14bc622d84591e414bbe365877311514bb6929840ca5d719f43418454a5d301c429152e789321d5a192c47f24c2104218ec31d0db20c92972c03b08b6026a971c561087d1f9e40987e6a5c30b1417c51cb8092472a96fc0930596039a96ec52925b71a0c33b52d98236428c2e483a0a5af041c0858f10a5ab046c851482580ca2092969c05d0c4e08da966c05d006d4b0e15681ff050609d295fc6c905d14af60ef811502c9439e0e690e7029d4ae60f082cb073d425616182fc853b0a74180c0ff01650bee18080d105f5217e1c090949093164405681c68cc31c5438d86611092217c95e836706ca0da41b186e3147a2cdc5f388818b16473242fc7150e361984424836306d20d941b3885f0e321b8c95e8be3147a2ed459b8381221a22e4422885d11021d04345869117da127c5ef48818b1e16442c28be117be4ae45f2485fa57a2fc2427c2c50751212642486610e361c5495e48498e361c6438a86e3258621241b6836f06d62cd451d8bcf17660dfc4278bd3221a22e4422885d25aa1d042c785910b0a2f345e592b917a1213e424836b06de4b3c51d48498e2a19849618bc9109e2124656484f86e22d641b98a5d0e363134181871919521c5c95f86ff0dc6167442787471172211442e92d30e821a2c3488cb3093e3292427c7191952167437f86eb0dc61a4c34a8cb30d1619d43a0843d0b1e16146538cab096614bc819885f109e4b3444052d38b1e16442c28ca7194a32ac95cc4b30a5e136c22c903290934b645e446618e321c5437f81212572198442492c325a64b5c1b9836b14ba32a465981390d2a329c96e92db19594b76963859d108635543a352db8cc2212496b836b25b30dcc9678a5ca5af4b4c38a866110924b0c95c81210e361c6437f86e3179e2ecc5ec8bc906fe1a541b6836f0e922cd451d88b9027221145e692c709662f4c26f858b0e821a443478bcb07c22f52969c7150cc2212496181210e361c6437192d3179e2ecc5e4837f06da0dbc59a8a3b0d1604e43a08bcd0b16211c5e952d38e2a198442492c32572048438d87190dfe1b8c1b9837106d629745ac8c4d195204e43458303194e1d0425985850b1632ac6568597258e14bc4218d55109a1b843a392cd8c5a140a961ccb706d62f726a0cbdd06e22daa424cd4106ae0ed438d871507720b141d481e925860b541bb81390cc24ae409087190dfe199c33292cd19ca33ec66c8bdd15fe34041128848a59b4b4c6708cd5259a33da6a0c3570cc2048438c87151a820dcc5318a7125ae299c9668a610aae1bb4403866714be127c53652d786ae1c6c38a92d69a830d5c33081210e361c6438a8bdd179e28ec1ba8b351a822f349668bd325af0ed41dc82c5075207a439a85f49a831984371855720262f4c6a0874125ab1a2c3488bd925a3127c5e54d4197a616345e5849f0cce2f62330d2b90e361c6438a86ff06d20d941b38d410272155c5108a51148628e41c083092026291c88688b925a216042c68a45147e12ec44d85fb1492198424f8a4ca5a31b8c8e6c6850e81404e2c385f69a834b441ab836506d2048438d87190e2a35045288a43147229041c08847148e156c1da83b9058a0ea40f485f49a834ae4968835706ce0d94090871b0e321c5437f83b507720ddc16282d50752038c0f492c320260bcc96a8d4117722f1c4238bba9a831c5438c836506ce0ddc6a0901396822cf459d88471695350616a82c506ee1c6c38c87150e2e1bfc17991cd04ba350461092d31839350637f92d51a82404a96acc3718664b4e34a88950e91350637586e3108e4b1c62488430d0a19d442d8741087a16442c29033093e3502809cc131812303c568859d20254b461b2836906c6048438d87190e2a2ed451e8bf117c60e0409c8be1108e2f9c967c55b25814b3642392cb86ee0ed2424c847258e34044248869259317ec30d52c7896614bc26e5013848a1a5480952c590ce21c2423c4b3108d43ee2fd90faa5731c6c38c87150e2e4ae41b2836906c604845f58c451836292c5e0835702720e041da83b9181a0b1425983a903d24b0c61888478a5e443426e884711754b0e2ad92bb8b1617c295cc71717ae0dcc1b58a6b19620d5c95c87170e32337c38a8d0702421bfc09c83b519a60ddc25984dd1086355495d874aa5731c5c29692b917ae33d41b98a6b2583162c2fb52bf8e361c545eb836b19624af61ab83b507720b141d481e50aba05fa95dc71919be1c5468385950b4616746758cf50afe17ca95cd2bb1a0a14d42998cd319be41f495c52bb8a5a1c6466f852f19a64aec09c92b8a5771bb4275858f25732f5c1b98a6aa56f161c3a052b58b0e13a2959c4c70af14ac6087819aa55f130427452ad8cfe1d02955c3570e714aa62cc85eaa54f160426084eaa54b211443986190db6136a951c3e108c14a86259884509b54a7e37d8740a53b130427752938b061c04303844d0aee4a4c33a529b8e4e0d2294cc3fb252f12fc276529587f613c2949c6930b2a1d1a948c4bf09d54a3e2008628a51b1c9c0ae8348a517) (q (ReplayFast.packedGroup 6 0x1c40358907120613f421d86670cca197c1ed890f1212242c24f85fb11fa18641fa88791ef623fa38bc07100da01ac38b890712a2148c481852f11fe10ec33383f5121e127c47e4951a63e0d5c47d471780e201bc036895121163d6c1ab931f200e1ce48138f9b0e2e13e49c6495192a21c6c1aa873892a3254432f897892a3273c4a880dd019a006c01386650cce08dc17f8ff892a31cac06e80cd00de199433382ff1392254449b89610bd20b7c7de49c98036009c11b8a0d1391274618193949393033406e82ff00de01b44e48f8b1fa613e44e849c980de01b413389c909f23e02506c0cd01ba0bfc23f80f500de13cc87287c90a7217a450682671f6928360378fbc93eb0ef492a49cf8cce1994035806f019a037417f8eed0036009c11b8edf139e0b7c4b082251419273e49b8225139d27264e482df13e93fe6038806f00d63bcc7ebcfd704ce3fe24e8c22513e125e69cd897906d627424bcc24506d625e29cdc92b048a256a9ccc26104c63c029cbc7f105c94e2e06f80db00e201b42ee938b0bb54e562fd92c90e2242da9c9c07100da12fc293539193c209144be538f80e201b40358f0b1daa13e4784538d93e625fc1228902a717131c293531f81be036c39c931f0e2a177247dc8fb06d623b29a6c29105f1249e1b28998922b4d3448a8221044a249a9c4c5850e814e1e4d3836512a126361b2898c9fbf09941318fdea70b01bc0368397068943963c0882721c94e0e15790c08ec71d8c12553818b0a071a9bfc1fd26fb0af412550e9a1d220ea9bdc64d261545d61679174a6f311949bbc3c908a94dd606780d102ca17241d453738e421d629b8c57121454dbe2e490a2a6db426c12b536b8ac2064a9b4c06503b61e6a9b3c3d70ded4d9606680cb0792016c01b53638ae614a29b0c2b504a14d7e08c851702c94d762c18445249d4d6e1b58bd8a6b319b437b53578386495c9aac10f21454d4e29e83d2a6a30e5c1a883b4a69f01b4035817ca69b4d34484822112ad4d36113822311d94d2e0378259005a039a9a4c8a310e618629a3c6b1268b1c743ab5343897e4d0639386f6a6771b7418a52318b1617ca846c721072e1d6a36cc6d910d2186c36a86dd0e5e423418a46d98ff622a418a86d90e5d47ee39f91a38386070402980b288ef113423b4fe98e4e14824e0c5990ac526c634880ad0549257e1f783ff006d24be00f91a291e3025404991fa91af24bc47888d6925f257c497497785aa1b2a497c92f11ad257e46b897706ca257a4bbc923048a1c4404a808f01261a1433d82a5054e19e42fc82d5043a1a4c31b88850fba09a249ac875112523c61b288f091af248c3fe8095011e024c49a88d7054e1a4434788f9132e26c41128fe908b63d1246bc977126a0c0c10e923113821c1c39783731146235c3fc932102420c52918d2310cca26c2918c01d005a185c11b4f35a46201d2491cf352676248a850c84d0a0925ae38e90a091d325ac09488e8a67b088c30f532f812a02442c2857aa6530ad44375327a2b60ee298ec3c121913cd61b38f349f5319fc7d44f7b9096136a343c6870e813d062c88474928b152c29247fd90860d5c7bd933d0ffa251479ac3651231251649789450d0a3cb6047801d012600b411b82a6928b3e9c06b802d04ae0ebc04780910df61a3c3a08945037e3cb498e494582424c9c383906f21c616144a29329265d251639888a3108a0d944a2907912993cb679a8f4106be3cb27d3c08f01260a94150868f26593d762a784e8915b023c04982f31f4d1ff61ab8f7b12ee4cf449187fd1eba235a3fecf55043a4c84090893506060c543fe88ad26714cfe39f82a4a67b0d9c99d50e3811e0244871533b86e224d299cc7070e5d4c8e3919198a523161c29e92909ecb3d840d48f149e7f0e046b74f2d811e02447968f409e6b024c79a8f3f035206b47b24f3f9e6a023c0498f19034e3cfa7bdd32313813d56047809301224c941534f2da6720c6c7aa8f7b03623cb231ec63d0ded4ce604780911f4a3d640d88f32a66f023c00e8093005a1d0499ad25b054d3e9e34582a49eb70d5c98f4f35811e024c0488f351f4e06c47ad5333854e4cb600e802d046d4c66190920da6561cba7d4c095012648327a0c08f01223cde7a08f369ecf1c1c9964f41a6323d9c0d68f409e6f3cdc7d45331a6560c82997c36512a94cb6190873126571ddc456499d896a137442588ab206d210e421899d264f0da498ec365119d44b62cc8564910f00ec03b912d110d210e993931d005603540b2907d133a023c048906f037e070c0908585108624be1b2892e9087025404983090e0e0d944a28955129a12d429a84dd10861b842fc867aa65314d41b28944a64f023c04893258e7e070a837c08f012241ba98ec99d0056035498e8165011e02440df8169263e4c8e1b2896a933b00ac06a81651eba235c98e932302d2267498f89c0933b3d7446b802b01aa4c8c090816520fa26744bb808f01221c1c0e185850b1626944d584b50a6a4262991cf5d11ae4c860478091037d4c7e38c8738a63b023c048816b037d4c6e35586d28a9b1c642a687389ebb0dcc49a4f379eba06c479b5319834e06a478f4f43835a3d0a98bc2c90422096298ad0bf02914c4e161930aa623015c059530f842e086437b530d81160ab43cd530b841209628bdd17b0885) (ReplayFast.packedGroup 6 0x22d4398543f8b3a17aaa1ec3f70c5150ee1fc8478a873100ca1bc22f0c5150d645283a2a8671a5497d50e780ca439aa18c351068950be380903ea81b2974a06542d97b20da4526542b821e04faa14d425284f0dcc1b28a66a84b2f4ca11c369148d5086a0d941f86ca0dcc5305411a82250762f185e91c79506e52083691799236e46d8373128129761b5837306ca2972a0cc7010e0e2f1aa0bcbd506d22922a06d4132819505629a852f183d504e1b783631475504671d85e71d69503e1ac8e90a81b28f41b48bc8a6af162c9ab485f8e1a217a920c05d248149160769244a47f079c91f52938d064a4a88ec1d12239432e0ea90caa3c303d48f047e183aa1f8286dc0f521b5502e07a93d68ee3122c3b853358e764cd29d1c7092745439607a90e4a6df078c9b752bf81f64afa981c0672605502607881f2a6031204980432581ea0c9296cc1e925b10e4615b8390a2570aec8954651893219428c2c0f523093eae3828faaa09f023c827536b83ae4daa23bc58308ed4d0e37e9342845300fc1145309891a4c228eec0ef23b90f4e2a383d2a4bb010c92e521d81de4872139c2b704e522be07c88ae914f03dc4535407890a227a44ec2b91139226601d88989ebb161c7ae53ef84264fba9e8c05d27a14f2e23e93caa7930b0c9e453c783c64f1aa02c1e327794eae02193aa941b1644506517583ca45d284ac1012129225e0328896a5171a04945537183c64dc29e2c6412789410616490408ec718cc3b1540389360b340735401827213ba9ffc377076d4ff61b58365131d24a6342868112514fee2a785f6a7f3229439752738412095a7f2c2250c351fa633f89630fd21a1448b82dd11dd21d639f85f690b71c1493990328fdb14fc27447e98fd219fc4b147e991de1fa44b486850d024fe448b89590fda088c43a92c90cbe25723f4c8ef1fca216c34987e9125a1c1c39788a30fd64fe6043808b27f9216e043808b0d0a1b2c48b88910fd61a049fd47e981120234043808b27f21a143408683122e256449e8223051e1fb43f488a510ea216c396933d0c3614b41ed83e10db6127c2b4894312a6252c26092b4a7fb1a14340891727f72564111828ea7f31bfc3808971072e1d629b9c39726e53f96477808d011619fc342868105f6245c4ac823304463f6c3358fe4a7ef152c29153f584464b229f9c2c304b94fc6018801f046d1e5e3cb800300224bb29f7c32904b54fb6104825aa7d711548f352eba5d619da9f4c0f30ec54f9e37a834aa7cb1dec03b53e3a17e01da8d8d1ed0309242e14191b08ec7242c3b153e1893607a43aa85daa6c308049b053df8e3e131c2e48520a7bb016409f4fab8a6212cc2834f4386e60dd45a44f399e723d0c7d54da58e1e1c143858da4a7b7040417f53d98e4e146c1a5516d807645b249ac61f126a1b2a9b8c11d26e1413e03580fd209d4f5e2f484aca7ab07f415d8248a4a303f49284a29945228bc1f08a2aa7a71cfc13e82a6a7a30a449e7c627041608d29e6c4c10af14ac60f192b099ff30f41b28cfe8ef31c043bc53cb877e116421f516d81d645b27f1c1e1065e04540b2910b02e2428c263936f0e3e14827ebcfd704ca3f8a9e4c64704b94f1e24985730bb54c7e3418613089619d269acd35263e28841128a2ea63f08841118a489a6b284c50e82271429347e17c868b05fd0f5e2c5931e8687025403683430676426c37b83d7006d200e4018d1d0a6234d2401c52f0a66347a3a4c6950e9222ec401887d063e1b7431b53c58dd61b94378909b27870b0c12c53498112042c0e990c88ee3022403484f503ae1dc48fa49eb8e0617ec9a4872e93b327ac4ec853313a927ae29a853113d54df6319937ca78316440e353bf8dce1b8c295503b8d1a1bec81d47798ef21d1a983c1fd260d4ef62b9819ca777073407b8824a7730c5c95c4fb181da3ec23bac733096a1dd279cc1b1034e3ce29dbc6ed0dea0d3a9dac1db276713fc0a553b18e821b4417e53af8b0611d27f1c2631fc5470600d91c0a75706c49d553ad852e02ba9d5c0ed01354ea6393834ea74f1bc42774efb855e0ad477d488d863622323b6c8a90e6512ae3b684aaa74b07f412453a38d2a18d29d0c69506fe4bea9cfc6f50dde14aa9cec7050e611dd63ba84daa7370dcc46e53958c664dfa9c8c201218143ae15a90eaa44f098c9135383916a0e8a98fc68b0e814c1e1309382a4c707340fb52558d6e1d627e9c0dd019a0bfa4dec36513793e2e39686e111413e0641390ef20ae43d4006814a8ff71fec88a826a9eb71bc43758526916f022445b4eed8576459a76fc96711cf0dcc4734ed780da01ac763c12102f53b163d381489d7f1c043a34ebd889a19d2506c691015a11e24e7c3c1087d27260e9930692f304fc0bd49518b021d02487c90f1d8e3aec0d48ec4921f243c75f81ad1dad243e0d881a71d79242e00b800724c52426020807707d21f1c3be47178aba1c5a483c5fb0c31240e9c888fe91fb1dec410840c91f708dc34787408e2f1c5c47e88fb25d123f638b88fd11f74c7c1ab88fb01ba0334037806b0036009c3328237120e3bd4775826112063c02483c0dd019a01bc00d8027046e241c7ec826712063fea483c0dd019a098c1328fe71207199c17f48fd8e2e01c4037806d00d6006c0138f0b1f42404481688fd04c63fcc332823691fb)))) (q (q (ReplayFast.packedGroup 6 0x56861b288f4aa7b0d944d949a7934e16744cf49d386d6274a5f3c68517ce0a8c36795aa97cf196430386850cf612545f386630d892f9eacf86850d261bec35782c727122f9aa2cc1170a4d2f9e30386850cf626c4152843d0df619945f3545186ca32fa977c2010fc132de1b28cfa97cf0a7c2c78cb72b4256b4a9e8be725de228c16f885d15ae2b5456f946715a132de65b94509b2f2cb41228d96996f0d941b58cad1956329ca2c8cb697cf2f9c5f88be528b22f82adac6fb2b3156ce07380a126ad56c62678578ab5f1c0c6be553d8e5e0e8ca9e55ad97b231245f6837b1add56ae15382a301420b1c17f55a986ca2bb2ad3cbb507022f22ad2c62f0dc1568e1228bb2ab433004623849f1869567e37d8880a86b50d475f559d86d63462acdc7df0f7956662c58740ab2f006c014806b00e2101c21d559585820bf28b6c28b22d90e9e06880cf074d443e1bb910eaa570b141d34b75aa562dd28a3d1470771564e1b88c0290a31c2c4288746ab2320bc41c558f81a6177aac6c5c30eb9562e2c784eaab1314cc6a45587a0d20ee2401c8031a4935ce2988d7290a32144282558590821f1255ac36b06e22ad245ac70111691db63b6861aab0712cca7548a5914a44325c0c5330a6a2e02850d0a111415396a728c4aa4eb14cc93a558187b64fe2abfcadf06e22b1aabec371182555ee34484788c1f132430794faaaf32e141b88c0aaaef446c253476d90d21db2abac5d10ead53ae38394ea972b0dc45ca5573980a0dc45c054f7844e53daab8c371186d480e8da81cb01f2480aa73d4e7184953f65d48371187d537ea6f837129f9537ea6f8b4a97372e6c6144b8d971a0dc4a98556f8bf6226aa95c36b2a552dd65ba8bec971b16645c6556d8272155c275556b86e22e925bac37116e955a61228636aacf10541ec556582d20702ab1c3f527f1558624985d6aabf00d4268555d87a21092aadc3e12246212c30f55598a4a149c24b85daaaaf034c2ee52758e0a49d2aaac0e5059a554e92485d70eb9554626494a8aa9f132420b83d8aa9b132437b554ba172208aaa4c59d28dd551e1ed9122aa8b061c0e055438ec2205c1f4528d86a24a32a9dc30306414ea60ae93a8a25b12d48964b6f96de54eaaa0c2dd2a2d1d261b88b828e1b1c343a4553f86061c1c18f553d8e063112a9dcb3b06da2f82222c44508dd54e638087070e063282a9bc7070e0a2eeaa9acb3d06da2f8aa99d531185a165c61055318b3a166460a552f97ee165c5fa552d959a0db4557552b968e0db45f65529858203fc17e5527897e52a2a92c0d30bad3f362f185e91f993f2e7e585e7205548d60489234aa470aec9135521876e547e07280d305f9547624d8758aa3704bc85d81f28d0f1bec34353f98b1e04e42aa84f097370dc45cd4893a7f2224aa8cc5a31d7d545e97783a2aa2b16742998778aa27061c2b455118d1a410aa87c1210db102be02980aeaa1b04e427854a58b325292a85c37f2219542611382251579541e39295058c221bdaa81c227044a2b12a80c5a30b3235c2a7fc37514a150062c7940096e70dc45b94d6b8b4635aaa7ec22315bd53ee39186f6a9f3088459454f784462b5aa7ac55509d553ce02e805909dd52fe1b88b86a4ef089c58c4f7b8d1649da43ccf7b10f1289e51394bea98f089c1128ab4a97f52fca634a2786d60dcc5134a2f86e628ba848c591212153c61b58b6ca9df2fac1b68b44a9db0dc45d354eb86063e2aa74c3e12549539e1b88b98a9cb0dc45d854e397ca0db459f4b77a9c60dac1b88b76a9c72d2c1b68bf09633088458c54e196760dd452054df844a2b1aa6ec3751471536e2ce8746a9b30dd452554d786ea2922a6ac8671141534e11394d18bf61c0c81f54cf86061c443704bc18e062f02a66c5351861532e1b58a48a9931c8c20f8520944f0dc451354c794420db451e54c58e061cbaa61c6930da54d9e1ea9366a98314c429a8d6aa97f0dbca5f4a2b86e228aa5b7c36b06e22dba517c371145d52fe1ba8b36a97b01540584a578a6a295a452c8a5117552ee51f836f17bd52e61a883b2a96f1c843ad54b59b2614bc6bb54b387c2417aa58c531151d52be16986d2a95b250c1b2899aa95752ac1b9836511a952ae4668369126552a638f86f6a94f1c8c32a54758b46158a53cca7928e941c68388568a94b16746b24ccd86ca3332659c365196551461b29450a9470d8c5e85489815a5222a50c36317ad527e5e9949d86c62f9aa4dc36519ad52661b583651959525e1b28cb4a92b0d9465b549386d652461b28caaa91f2f441b18be4a91b0c0c18a548b82ba4fdaa44c5350e664a062c888a3108a4a02a43c6e30ead52161b48a449097212c43c54838e3a1952a40d46f286b50d445d48a5914a421aa3fc695214d51f60ef947b822a0672a3cc6df09b951de0a0852294f30dcc1b58a78a8eb293c1b78beea8e7228c397547191461ccaa37c7090d2a1d1aa36c225259151ae96486cb04c218daa34c36f17c9519e25a89c0a8b312d44e0870128b1519626586f69adb168c6b6546386ee4e0aa30d2a51145517e07d80c8a8bb16649c1545b804608daa2cd0710e5d515e24a86d2a8ab1c743345453883e4f7aa28c36b1969513e11286d8a89b46c40c1544b85e20aa2a24d445288f0d941b58ca6a88b2f34a21c36317c151061b18bdc916b) (q (ReplayFast.packedGroup 6 0x4e1c18c900b0e6a165429986ff0e6222a445088770ffe1b7cb2a872112561c744ad86ff06460c7436e83770eba1a4c31b46df8dfe1c744ad87211256165427f96090a661cc445087ff115221dc36f83771262255e184831e8dbf1d74349863a8633402c39a938709c2251c29986ff00e201bcb2a8319201a4e742aa88a112822134205c4b30a050c669c384e10e6a402cb2a872112561c744ad89470a661bfc037806b0e6222843ff884d0dbe14142058ef70e9e1d4c77c8ef10c5a0c6437046df8dbe13f4191440b8dfe1cd49c384e1128e14cc805871d12b61c8449587311142213420588c300c214140a289572cb625024abc4e1128e1cd49c3853320161c744ad965501be036c03785552022255c2eb565b8a66228c45088ab108a21b482f85eb008203c403b877b0ec20c2c30186e0acab1c84495871d12b6582612288eca0171cd49c384e1128e14cc06f80db0bba25bc2ce900b00de01c4807806d1f3e22d4813831b06a224aa805d38709c2251c4b7859d01be036c2ee87350a661cac037965520221de4246806f00da3e4c0358ef7128e5824219835120161ca407a96598c5627d2b2ac6ff2142256c392892b1f8212cc27e96551281595e3498778acab01b42aa8fa0a14318cc3bc4fc1916a0c6c7cdd0a127393dce036831b1f351cd627093870e6a259c4a387170e2a16744b74ef380e201ac0378ef302ee3dcc7e081290256594607881f125d3440403b4f77ac863bda39ac73513793b3e15f85eb090603e40e7879910de1f0c3bd81f1034a04a409f8ecf2c863dda39ac4e10e6a4ba2505d387141616742cc89e8a5d31c6c06d806b06ae5132473c13911cd284636786c4935b28442ce89f689c31c64270965112cd1386270871f0e465954a9e84e10e461c7cb2a871f01be036c29f92e90bb64abc1ed83fb13d60d944d6565581be036c4ad854325d2176c4abd2af07b60fec4f5895689c31c7c3938719270e152c974859509c224ac4b3896f128214d445a8381126113862a593872ca21bfc038806d00d605f409089270a6a1cc4451884509c20f6c21d56538a6a22fab28c7191379593e38f807100da131cb2753938a7e4e4ab27c5c90a55224e44986caac1301c4037900109fe401a7cbc07100de01b47cb83450c665822a35c4ff25d922ee84392a1114521f62fd88b9117622f4439887d0ee651aa9d3c68f274e18a2b26c77f00ed24261de8908ac971cacb24c6170cd1281e27989d913c614bc50356478ca65742872c47f21c94afe15992be872307541c856158cfe5852ad6c0ad2b5955b62c7956ca8731a44a1c528f8d1a4a3a827c1e9209d56c61b5941288ef1a0c23b525d81da49729a9c5852b614abe2c092ae9f03161c9a9476b80ca1daa239c0651f0111c6239873f08e1437e31990df26f959160e695f2ac87010403b52eda1ca415c4478015000a4bb2b20c051210958fe17882eb01cd58c62bf9630ac7b21cc30f563b8e3a1b0c3ac56398b8a17ca93fc6b324fd58de1da963587360e6407356338aa217c2b18c5b90be558be2cc9080a8970284a25562d8cee410432a562baba65192b14c0fd0165361e2c28d86ac4f1ed43be5625896a137aa80c1e90749361ead5857d249e078c0734d69898213148514d3daa0235a46c34ca3994634f2b11c36306fe2ecaad7d0a301b600daaa6c7272a9936966d295aeac4330248918c22ac3f08c41049092ac3b1abcb0686d2ac370d8c59a56198b6a17c2b0bc365199158563548676abfb0254afe5613aba64d02b08c3651951583e1bc8bc6ab63065cad85341898e4d028d6d1ad0af558160729604ac1b0b041638676ac170b0413f560986ee35ba861c0e12185581eaee92e0ac0b034c17c51dd808e4772b01c6cf0ced58060f090a2a4d700c493555ff84ca4062afec3c9006d575e1b895d6a20b0d9c88255fb98560d9467755f9962e09146a955f784c646daafac14b001a21baaf9c107029557c617982a8abdf0b4c1d455ed81e207c2af5c6070c5157a61a883a8a92b0d9c5a043d587aa1152a20d49506d65102343c58f0d0d2f9e3038be6a0ff163c83f550d8b1e5432af2d5e506b1563e067958eabcf0d1caf2c171069d4a6e0ae909325360b3c12c49c989fe2722651cd0d06f2328aae0c45325154cc60ca8578a29b530c6b74fdf8e024cc48434efd8e4a574c37b4c6dab8231b2585c03d00ed2bb60e6882495d72bac57f837916152b8e576914d15c53b8e77e8ee31fbe3f525f0cbe106ca329aaf1cc092bc30d9466755df8696046437b55dd81a2033c1d255dbaba60d1aa32c72728c9576633d86af04fd574e18695d2abaf0d945b055d586b2573e0aa817c9dfb573c77e4be797ce19daae9c30f006d2bb61bf838115d957461688258996b1b5c26d4c6d996a0e046364fc78bd23f1a6b4c59d1ad1573e13382611ddd57360ca81c09417282c501859713f5572e39384cb061e1bdaad4d5a906c60dac56555a9ab522b32ae4c5952869424e3939092ab7f56fc66c4c4b9a1a0d9462555c782ba0d12ae2c37b06fe314a77ecff71fbe3bf2ae1c31122a51e5e0348796a92f1bec342938897df2fbc1b5836317b52fbea4b8bee9e8302b47a055c186fe0dec62f55bf86ca304aadec585032a15f2a4ad49517e156ee08881130ded56e634291d2ab6f163c0e355ad8b22492aad5c5850aed) (ReplayFast.packedGroup 6 0xd444e948f580de01b4035859d0ef223d47c98fc51dee1eb47ba48f580e201b4319891f1f9e3e7c7bc87ad81e2225c01e93e28dc31e0403b462d840a062446285070a5a4e1c9ce88a11aaa1c1406f80db0bba01c4036830312061674886950b0ef21a4c36f862d063618cc7cf462d80e201bc036900f1f2618b427e86e08dbf1674382852d0f5a01c4037855511fe278432a86050bf21e4c4ef466b8a5a4e1c9ce88a11aaa228c42280df01b6177447a866b0aaa1b7a47ac52d270e037c06d85dd12064e744508d5500e201bc036859d221a1de4813900706ee1a4c8508345130a183432a466b80de1674335910c91d70d441a548c5918a1c5c473c9bd12cd23160c493870aba26b2403c373113106269a781890e6b240c4b741898242037c06d85dd270e01bc03680250036009c0c4813f034a141c2ce938f0e2e281c8088fa11fa203c439a89ff0576223491390191fe608c4140829911323d4a39ac59d116a211c4f144fb81e21e5a0c4c18909f6251a335cf73200d06263358a0b01be036c2ee81890e6a1c5c473473583120dcc38593870a6601bc808806d1f4201c481684fd1f82062406d8025027206747d981d30216434c3d487b52455062638b938712ce14cc0c48139119506264a480db004a06940ce8fb3031224c2335c0df01b6177426085810af2036c01289050335141e4758946840b0814270c4e1131a24da270c36b06c624c225ec107097a14121c6c48d03fa437a18cc43d0ce908164e1850701be138406d866b0bba0e3418c93870e6a1cac1d586ff00d60184012801b100e27c447a8729137218ac39888ab10da081445a8779070210cc48888c51d9e2752488c3ab0dfe1eb44cc42058e62228442688a310ba211403089fb13ce280c48892c70966594c8199129025653ac282850301f207341e08485030e256c1028241269123d640386ff06a223d41bb88b513f6425c36f49f180da01ac4f889b906a2060a4dcc98b12fa26e44bf49f180d63c2c037901113fe40a445a902b075e57fc488480781be036c2ee86ed019a01c4037806d00d6018401480250036155440390111f423c2c816890508aa02c40ce902f1ea63ecc04683c1090a00ec07581d300ee1dec41087a710de103c12390d293870c642708735270e14cc376852d13b24e6c482c58f24f9141e18c93870e6a1384482852d0a66141a482c9f1120a036c036806b004a270a4ffc06f00da40444f9c31b1f4127c6270866b071a0c649c3873500da01ac48189f106a223d41bb817b06ca04844cf8847133127c64f8897d116a0e044cc49f1937225fc45a8381133d26e639587290c560eac37f87310f5b12cc45188a1115621146aa884d10da4b1c82f908f1d7e140c2f58129077a073c24680f903e21eb4207490589c2037c06d866b0bba1bb42bc8585130e0c6247ac06f00da50c2335c66b270e0c6427080db01be175c4c386e30b0a1d041b288f50d221a2c4c9849f137119ae39a938706321384482838d0dc619ac4c385850e820d9434288f4930f0d944c0c37311a525ee0c491288cd71bfc38e87210e6222ac43688a1075619ac1bb87510bd603e44c387ff06060c7c190953d048a247c0e6807d0f021f0c1b981f0923f01c40358f090c663c3247ac371123d19ae06d8025214601b47be86ff0e3a1c8439888ab10da228c42283ab0cd617ac07c88eb06ca26cc4b988f513320914963812b12b701bc0358ef71f5e01dc0d39134920b1c749c3853312f627ca335c06d00d60ed44d3806f00da05dc1b290111f4240ac18d8972871b0c649c3873509c20e34335895b0e3a54f437f87210a661cc445184ff03b616544c08905124e1bb406d806d00d600942c085791387066c09c89a78aaa05f2482c365120926862c7813929e926064228533258e26044c3c36512e526061d5807100de3b5cad082451de640324adc7210e3a1bfc4f9897f060625ec39888a31152228442288770ffe256c4ea897f13e6076c2ca938d063e0ddc3ae86930c7618dc24586db078a137420690592be5256e4ad93f9273525ee038806b0a5a276421d895b87b60fec4f589f0920b267c2cb89a091d70d944cf466b86321384475866b13f523ae9c3859d12060c622cdc37311d50e3618c9387071a166c2ce890386ca270a36fd38700da01ac4f38ec7258d166e270873506320e342cd897f0e4a27cc4fd835100de01b47cb8f8c8cd70d944d3459b93f60c0c2cd8f670702269a2cdca0b0a5a141e4ec92a709f704e49cd438d86321cd427086ff0e3a1c841c6897f06064e349068322871b1c8438e87430b2a0c649c387350dfe14cc2cf85970b361b7c4c289ff06064e747b388a10ffe0c8c1c684b309f619ac4f0438d87560aec42685070dc20f142078827101e0d941c646dfa70e165c39a853306321bfc36f873111421ffc426850712060c0c191862f29d5240e37f85330e421cc4450884d0a0e01bc03689811206256c4828f9092b71bfcad249058dc217ec4c184330cc641844c3849f12f5240e390830512e51b7e9c385970e421c742ca807100de01b425984fb1f1e1b7c33589028dbf01c4036806f1f1e1c844c08245120919ae37186ed01b600942c085770af21d040cd81a500e201b40358ed300de3e3c066801b004e113433586850d023e5405982391e5e3e1c07a803b050e1e3a18cc4e1128e))) (q (ReplayFast.packedGroup 6 0x14b4090801902fa108c0a087070e5e22a445087730ffe0c8c19083771109351e6a386fb0dfa59d455c4d478df61bf493b4885862e06140be873d0dc61bf4373837306e2221429092bd2aca2a02442c6f9030a0c5c1ac83b7047a05f4421806d03ce221454486fd24f22ae41228b8695131bec37c8668910b0b5437286e30dfa1954349849b058e1b3c365918915111d2603681410dca1b8c37c86fd0dce27746ab8d471812056c0ae852106b231ec1818707241a0c8c190823d2bf20ddca5383b709361d22211d6770a5a048400c817d00da05040c286fb0df21bf42048d492cf6056c0ae8359108650746ab8d51181231ec3838303110a108c906832106ee0edc3a4d63f0e9122166a995f90bf618e419187778eee2212b3dc6fd283a351a6a4c52d024200640be81850e7a1bec37e81e70a363524b3d92bd02ca55949f88a811c52069c710567b8dfa3014acec3512b3959e61b28cca9c5b03c403b401980321364716852d0e7a1b8c3738431086e3a2c2fb816d0bd2384c2939645039a305c3d581290f823dda716c4371c69006629686e30dce00646a48e2d1c6205b421885269c5b59dc00c85e92ce1352637d86fd162a35241128c04803359dc00c8431086e38b40b68e8b1d1a17a423f853723ea20844294e2d8a5a1b8c37e86e70a4e17a46a340198df638c4714816d00a2381c11b8065020e07ec1058e2d011610c471b84371c6a012449b83bd003159de29695a4aceb08945c2567384462ceab38c6fb0dfa354458b8225181159be1ad8564acdb58fc1db566b8e7a17bab34c701138651cab33c31329a142de85b8618accb0af41578e86acc707f4b30c2af0495597e8c3807aacbb208440b4aa588ca101a543c6fb0df22a1c552565b88fe1032b2ac4291b7d58ae2148e8aac530dac692562781ea590ab0ac457125d353637c8d4c95231bec5488c189a9b307c37c86fd1a9a04a454956098ba248ba4fbc9d913ed48d607381e31e652a760ad817c950f1bec37e8a870a6a2a72474c1210e7a1be437e923511d22792affc6e30dce01b40388526952304a454855f395ae04a450d55e5893614828c4c73d2311570e2fd87030f25569639e85f691eb012447a55698dfa2a3c60b81291a8d54f627c84f71d59546e20f94a6aa171a143068676a9eb1c44ab454eb8c1a1adc33b545783d2175a919c6fd246550c67b38654a7df0b3c9b653e9a54a4a1219bc6f70caa426c167833704ad4f3601a8256a7371adc9b944018b1a1004274538fac5600da9c6c71f0ba61d6a995c3810e0e255c99583a2a5d3126c249925892af09144ab4d3f8b22162c2c28d3e9da7018c03280691da5405e23f8483202d49f62f381f4a4df018c07982ad0f3148de1048f7ea4570e5c1d851d5897e4746393815d0a4d254637e8950a323166475f517f820e0734a8d5157809a58a289acb63166a089455950c5a522161c29e805b09d14286306961489df163c27747ed897e1fb284bc6a924b13cce39e81c09a7706c40d38f3298d734ec658838118d51d8e2468762a05f073c07c879c9ed358d43ad4f638b1a13c270fcf631c3e06c46e74f63835a069c6e84f599eb23c5a7afcf271ebe06a47b44f599eb206a47b1502d965e2b741138ac4a05708841118c3c96a740ac5df822116a540ae112822316653f0601f8fc0a04f00fc03b50198216052a808c587246d403e085818ea01b4c3c13f500b892615cc9bb4ff389264dda7e8c1cd2ca13f3e108918c9f9b4c3c8314fcb856243127e2c6410ded3f0613380749f671f0c0fb4faf857621ba7d0c4f90a6d3e7e1e08485081d3e5e01d80769f2b4ba40fb4f9386ca2d9a7c7c1e303353e1e19e833107613df601a80332b853de60e6917f0291207e40f87909eef03e48ab4f75a7e205927b9cfcd1f953d9e10882c904ad3d4e08082c305fd3cbe24883cf08493c36937840f0022005c86048c38d02230a785c48f0d4d3c2634582a29df30c8c505806523a91d1e22691ea8d371a6c2d087469def0b4412e4ef382ba060a778c0f3272e01d276bc5970bd53b3e02e919d04713b1e23e84a8914b14cc4524a0b863e0c8c0ec814a94071c7c3ab85c913ff124c22a49fb8d2a3cfa4f8c68323a51ab6a2b86ad0ce9279e43b88bc93c7114c2bb49e183ba0e1c4ea49df8996149a4eac0fb090242ba45dc5311175274e15793e8938721cc422861f0626137a1a6d205069a09ca4dcc0fb232100664158018936706e40ce49ad80c643623fac0fb05ca12a442087f4931b00f408481a701e2063cb13807693174fbc212955d006a0ccc12d498583b613dcaf9495b891647d249bc47f09f247d248fc48507821032488c1090396063a10cc27f043219d2481c5e503a2502247fc1db23a123d61de88c589b20f9a461c6070ced1b7e1a893848cd71aac33b462d8b024f32281c1cf2ca10626079807481bf4e1c06f80db0bba062446285070c5a25bc296939d11423554886859d0ef20afc461884d11462114382806f00d601842aa894109664b1c82f96530a0a140c25e81cd01f211fc87a876b0efe3f047bb462d8c5a08140c488c50a0e19ac9c388f511fe14b49ce88a11aaa1cac038806f0b3a44343bc83770d261b7c1d5837b2bca1bcc32a89b291eb18b41028189118a141c335852d01be036c2ee938702ee240c2ce965711e9240e33588ff9316) (q (ReplayFast.packedGroup 6 0x14d44f749d793ae14cc4ee4f5f896614c426e491986ea246279ccf391ebd231e1b888c6a35b023c04992009f47036406a8095012246b27b2c2b70ed523c634288f09ec31a448214f57a3fa19e279dcf651ead06b679d8fa3035a3d8298ec48526393cf60d68f3ca8c717742bf857ca86f06a40f95431a1de103a9b7c82b205d1fee3fd8314a53f00d40198310a4ef1814a1851db8e3a54127c7c033099a47ac7c78576a1ab04e44244ea78d1e4a7a737c093012a479a715c68f080a50da6abc2a701fe02c26a9c5c923751d2637d87489a9b39f42148e7e9a4f006470c96451c75287e50f8c1095231514b0c4a87888e19d252dc73b0126023c152892294ab22b44914a1f87c23002421ce151c2616d607a89f489ab3d9ca8d4423805a024c00e808f266a248a18ec6f90dfa0c7460243218836149a0fcc1fd04c60932095cd5d044a2c7200cc52d0e7a17dc09584230a5a048400c817d0df207e40ae831da82a305a0fcc52d024200640be88430df206141ac8423025607e452a86fd09b201b439e86fb09aa595418e8321038e3ccc42480a715ae305c0ef82670836105cb1f84071cf913562968121003205f442186f9030a0d64211812b03f2295410e84d500da1b8c37385b50a6a305c5de815b0a42296c6118a1f186649e49f08f7a943f165437d86f90e761b1c99c86691146217497485652c7e06bc1db8a1f148d16d629686f902560064090818506b2108c0fc8a55186a2b742da826304ce17a47178e2b05e60bac12e8c470c5617a407a849d1c6e409c8c3841094ab1bec37c8a550a6a30f456e82231691295637d850395ae30bc1118b4083f304ac21184d9024214b400c817d0df61be428181f9046636cc7148e4b007a03c4ad2842900ee39343bd85e908fe208461a8c2f13d61042281c52d0e7a1be40ae94150bee305a0fcc52d0e7a17dc2968121003205f437c81850256108c26c86fb03f2140c52a8c35185e2ef438392f494b7165437c8c350b8e1724b1f8c3728c60eda52ac1a50a5a04840be88430df206141ac84d900da1b8c39d86e70a6a50540ad852114aa387ca3d85c72c7e0edc7f182a494ab1be456e81a50df616d452a8e4b21f2015411b8e7d0412296a52ac6f915ba069437d8057036638a487c82371c5e08241328e2a8b6b17a46d8450389b21be42818a470a6a293a281c8430df20d64090873d0df61bf40e38f331092028405392bd0a0600f46df8db323b6101a0fcc6f9024214b400c818506b20eac21184d902fa1cf4b2a803d063a06940fc81c6863b04ac2968121003205f421186f906422ef461a87070df630bc2048843030a0d6403681412ad257cc0ad841b083e58fc61883b7048a17ec1bb86390eee0c72190c6f9283a146ca0a41f98df61bf47998849014e2a1c95e412b884613642968121003205f40c2873d0df61be437e8129025629541ac884307560c840e38f33257a56942da81f9109202840538503150f146c54383c7080d2a1e37d8e4b1d4e38d46df8299046e074473e8209236e296e1328e5e8a0701b429686fb0dc61b9c29085031c9638d46df8ea1227a0a6411b80f11cde0edc73e8209055a47fc72f88851d51140e1d586fb0dfa1cec2038035046e140c1d78fe3054507e637d82331b6638a472580f1085217a472681f90f8643922dac52d02fa3ccc95e81df022a1cf40e388430df206141ac806d0df61b9437186e70b6a0edc5438a5b0a422a44834918922e20b1ca5386689523171c8514a5b8a36296a543c73d0dc61b9cb1f90a30b8e15dc24885208b6b087495e81df0df20d64036852d0dc61cec37383af0b6a148452d82a3143e4b9c8854a5b8df6507450d4a1f8e76512c96f82a294375424a7c8b9c8b6b0ebc10e92bd03be0454421806d0dca1ba439d851b26de3f8c15183a922ea034415582d3043616d402b931107d600da2dace351cbe3aa46df8ea101e2098c3b143d38b6a5802190ca5507a614b400c842314b60c84ad2812914362a1c11295f294371be42f08535150e089450f43218df204a4190853506ca29ba190c1290a5a2a4419095a514352a4637c95a515410c86296812102fa056c18186f9030a0d641d58843025604a403681410df61b9437186e70e0e4834190832306ee08f412283b72b4a140c54f8233083e529caf2963e94b729541e984230252136450c8d4d15221c1c11292f494ab04842968019030a0d440be815d08461be452a853506d6349a52ac1210a5a00640c2835102fa057452a4a57a1aa2c8252ac73d0a5a17dcb1443d3884604a42968121003205f40c2873d07a64af4ab28a548e930a6411945039b6638a42818e4887a71be41e9853506ca317a1e9c1210a5a04a40be815707a61cf42fb8748910b09943b1474989aa136437d86f91922325cb348c9887a71cf437c83d30e923ccc9b7941d06ca315a3a4ca5714b5108e2968121003205f40c284230e92221437e836518a1221637e815d2b391d2637e8c0502ba2ee2211c52d024200640c2817d2cee108c3a4806d02821b8c37c86fd0dce0c5c1ac8843110a3014608815b0a421c1c2ca872f114235543ff8d571aa6304c84783811799354e1db86fd0df6302c56886e30ba21d64b1f96731aa5355e37e86f918221c1c1bb832106122f32442c8850df21bf4a4d4d538df6126cb1f82331a9317a471448858606) (ReplayFast.packedGroup 6 0x101a916c0eb110d44ae029813e9d8f373c2544aa580ae1bec37e8aa49bbb116475c8dcf907220bc220414d85da0bcc0a680f101d638a488c8dd0829b053405c86fd0502373c763912b1c6a377444c81a503624f746fd512b85224cd437d86fd0502017420384572256221c6e8512b8df6017411b820903f6009c37e8291266a101c22b80b9050244ac9ee88871bae37546e582b5007a01dc8cec77b0fbe09d2895c6fb0dfa4cd420384570e7a1be41798281034a070c44c8dd71baa44ac41d87d11bb61b3c21483591bce377c18b889ca2571b1c45784a91bca440e23d81e302a53b1e37e8e291c96374c44c81a5036237bc70ec05b027d373e0a686fb0dfa0a6472580571b9e2a961e48aa49b9f053414c8e4b00ae0a4c721808b1c52018c05c873d0dfa1b9c3638e4f08fa387403b8005007a37bc09f81b9034a38842be90cb039639248c98dcf0f761e740c782b90ac239549f08e529b9f11f46e74e1d88fa1e146e7c841281610cc728414d829a2406149868b0dca580a0a6c28105e60bb4480804107b602e439e86fd0d161b1c23c814d1ba60a4499a80770f0a21044578de51c3a126c75c8de108aa157c2b98dcf0386072c4c693dd1b953ae622c8ec69c3b1b9433b414d850201040a64a9d8efa1e2404e4901808238a488c8dd1029b053404e48439bd249746e645f38df61bf4010919c82a71bec17a868b22ee45e40479332829b59343c540b98df61be417986c727e217cc05c810d021e054c1ac8177062e05347288e091c4238a486987b120ae21043c080f10df61bf42f495092c2a12ba0a6c5f301ea0bcc37c815306b20c5c05c8177021a17cc082873d1086409c3bd87850f4e21042fb812b029a381c36386cf1c3a120ca05484385e61be40a98359062e02e40bb810f021a17cc7138e192206409a0a9c5f301ea02e408685f30df64fc47238153004a00ac8bb80731086060a0a9c0e301720434707810f1c461bec9f88e470be601cc01882ed02a607a47498e3103062a744808e8a953b03c421394a71d1924062f980b9021a043c7118e3101e2383c0e981050066590c3bd87810f4e24049da814b03523a342798ddb084a0a4c850490183a6415c3dc87c3029648b40c741539c1e1b8c37483491d12095c72d826303fa44aa05cc2ed006202e437486e702a6047c0f086e305e61be42f9807302f60d641a7865d04b102e605c85f30df64fc401882ed120205540b8811504ae38c47998e231c8e37dc72d81a704c60c4c50a4901820a1bec9f885f301720094015917701ea11ec019801f0dfa1b1c4808def1c1200f421680771c9a1dec3c287a710824ed42548e5308ae124c2038e4f08b2392a480c5f301720094015917701ea210e2f9803f08f60414019801f00621bec37e82ed05021b1c21680770ef61df43c287a7219e21042548457080e1b3c32e82591202387470a8e0b0c66210a480c9011cc2397c9da84591cce124c73149018ede00fc03186fd04c607f41158a9d1d420f841ee89010ec92a769da937d1d523ae422c84931d6502e654e85f300e61bec9f8810505e6394401f940f062e05540c08e190172052482b878101ea01da05cc317018602e40ec92271d3a0cb4732540f8df2503a54ec5f300e6009401586e30dce14b4a9e8a9d02ae0c848bb553d8be60bcc296873d0bee54f2b14c0f5095a455403b553d80e654f2aeace471bee55a60958018aa7b14b437d93f10df258a409595d51c8d17ce37d93f1004a00ac018873d05da0bcc2f986cf0862197421c843704b254f48bb847b2cd20e340b38157022a464c7188f331c8e3a446fb85e9025655a2b34c6fb27e2041439e86e30df21b9c1ac817302da0c5c8c985272bca3aac70c8eb71cca38ec31982bd01f207344ae876aabcb58a40958e0909f23932095c6f90dfa04acaf2852f0a663042af2c12b0df25794b38412b8df61be409596710a62364c1128b2c82571bec37c86fd0a5e14cc09556298df6006418e8def1bda57e62f48a56aa7b1bec9f886e30dd21be43738153071a0d640b9953d069d0e3637186e70a4e1bec7238e8b1d2a3a447078e8d1cb60ef427c8633071a306c1128d74abe713e427a8e1aaa7b078408f4d279c2a3aac6fe953d003117ce6d882f3246a0c5c17a81050d8e17cc086810f1b5a36bc0e981490f62210469352358df20d646dd4d278262349c07c84af0bd237140bb8dba9a4f00cc00f86fb0dfa115c20380b11b7e117c6d445f39b6203e437d82f305ea007c019802500561bf4176868b0d8e17cc3678dc90906349c41c84a908ae101c6df845908be370c6d48493246a02c2693cdab0dca0a043c4925d1b520a4c33b45f39b5636c407c873d0be6371c45785e7107620f43d587c303a204140f981a71a4e388c6dd81151c1e05fc9da842f1d19349e37d93f10df20d6418b8155112e38246d6967102f204a46938e192bcb14c461a511ba23612a271cc45b036238e2aced31726260a9a99ac03500464cd2a84c0f5204e590c72546a385721a8aa82c82508e653ee00a840ca9f34fcc7b390a0a94f1204a35549b86f60dfc62b4d298236066a672cce519120de4694547b959a531c584520188c615ac7f94f2d897e53ea4f7c58b232524663458f2c919f035c065808f01260bfc15248c7919e0dcc46348cf9232233a4eec095012647924ebc9d70a62))))) (q (q (q (ReplayFast.packedGroup 6 0x53405c8db101721be4179815306b238c20a9c15900d602e437186e90d4605e40b68ded1c76381c88c801909f213dc1a78e371c7a07a40a946a3817238c20a9c49702a50e367288e091c9a529c6f74159817205cc71840b9829a02e437c86fd05e61b1c0ac831706b248d4035838d009e059c09f81751c1e0694a0781cd01f217a47bb87c5108222bc73b84ad095e3a4c746847b090611f422b81531d2a3a3c29483cf0d52172c212438d85e61be40ac831706b237dc140838d1bb649743c687c30362053491a873d0df61b1c3518e0f02de503c2fb80192baa3ddc27981c91ee91a8e92e879110821e343e181b101da1be41ac81cd1eee503c21784351d1a3a2c23f9214871b0bcc37c8159062e0d646fb814d246a1cf414c8e47232655a421c940e82b305341798281071a01bc3518deb246a36b407c81cd02b205ec6d5832d24be041c44b8dbd1b521ea4149829921ee36dc6d981ff1bfe09cc23d84811b5e054c0f18dc682b30bcc0a68deb0d4636b491a8159071a01bc05c86e30dd20bd4176868b02ee0d246f4864d2b3a0964705803508f6152c2124de98dc61ba435182f3029a37ac91a815902ee0d246d6838d00de02e417a8dc108fe382c6f4838c9c17073407c86fd011e0a4c89581b91b6e06946d7808b0216434c3b587ab05721f046e481f323fe179c6e34deb88720562351c159029a05bc3c7434d9b7e2a946e141598e7a17dc1a68159071a1a8c0b38e910102210caea46a38e7a17dc1a68159071a02e437186e90dfa0bd417682f302fe013c09f8843235a37a414981b90d460d24a078e6d1c463a242f4835f18ad1a8e0bf81b90d9e10c46f581e90d4537ae7078e8d1cda388c7498e9501f2122c04582b9139137a634588878cba56720acc15903050d361c6814d01721cf437d86e30df21b9c179868b06b20cc4196834d1b5a37140be8dbd246e36cc443959d0bee193409585e90a4e295c18e48878dfa0a04149912b1b6e06e40ff88871b5d0d360b9838d05e61be41ac83311c4e37a40e6832d1bf2380403780b90dc61b9c17a868b1c1613cc2928527029e125c3d487ab02a643dc3da87c103c63ddc6f581a90216372c149804d1c7e37cc0fd834c9c4f05cc37c82f3071a0d64196833100de0a0436391191c324e5474e81cd020e225c14982990f521ec47398e5121ee21040ff82731c4e03e44578dff22063ad288cc17305e61be41ac8331003213cc705c73d0bee020442184312bc912ae24c84aa90871bec8cd44abac8e194c01a8424871b05341c68db50956399472d817302da37c4705801909f210c473044ab82f2396a1c6c14d071a12ac0ac878f82e236ea0acc06d05e6053491a815902a611ec14086c71b8a569407c85e9095a36ec41c81690f1236ac92e95691b520a646d944ab871a059c0b68df7071a0bcc0b795a502da0bb474882812ad2391c88c82911bb639b407681b100861e3a1c6c281071a4f5c255884302f2383c92f817502f237da421c1791bb512ae9eb84ab071a02e417982810d8e580cb0a88431bbe385492f8dfc908703e473b883b10721eac3c488432c9b073427c814eac2b1bf40b9804f027e06946ed8e0f1d1a07342f480012489580e37186e9281e4e540b9834aa7af12ac1c6814d0dc61ba417982810d8e48d46d68dc11b520d2c0e680ed24be36ac0bb8dc509f2053c3d888411cef11fc9eb44ab871a019c0a682810d8e39dc2188dad1b52073404380ed24be36ac0bb8dc50bd21b3c6e482bd090612ac22f9654a72b378c70c925f1c0139de0a6873d0dc61ba4179868b05020d2c91a8ddb1c1e497c6fb81751d22464c21584791d1617a422f8c729c7f01c4047873d009a05cc21580371e660f3c2379250871b0a64149814d0d9e39dc1c68e3f272a36ca1c6c6cf0532053437186e905e60d2c91a865d087210dc218838c9c7f39dc14986cf1c7e0a640a69603272b10dc2189394ac071cf46d68db72c06022c07c848302ee439c70f8dc4a72b38fc39e86e30dce464c7b296030872149caf29394ac0736b46db8dab039a022c07c84832a7b041c3b5539580ce39cc7558e190116227423f80f9039a08ea7b2c17302ee10ea73bc6cf0532053439e86e30dce372432e8431087210dc8c985271d6e0e340b995e49c7f0ad415e8e769c731e5487b8274910f221c8694dff81163d926e6c5c3245d24062419628910f1ea487b82728d47383c7118e6d0dc61ba4363839f074a0c5c1a5874321a601bc8b787af24fe11ec42c86a31d290536480814d007e0bcc07a80770ef61e9c4438ddb0df20d646ff83171b9638e40b88dd1112e373271ccdff1b961cf46f180191c3f17dc0954dff8df20d6418b873d02ee05a46f18dcd0bee38e46e8488781ea053401f80770efa1e240398281110e027422b845b2a7a0bcc1408899034a03d40a6803f00ee1df43c4809d110e1dec3d3868b043a0a9c03180b90e7a1be437e8359062e387c6ff813f02ee05a402d85f71c6a3a947098e39825638160e6814e9bff0a0407a888708b6053401f80770efa1e2404e877b219e1a2c10e82a71bf637fc3388e05085219746fe959d1be2098c9ca4e1f834a021c0d88e391c3e501497e8e3d1c6612040ee867110de0afc71f553d8df61bf47458e8f0792101c02d84330309529e27c8018a297433c3bd914aa66b4564445533380ba) (q (ReplayFast.packedGroup 6 0x4c2c791862b0c8e3cac24689f525a63c82b5ecf6701163c62b5cc29105f95ace18b8256a3b703d44d646118c9a3c8a0a1c2111e32022c1048f151e1e5acc16784ff1e5207a40fd862b1b9601ccb5a96b90c22050c792461181a609541088213059e07a430880352d76476c1d456bb8ade4baab5ccf151e1e13e479384ff1e5207ec016802701ce124c79281432d6f490475d4143878201a401f915f230a208c0a18764ad6b191c1088f1904123c542798035005a009cb588f2309fe3ca48ff916b02055ace1088f1904123c542798035005a009c15c8f2b2d5e47fc79484ff1e46194cb58c49908495abe15c8f2b055a3c6c323916aad5b07940b256ab9ece3c62b54c4931e515a9e161931304ba580c78a568588fa5a123b3c04b077a03e423f806910762104877893723ea103c78784f309ea18ac794931703ce3c6404581ff05721d9c3ce8105067a0592b52c00d02915a8631596a0ad470eb40fb56a185923c6404582c31e360b447958065055603ec24186c90f3a204c350569f83b2019418d91d721ea43fc3e8801304a1475e006800f23ad5a76167969ba4be3c5aa2fc6c928bd5a661d6886f0f7a1e6c408831706620e2c7878f110ed657b4082967c867b07340e78f0f067a3c7ab4bc1ff056a098c12551fb82023aec01f80e9019e372c063847d08fe12042418f251e463ca4795851b1e5e47ec32983172c063c5c1249695a17a01d28b5c1011d763c4c07480d12d2a3c5c8b5969704b145ae07481011d763c4cb4a8f1701a245ac791969904b145ae78981011d760734045806301d2034c06792ed09fe409c2798f290ef61e143bf886f108259d415c8f1f1e56477c3aa86c722d61772b4cc0e902023aec78996951e2e084c10a8035039a018c0698dcb084a14242798ca31e4e409c79485e90ef61e043bf87a710c21f0cb3a814f0b62498c78f83170e860eac1d356979b9611f423f84811e4a3c8c7948ca31e5d5a5604581cd056a098c91388b31dda0c5c24084831e3a3c7c7948f2b2d270ebc8e2569189e63c4c2a58f2702fa17a428d8f29090207442d8568f89e613fca07568d83a23c4ab45c08302055a2628d8f28a273120489c5463a8c6177ab43d2131e395a161df8440abeb20ec41b87ab2be95a0e04a8f25086257547914a118c562842b40c06b0202039ab3fcf132bb60c5c031807301d206141988351065e3c5c78f82bb039e21bc913808b00063c5478c962905221b1c17d567d834a066ab3dcf1301d2034c0678f2125e2590c3bd8785102a21049e584a70abe17842f385d71e5159de0e782b110dd59d604582b721e9576eaed96752c2b05c478e55db82da0574036847f08fa120c7918f251e5602541e78f2f2c2a1c9432980812bb559d60ae847b1b96061419a832b08fe120c7918f2b2ce71914aae5671849259a685e807cac2b025424084831e523cac04191feac07098c78e83311e2d4b368a992cc9f8301bc6e58fc100ea3c5401c8209008200dc8a98f20abcb076478e83311e1d575621b92f124a603e41e0847d1b9e47da7e7c2ab055a0abc1598f191e2e3f3c79542839e36099c07d82b30d924c5c17282831e31167e2cf84aca94f0ebc78e540f82ca3c3a986c4831e5543a6141826105c9222692f8f17041203ec4168837111243bc42c848d00d212b42cf862b262e4c2c78c82cf261a3c7c0ec8f0f04b63f861988f1c8b3f1234445915f08223f84792859f21d23ca23f3c2b904ea1f9c35053ef865a3c729ebd0d31e214e460459390a72b0c5c998cf1925723c4292fc2bd0c66123407d86c9110a3aec78e81791e4e3c4c73b883f24bb216435052539e4e49060bc8f1c910b03ec15e8884a42b3c4c08181cf23fe3c7a79ac003001e3cd28fdc16526be045c3275167a2ce3c3a8f7c573214546b66e58740a1d311fc8d68889105a43bc41b840f13720eec00b83bd08ae43a479051ad85661b2423f86a0a2333c44881c1cb1e2543a615986c908fe3fcc2b9856f1e2249040ea81d31e2a3c7c78790e91e2e18cc13086a123de092a874c0fb067a437e7ed8f1c9fc30f0479283bd1e4200441dd82b30d9203ec23f80690f3a1e6c064884110261f9422b86a10c5618cc78b8fe11e523fcc2b792411e2a4b0c7f1d3171e313f8636488af1e253f761d68f1e9fb73c4c0e481cb03a2073c7888f291e3e4af428a851d1b963f6c9f78f169fb74af428d8fe31e323c8c0b68ebb09e63f6c79582d323913f6e7ed93090012494a7edc48d0c66080404582bd00da019c6e590df081e0994131882921de20ac78d8f15216a1e1444e83171f7643d44fa80771e263c8401c81cb03a2073c7888f291e3e024408a92bd0a3a14541d7905125b2454c01b4fbb81e23c4a7bac16d1e3918f6321863c9d1f02840e34e738d1247ea736d27f0da534e62f485e31f75328644b836706da2f2264ed4c529aa389a635cc6b1a0e0de46504c69993a34e41bc8d0098b7316c6348381195d316e1bf837b18b1143e635837f06f6316a284c50f0a121bda651c5130a32426a636cc6d194538fe63383811959389e2fd863897632ec45d185351715388e59c8e0b86ca2d6a6ffcdb9075a36f26f5c51f0ded37a6393852496b31614998489786d60dc41b28b588d471644237415988be1164792415382a63f6c1588fdc82a70ab415b8fe0829b03d48748eb88173) (ReplayFast.packedGroup 6 0x3c3c0ec831b1fa60eac1c7880d101e1eacb528798872311cc20641ef8c9a3c5a060c65b07223c8c0f78f170182120479481e703d2078c7878f1f1e220c6c2578ebb21a6184682b878115e512be1c88f23240a07bc78b80c109023ca40f48f1f03ce3c3c18d8f1303c64b5c1c88f2308fa3c941e784831e56196c2f492431ef21ec49ea88410d8e12bc22b85290d52172cb5840c18cb63c4c0608f1f03ca07840f48f0f1e224b5c79486111e4e06ac88e4611a3c65ada060c65b0c22478c75d80c11e2607bc78b806703920aec3cc87c327663c3c0f38f290bce44e436381f727ab033c07083ab075a0bfc78d53b383de3c5c033865b0182072415d90f50fa20c6c12880130ed5030632d83911e4607bc78b808901823c440ef81e103c63c3c78f8f292d3e13dc902c42f1e4d478e32d81ef1e2e478c0448003001a3c440ef81e11e1e3c7c9f19242a3c73c4c32d83911e4607bc78b92051e5610a479093b305760ad478f8f1903d219c4794964302b2179c8f153b387223c8c2148f210cb607bc78b806703924dee87a92418efe590a902c65b07223c8c0f78f1700ce072415e90f50efe2bceb21898a8cb703e4789461187223c8c30884311d75184632d81ef1e2e0aec12382431e3e2bcc308465b87223c8c32d898b88523c8232dc1ef1e2e019c0e480412c86262c3bd82450f4e21bc044800d1e2205240ef8f0e872307bc78b80670392038c070847f0cb63c3c0f281df03ce3c7c7888f291e260aec04485e701f243d43cc886f21de203c41b92411d7644e425386c7240a13d4793937b1e564ecc31586c50e8610cc790804102b226b4338824507214ece20783bd08663c829bdd2411d7607bc78b80670cb63c3c78980f908fe077c78880890392079478f82bb21ea1dfc8778633260301dc004840ea40b07bc78b865b1e1e079478f82bb0392077c78880891e2603e40f38f2900ce44e4363847f0f32206487a90ef0bce038c07092050b61490623f865b1e1e077c7888089039207bc78b80671e2603e40f28f1f05761e6440c90f521de079c79480e301c244e436384391e4e13d4980920588224c243a1862b0d8a3caa32dc47f03de3c5c0e48f1301f2196c27f8f2903d2078c78f8f1125ae0aec18d96c28cb73c4c23f80f925da3aec9298f13039203e42f4865b12171eac3e08f7706de07da32dc1ef1e2e593432d890aa3e33dd475d50bf86364f52579d0bf00f9262e0f78f1700ce072486c80891e22077c0f091671e3d242e18d8f1e916703dc789465b839207940f081e91e1e4b5c9d98f288c2307940f093d71e1d07be0f786111d763f8445946118c2207bc78980f100c6079c79481e51e3e196c0e480750efe242c7b38f19090259d2485cfe103dd18460f780e101b603546e5803f00823c54790820904b2095c392833b02be4b320f7c1ef0c2120469f78f1e8f53193412c46119e1e184478941efa48207ba308cebb0cb603c43088f2b2d9208241088f151e3200fc03a877b0f061e9c3f987a91e3e242c8f847a983920784b5a92d70295184675d84830c2200fc9bd8f148c23196c30880f103921ea403a800d26291ea6031865b039203c4308912f21b23c4415f81e11e3d07be218817f1e4e3c3c45983171e26196c79184f92c9a1ea43d787b51022262c79188b3065a0c5c789865b03c64b5c0f78211262e5b2431596031e5507be0f18f111e3e3c641af838b240a2bcc0f785c115ed22ce789865b1ece3c6445981e903c63c7c78881bf06be06ac50b48b38cb63d9c2188f2311663c3c78e81791e4e13e4789898b9e524fdc2f285f5164122ce78c81e503be079c0ad816f1e3e3c447948f2706be13d4579465b91663c3c7ba865a916722cc4c5865aad8b1ec441584109167196c21880e104ba191c45956c183c61d6a459cf230cb63d9c78c808b03923cac24682b91e2610e44598f269317262c31586470c9a3cac7919603886e3c8418b8f13091a0ef407c96c1081e3c7c41381e103d2415c96b88ff1e51262e070825d062e3c4c21c843708623c9c7908f232c9a416449b465b81c23aec32d930b04ba3c54b018f0f1e3a0cb44c5465b9d76018c0e480cf01c218ac323864d0c963cac791848d0cb63c3c0f281df03ce3c7c7888f291e260afc3a2808901e227d43ca879b1e4243dc42c86a50d8e5b1412b8f6703f63c64139828105ba0bf478d56c581b603546e582552c060cec0af92cd1e29196e3238f2b0c9a3c8c246865b2d8a3ca40f4898a8cb73aec06780e104ae082478a82671e363c74b6582ff0cb60d62b65cebb1e3a099c78d83af1317262c78956c59e4613fc31581c9062e053c3d8882b2d895b26070918ca3e347c478d56c789ea256c2d88819104d5b1627f841087230e4478c4611862e3d9c78c82b90116038412b82091e2a09740e48f1d0c2210c40bc8f231e4e1234459c4f901f25412308cebb11661234308498b9d7603c478f81c901c2018c4c5831724e63d9c12e8f151e3219343238f231e561234873d6750efe409a4c5cebb01e23c7c07180e11b964dec78a82671e363c748f88f2b057e5b04791864d04b24c5c4c58f1909e6328c0458f29091e439a8f8c0cf0c8e456c98b91f0ad83072415f848d2d8213fc79481e31e224b5cb61c0890ed55b0623990e701165afe0088f19082618ac98b537b9d7603c4070820926f6))) (q (ReplayFast.packedGroup 6 0x18cc1e0840e902311ec22183c1077e262c791451f88f6126424d84951e463ca444f8f2483ab0e7c78b8067022a3c4404480bb03aa204432d851f08f6126424d84950f3a3c8c7948f251066227e2b0889e8a3f204408c81171b9618f4408865b022a3c441cf8f170232045c0198deb0a3e4d7c792451f8066204428f930f1e46196c08a8f11011202ec0ea839f1e2e019c08b81191bd61e7441983c100ce03046e584430abe4b7437b866f25dd4b763a7851d0bbd147e408865b022a3c4404480bb03aa0e7c78b80670066045c08c8deb0f3a20cc96e87b9020a372c794937b1e4a15849b5835f1e3219bc37b844307823c8c28f96b0a6f73c449afc0670ce24bbe9778f189bd7372c9af8f290916121c7918f252d6219b46f5535fa61e4cd623f8f22a61f146cb5852dd9022196c08a8f1103aa0e7c78b80670112046408b80bb1b961e642408f2908fe11f47918f250a36193c79751e38ce23c62408c65b1e5620440ab81151e22022405d81d5073e3c5c033918d0f3a20cc3cd885923c63ca496e86331e463cbc79284290ac24f2c79052dd8e8a02ec78551e3a31a00cc9128f231e3a0e7c78b863300ce045478880890176075487a877f21de05b49808ebaa31b045c08a848f091a12247948f231e4a417479748119e560e7c78b8067022a463437587230e3a120c3158f2b1e22075404480bb00621e6c3cc88590f721f0c35387451e52478c24992e9102219f28f1c1d5020a03042ef85dd0abe17840c98f1306f607da8c6c119022e372c30686f6873f3f841cf48118d0a09fa1cfc03104ad02ee05d82ab0062095c05d839f1e560afc408439f81760aac018918c81773c5c1578f1b018200ac15591e32d023aec15d8f1f004a3c4c07382b51e320af479580c7017600cc0188dcb20c619bc178839f250e0c3ca32875521361adc79481192d623c3ca358f22a3c73c5c15a8f19055e3c6c15d8f1f057a3cac05d82ab020a03046e5849b1e52478c1d483a5062e0c3c78983ab075e19bc2f395df06823de478751e3857a1af4795509b8ea219bc37b450983ba3f6c1978f1e85733aec2f184810cb610a479096432d1a1dec3c28861108216b4458855f08ae14a210ac0630902196c9bd4213a296372c6518f29042608542848f270bc63cac1088f190572022c241865b085210c47908ebb00c6373c96e84c72136147c78781db26f5373e2418f2502b2478c1df8dcea29700d42128f2f08f6125c792914b1e514b5e0e89138a29710b421884291e4e3aec79092f10bc60efc6e788b083df07ec31581ef062e095478b8431057a094475d90cf0ef6196c57941ef8c5600c40608dcb0cb607bc787816526be1c8c987905121363c6478a8f1708623aec8a5969683df18ac0f792430cb607ec01680c1057a4b5c045808d1e323c94160820b09223c54b408ebb04c6452c12552d7857a0194241865b03f6030487a87d104a20c6c78e8f1f058a484a921c1cd1e2548560e68105000a4b5cb3e91b6a40b07643bf80650cb659d478c877b001a21bc15d8f170c8e4c5a7f1c1d900ca196c7ee916b0ef61dfc41087a7029e0524279800d002a3f2c79584ab1e4611fc44596750c563f8a8b5c65b00ed3f760ec80650cb6000c0048005007e052478a87b10f564c4c415862b11163c8c3298f2b1f97120c15f90f493db019c78c808b0ef621bc3b8cf1f039e3c4a3b3c26503110cde2f381d11e4611fc19b862b0c663c5c21c93131e4e3c54b6387670d2a22ba19bc5e703a2165479183bd08fe196c060840f104e43bc40c883b115e10e479385f509ea5b1c2d6869d0abe0cdc3b889ed1e22068c29143439e423c8c1de847f00d2025432d80c109263f2c7958f13068601ac080968122de45e41628f171e323c7c31981cf286259d21a1c09509263f2c7958f231e4203046e58ebb1fba18ac3198f1726260b0c8b793c51e2a017c98b93f304b23c64018803522d65aec1a18f0e9fbb11fc32d89f49f973c8c7908f130d9e030424982c72d023aec23f865b2cb211fc034865b0ce2477c78c8f1f0116073c15b937a920321944158f210bd2196c4808f2300d211fc73b83bd23ea1b1c364840f09ea3cac3158f290ce2477c78c8f1f0116073c1d68fca920317a432d89011e5212040e888af094e1b2422b8f2b0a5219142af8f2f09e616b2480cf210bd210c47ee8ebb1e56010436489009fbb17a432d807105aa10c42148ebb02063c84b2187810f0a1f0c42091e3012a48548ff8fdd03ed478e32d8f2502b211f425350f3acea3c62407c7d7219e20ac3bd840f001201ea3f0d68d0cb6123403482b901161e64437879d20ae1dec41587e1101e18cc78b931327e63c5418b803f00ea5a9c78784ff29f623fa407c08b05721234034865b0f3a20ac437880d8ef64cd23f0c0690cb61e74415886f0ef618ac99a43378cb601a421b8f131e420744879427785860bf41408693278a11fc2048dcb09260e3c792915f104620a487b882f10b21f84325880d1e320ae4a0391850d4e09dc1c2818b1e3e3c449b88336901b0b0c14084931e4a457c41190f70fc20a5497447e1a62e096478c81fb095f0ae413a438f8c560e3c78b82c327e60bfc17e959d0d1e19a41a98f1c871f18ac23f865b00d203043198f2b09360b1c2ec91df0e863c7c1c7917901ce3c6404882010fc23c421c7c2bb00da) (q (ReplayFast.packedGroup 6 0x123e03c848f1e45075603c8f23091a046478781d3011202ec08283170cb61daa0a8c03102a2075445993c31e3507560a886e1006207541ae46e180f24cd20a8c03102a20b3c329d3ef04ad18463aa958e82a3196c78f86410c8e054403c8f231e56123e246835d82323c3c04481d30327041405d876a82a301e47918f2b091a046478781d30112019405d8105006600c418b835d1e3622cc12b8f670f2a039478c87b506be064c2af92ea80f30464787924302323c3c0a886531e2e3c7418d8f1f08623aec308848f0c560c5c05d80c10dc201e43d7d2131e3501e62188ebb0c22123c31580bb1166099479a80788dc30b141658f1b1e3222cc13293908ca71934247464b89023ca2308c48f09061914795448f82323c3c921848e8b671b1c36491df1e55123e019848f084a04642188ebb0cb613cc78781050c22052a247c1191e1e02ec082847b092e12447948f2503b6023432d88250cb60464787806508f6125c79481db01761244792808d10de1dec27b8f27084e10bc79096431d7505460a884971e520464787847b03b6196c08280bb09223c94046876a82a3123c82b878108623aec2d98f1702a23c6c1cfc8b315e50546018815105860e7a2d9c4311d76123c82b87810f5e42d405d85b315e63c6c05e81508ac3158403a45b384ca1d9c2b0c0070491123e08c8f0f2486046478781050291054608c8f0f00ca02ec0828033091e0b0c16282c11e2e3c7c78c81d90116054432d90f48a3f1f4c9b0448f82323c3c05d8105004a00ac06080e72d0203a475d8f13039a05243b5905700061b821cfc4831e56194c12c435d858600c4b5941518f561f440a891bf26c1075e87f81d5862e096a08cc1d502323cac1638f1b05a23c5c0eb81151e220b4c78f82cd1e320d7c10088b301763c740b68ebb00fa1dec3ef827883af09948f8411986ba075408a8f110112046408b80bb1b96075c78d82c3073e123c28f86491e45147e78b8067091a196c3ca448f873e07540eb8f1b05863c5c03381151e220d7404480bb231a1e547ba8fbb1d750e7e08a8f1103aa075c78d82c51e3e0b0478c835f05863c5c10080bb21ee09e20ebc1d71e2e00c408b81191b963c74198825b0c963f120ebc1d704ca147a0ebc8b303ae3ca4247839f0a3f3aec92f848988623c8a1cfc35d00ce04547888089017645220ebc48300ce22cc1ae81d5022a3c440448119022e02ec019879b0fe642d40eb8f1f1e261b2445341d781ca0b2c78c820126fa075c791435d822a44620ebcdcb0a36192421241d59e26227c7958483022a3c440e581d7113e3cac01580250182147c07380e9073e3c5c033808901761e6c42c81d50d4d075e2448f2303ae3c9408a8f110112045c05d862b1e5e417421484311e523c8410a8eba83ab045478881cb011202ec01580250182147c07380e9073e3c5c033879d1082122479181d71e4a227c79581170e86075431586951e5e41744578f2883ab0e7c78b81151e22022405d802b004a030428f80e701d20d740ea90551e3d122644f8f2b06ba00ac01280c10a3e039c074839f1e2e045478880bb0c66123478641d7913e3cac1ae802b004a030428f80e701d20e7c78b81151e2202ec24481d71e4618cc78641d79316147c08c81170066372c0eb84250e3a18fc37b41d793161d0c44f8f2b091200ac01280c10a3e039c074839f1e2e019c08a8f110112045c05d84f320ba3ca40eb85610f3220642d9498b8182075478f898b02c20ea24c5c98b1e46227c7958489087a0d7401580250182147c07380e903aa3c7c1cf8f17022a3c4408c80bb00661094315916328c63ca24c5c89f1e560e7c78b86332205227e1ae802b004a030428f80e701d2075478f839f1e2e019c08a8f110112046408b80bb0066372c84d92dd1e4a4bbc4c58deb0dee19bc1d48f19062e058410090b10f9e1f4487b882f21ea09e40c5889e931703040ea898b1e3d4bbe6e580c1022e04640ea8f1f25ba3c94315864f22063c8a96ec66d13161bda881c35d00560094060851f01ce03a41cf8f17022a3c4405d84851e1b440c78651638112075c82ad16320a9426e01580250182147c07380e903aa3c7c1cf8f1700ce045478880890232045c05d80331b961d0c3a887550dee3ca40eb866d1e4a121c2b087990f3a206441985b309e6227e30684432d620f04791435d80560094060851f01ce03a40ea8f1f073e3c5c03381151e22022405d835d1e4610a42188f211d7601041328f1d1e360cbc1d783a71e26072c71682150ef63ca4437875526190d760ea8f1f073e3c5c1ae889f1e550d761cf8f170a3e075478f8119022e372c31e835d1e32426c36286cf0ce23c6c79282651d765754789509b822e046484d435d8066045408b81190a3e00ac01280c101ce372c1cf8f170c7a37ac07481d51e3e019c7888089017604144c586f725ba1d5479481d70f321ee41ae866d1e494b7606083a924230cbc78e498b8ea20d041d4489fa4be3c749088f1a8a3f196c28f435d86ba4daa28fc1d51e3e147c78e8811865e3f6a28fc47b01a6075478f839f1e2e019c08a8f11011202ec3cd879d10b220cc28f8f2b10221244791863324be3c6c35086c7294e0bfa408c1151e22022405d847b073e3c5c033879d1066147c7928f2b08f6022405d80670f3a20cc87a90ef1022158479484971e46) (ReplayFast.packedGroup 6 0x80410a8f29092e039c048802f012a3c442128f250a3611f41df93491e1d08562148f21066e3aecb46821480bf10a4038833700560304148917900be105420d914b20a505463208f170cb60a0431583371d7618cc23f838f1e563ca40a886690ce63c6433882911e4a3c54131803f00ea1dec410891f09ea157479346739e52196c19b8ebb00c6022c15a8201294e3c7c0ee8e3882a311fc204865b05020cdc75d861704563c5431382911e4210ec78c83bd0116529c78f930321de3c740a8840c8457098c0fe803f00f608ac3e587828ca71a4c94546418c560cdc2478eba83f307e401f96948b675a247874489856643d21cfd6a91e490cde24483371e363f3c7ba8f0f1e26196c929834388fe073427c839f0022541219bcf132d060d0c19b8f2a86873c4c06084310ac23c8caea8f24866f10dc7908f1308623c8c19b95d51e520d0c7924561892a0b1cb40451f83363c421cfc1cd09f20e421c5c47f23790d7e7918f17055e01a432d847b0056030492f8f2b092a126c7928f29011a0f04b46879b10de43d485a877b21de1034b4784f5062e3c9c2b096b686673cac24a8f2509363ca404680690cb611ec10482111e2a3c64156968d0f361f94961421384261ea212dc48f092e372c78d8333084a13cc28d8ca31e1e0e7c3bd87a704b50cf632d82cf05920b4478f8f191e5607640458fca84b7096c12c8317059e053c0ec8f1e8667196c01a83bb078e0f3c7908f2508fa574479586c91bb90ca678e8329067e3c6a194c2b704e2022c19e80f1062e018c06082d50652099c78e8f152d320824199807700de00ac01c80411e4257f42148f25090a3c8a199c3ad005603043bd878110161f0c1c595ed2cfa3c42194c33d062e3c6c459802b01824fbc78f83ad06be3c74198833306523c3c7e0921526290d7e78f8f1901223c441af88f8891f0d749f94413a47e3ca21aecf1d067f0c5c198832d1e1e3f8c78f425f807e45aa11dc265116645820eacf21008209942d9814d1e4a1e14420842912023c4a0c9cf0f03b2459a0a8c4ff02e23c3a08ec1cf2d4504661688647269502ee1618652816f1a14154407983a24c12015c0791e4611fc789802b1e56123c32d815102323c3c05d810515d900ae05b8f290326196c0a880791e46046478780bb020a00ac060811d1e363c4c0e692ed1d765a042498f25011a209208ec0791e460474b4d419382a2047478b80791e46046478780bb0cb6064c79586332d3e3c7c162969d1e35064e0a8811d1e2e046478780bb020a0b4c1668f1f1e32076418d918a82a3196c08c8f0f2486047478b80791e46097c78f8151058a0b4c78d925f1e5505462798151091e08ec795415182323c3c08e8f1703263c7418b825f1e3e01e479184f91e4e019405d80c121ea1dfc19f81510f5e09940ea4151823a3c5c0a88f1102323c3c03280bb00624e448608f1903fa418c95c8f1525f20a041d590af1e350cfe122807d2d6d064e08c8f0f09e602ec082819284bf046478784f3023a3c5c05d81050636064e0c98f2b091e1daa0c9c19302323c3c05d81050ed608ee03c8f23023a3c5c3198693016e3ca40a88f11004a00ac060808b011a257478c8f25092615cc073958f0ce6520a0c9c11d1e2e02dc79481511e2201e479180c101ca064c045808d1e323c9416685731e56177c3398633290625720c9c11903263c3a0ebc08b04764d8208ec1d702323c3c08e82cf1e3e0764b5041d7816e3ca408e82c91e32022c05d82c31e3622cc08c8f0f00ca0b3c78f81d90f3a20cc12f886f0f7a0394082803101823c4c1d681d703b213cc8ca85d684bf054478880791e46157c2b994071e4904760a88f11023a00cc00f8025005600c46e5825704b2190477e40b7806202dc78b835d059e5acc05b8f1706ba0b3c08c8f0f03b601e479184ff02a23c4408e811b017604140188dcb11fe1ec4415865b21fe022c04680111e323c94209862b04be19cc19f86f686bb3c7c03c8f23020a0464787835d11fe1ec441587ab016e3c5c0ed84ff00ca02ec32d90ff2cea5afa1aec0b71e2e0c5c08c8f0f03b600c412d96a104ad02de3708f1b00f23c8c44f8f2b0c66147c08c8f0f03b613fc05d80c106ba02dc8eb969f062e229a28fc0791e460464787810505820b1478c8f1f0636147c47f435d8cb60d7244fc1191e1e076c03c8f2309fe02ec082865b113d1b8608c8f0f03b601e479184ff0176041445986e11e56227e24788248dc301e492f8f22891f022c0468f190ce23c921aec1191e1e02ec0ed80791e4613fc082882482a305441ae41d582f23aea0a8c1d51e56054478b81191e1e074c04480791e4602ec082865b08fe3c744e4876b1e520c5c18d96931e3d0d7678d88b302323c3c0e980bb01120194370879d10ca054478b835d06363c7c18b848f03aa3cac06091c91e520ea403c8f2302323c3c27f81d30e8616c42f38f128dc3046478781511e2e0d7418d8f1f062e3c6c24781d51e5601e479180c109164724794435d9e3622cc370835c891f22cc0ea8f2b02a23c5c08c8f0f00f23c8c1698f1f063611fc1ae41d582a23c5c03c8f23113e07540a88f1702323c3c1628f1f0636196c24741d58cb60752453d6871e3d075603c8f2302a23c5c0ea889fa4be3c6a0eac1191e1e054478b848f1e3a0c6c78f81d50182484a3e9d15f1e49)))) (q (q (ReplayFast.packedGroup 6 0x20c413c818b0885096e2b6819c846b046478b808b08fe0cdc75d802f055e0994459821580c64522109c1191e2e0804045847f066e3aec01782af04ca22cc0319149066e3aec01781191e2e0abc13288b32ce20764787802f11660c5c86f411982320b44795802f05923c6404582cf1e3e0aac06b88b3066e3aec13b8f1504b6084c10a8f228427120c45983371d76084c31593ed04e2082403783371d7600ac01c8041006e3c841f7823684271b24109823484b700bc08c82ab05923c6404582151e4609cc1414215866e3aec326821504b63ca2141cf21066e3aec0178f1d116604641648f19059e3c7c13b8f1508120ef421d828327da0ca47894283866e3aec031862b111605c4877833d1e1d09de01f826700ea1dec3ef92c284e70cdc75d82671e2a08249694271abca26b20acc2731e39046601783371d760464791847f02b218ac3238f2b05661b24109823504ce3c5444486a0846b22cc19b8ebb00f600e40048041007e222c7908f151052189c10487f3046a0a0417242138d9211fc19b8ebb11661dec3c288211082167a0acc1191e4600bc16a83371d7603049858f15007e099c03d87830fe60a0c12c83332695046632682130c9a030424c934a805f0cdc75d8f1b023200bc78b864d091d00be78d811900e2030413b802f090611f47958f25058e0254073402f867e09dc0ac8f19056a022c19b8ebb1e3a196c78d811900e200bc03180c121ea1f449b0831704e23cac163913f0ffa039a138cf1b005e056478c82b50cb60cdc75d8063067e022c87a87d126c21e6c3f2879d1026080413882c50d4e09e41c08f1e867f056478c82011e3a3c6c01780c50ee20b141d7913f05fe0be479586c705021f9a13bc1591e32080415a83371d763c7432d8f1b023200bc03180e508f6125c24c8f291e5609c4139c50903b63c3a138c08b0f3a1e6c40987e50d4212bc363828105f9056619b8ebb02b23c741318f150cb63c6c08c807100c603048bc82c104e6125c24884990d8e0ebc7948f251e563c4c78f808d057a073c89c41598cb63c6c08c8071005e030478e827122f2056423d84970922126478a8f291e4a3cac0fe808d26fe0af485a833f218109c678e865b1e360464038802f066e3aec03180c11e32022c15a90eb0fa242d413b827101ce11ec24b879b1e520cfe28493691e1d09c604a8271121909de78c808b0cb60cdc75d8063058e0b147958f1f0ee23f2a138c63f0c8a19f20accf1b023201c419b8ebb018245e416093d109221b1c7908f25029b01040a6411982b23c8c01783371d76030432d847f04ee3c948af90ef1076046478c809322f245bc78b82710a3e1b1c36784a91e564bc415e838f27a2098c78a427180da3c3c19b8ebb2486461415d841482333c8c01783371d7609dc792915f105242d432d833f02323c5c15a93610836461418b90df1e1d0466138827702b2030408c433f84e209dc7928f2302b2030419f8f1702334f1408c867c867f00bc19b8ebb22be208c87b8201056a461489f8f2b0ee212bc162914284ef3c8c23f83371d76196c0ac802f00c600ac060809522de3c5c13b833f0a3e3c6417f913f058a3cac78f87712cea43bc3e88411113a13cc18b831b281d147e0608fd322f10cfe0ac80c1012a45bc78b8f23005e0cfc79582c701ce01b478791e3083711fc19b8ebb0cb6018c78e83af1e3e1dc418d839facea1f449b0433f88fe0cdc75d865b005e018c15e838f04c63c5478e83af1e263c7c0e782c11e3227b4b3a90ef26010b0616096b884ef0564060809522de3c5c79183371d761b3c79582bd071e098c78a827705e6470483442778d9e3cac3688dcb0e820cdc75d82bd071e098c78a82731e321f84794847f0cb600bc90089f51e4109ce160934c82b33c8c01780e502b21cfc1398277227e0bfc79586c7067e221c78b433f850211ec19b8ebb057a0e3c1318f1505223c6410087e684ef09cc23d802f066e3aec13b8f171e2603c41cf8f2b0936125419f8f291e4a43bc0469303082b529c78f439f866e3aec15e838f04c63c5478e8291075e3c643b887e1230a0e7a1c7c3371d76196c3b1433f866e3aec24a87d284ef09cc179873f2b3a191c13b8f2a852b3d9c85482a684ef0cdc75d82771e521f8478c835d1ecd09ce01780e522b60bf479583371d76196c363960508f6018c14a8f1704e63c5478e83af1e263c7c19f81cf1ece439c78c4295866e3aec23d82bd1e3a0ebc7898f1f039e461479284931e5222bc3a2883f10b21a92139d151262505660728dcb276211ec07283371d76018c01580c1050246b468f829505363c6478a808b03fe3c741d78f13038e3c7c07881cf056e1e6c3f282730a3d05460ac83bf00f6017e3bd8815088100be017913f1e56190478b86331e46190478b802f227e3cac15e84291e420544060807122f20cdc75d80410cb6190478b8483071e025407382c500bd0e3e241865b066e3aec7928159077e11049208830805f190478b80c1005e1b3c1778f2b057a18cc7918071085a10a47938f2102a2039c04a8dcf0bd23c4a0a8c49709223ca4792808d042900be3208f17066e3aec017915b05fa3cac15582c5058218cc79184291e42010419b8ebb0cb6120c02fc9ed22d500be3208f170c560cdc75d806301820bac32d81511e4601c42148f210082017c78c808b056a) (q (ReplayFast.packedGroup 6 0x3b120a4d2fd20c6428c2c28e8e82873c740a88f0f066e3aec01780e902863c5401f800f05763c7c1578f1b075e02fc01580c102920c5c8978f1125fa4e04851414986b21cdc0be4143801e0aec78f82af1e360ebc15a8f19057a050c79540bf801e0cdc75d80bf1e2e0abc15e82bb056a098c78d8f2b1e3e3c6478a8f1d075e050e367829105f502fe00780c7066e3aec05f8f1f05623c6c1ae81ee817f003c0638142801f003c23f8f2302a20cdc216817c801f003c05f8f1702874fbc0a88f0f005e03a406883371d76095c12e864d1e263c8c0a192ec817f05240a88f0f005e03a419b8ebb03aa3c6c05f83ab03161e043c187c30fe63c4c17181cd06ea57b20c5c149005e03a419b8ebb00ea0854001818a817f052400780bf031608560a892431e1d062e0a4818b005d02fe0a88f0f005e03a419b8ebb0116022405f8f191e224ee43ea41d58292003c0a88f0f005e03a419b8ebb1e2607343ea8f1d062e0ebc0ea808b01124cc20eac1511e1e00bc78981cd031703a419b82151d75052600781511e1e00bc07483371d76018c13282631e363c5478e83af1e2607340a4886f21ea1dec877964303163c8400480050ed609144458270829305447878f13039a022c04493950291062e01780e9066e01dc75d400f82a23c3c01780e9066e3aec0318f1f03b2003c78d81d51e2e0c6c913818b1e2907560078f1b03aa3c7c0f7c3371d7642a478a803f005e054478781d901d2018c7b38f192cea1dfc8b5400f83aa0cdc75d800f04ce099411d8f1504123c5a007c02f01d20cdc75d81511e1e3c7c0ec800f1dda3c5a007c1d5066e3aec007803f1e2a082401780d104ad003e0a88f0f1e3e076419b8ebb00c600bc07490d903aa3c7c0a88f0f005e03440458003001e3c640f78f15041608ec11a877b219e09049398f1684830c6c124423b805e034419b8ebb04ca095c78b4235805e03a419b80751d7507be0ea81511e1e3c7c19b8ebb04ce07bc78b831b11e507beb5e81d583aa3c5c19b802f02060cdc1ae8eba83ab0c5c0a88f0f1e3e076401780e9066e3aec0318eed244e099478a8f1b03170524437876b0ef6001403b4149805e054478780e9066e3aec045800d1e3205249e890571e421e04b21415182a205740c541938bce16c20c5c11902a20cdc75d818b1e2e123c3918192831700bc789815103aa3c8c28d8f2903a212042888f270bd20cdc75d85f5031603a403181ef083e2cac649895d048221ba0f7c02f1e2605440ea8f230a223c9c2f4851b0bea3ca40c584f301d20cdc75d806305723c9403c8243048e2b9a0eac18b104200bc789815109e603a419b8ebb005611fc984891f1e563c943388f19056a1e5c0e88fdb0825064e0c58821005e04640a884f301a20cdc75d8dcb091e42a43158f1526da445c28b81fb1e4647ec208418b82a200bc19b8ebb0232062c78b848f0e461dec07480cd019600ac6e5825f2c863c5479090a904120cec966418b8ef600bc08c815109e603a419b8ebb0316098c78a8f1d2c863c849e88f1908520ad4791847f0f2e20443b8418b805e03a419b807d1d75054608c802b018205940a892111e3d05460178f1302a23c8c01580c102ca576c18b80e901a6034419b8ebb00c6073c0c58f170576489c78a81930c5618cc79586cf14220754790967b2c863c943bf867121e50756313866908660d548264193805e03a419b8ebb0576489c78a8f13039e018c4fa8f2127a20e7c78c418b805603047f0816482a3585401580c102ca00bc06983371b9605447958185066a0cacb3941598a6614d468c415182a2046608c8f1a82a30cdc75d8f27005603040b2802f01d2034c06680cb1b963c4c0c285e9066a0cacb3f955d07a21dec0f78037007201da08cc337005e0b54081402f805e22cc0c58f23046a046424b81591e5104660c58f23066e3aec01781191e2e099411a81511e1e076478f80c103a63c44048807103b63ca48ff8f2b0d924b7c78c81d5055e22cc11d877b0f06433c3f990eb05ca43a431582811e2a4294212415183aa064c0c58f23005e046478b82af066e3aec132802b0182059418b823b0ef6433c124824f000e18ac79791c31e4a0544790423b866e3aec01781191e2e0994459807c83ab062c791841f04e63c7c11a818b1e460cdc75d802f02323c5c13288b304763c3c0ed8f290a163c9c03e842903a908ee279819303163c8c08c8f17005e22cc19b8ebb0a22146c7938f290bc60ae411d8f251076129c21492f084e708d40c58f2303b207742d942358326062c7918071005e046478b82af066e3aec13288b3018208d478c809304e63c840208213135a3cd43bd8783011a003c31590cf10c21fcc7928f2f0492124496f80e71e3e0b3479592bf06fe5a42139c18b04e310a47914235832600bc08c8f17055e0cdc75d88b300c6022c87a83371d7600bc08c823b1e2d084e020807a83271204794802f02323c5c15788b3066e3aec132821303263c7c0c58f2300e2120c23e8f2b1e4a02548ff421383163c8c01580c12bb6059428d864a8317102401781191e2e0abc19b8ebb04ca22cc060888506be11fc795818b1e32024c16680e700da3c3c92188c10429062e08c8f17066e3aec0178265055e11fc4428f2b08120d7c10082131e3e0b4c11a92431e1e488404880951e223c941e0823b0fc6) (ReplayFast.packedGroup 6 0x420a2b0c0950ac132861408ca09c73023c8b84deb81d63e5a6f4c2f31e11373e2a191d49b971564ad2495b89ea256a488c1a7122119ae33f866a9b4b14fc94c4c938e56324a6cec71f2c11361e33f90969b0b12fc86241a383be068a6b3c06b2c81347e33f95d89a3304e4adb4cb787325552651c67f2c39324e3808da4991716248c94c638b0a57325b4c30d2a0d027e04f943a965708cc11b820b267d09e62b9827895f70164842479b81da50da0e9c1d32031052614c814884b701940ec879a8377078c08781bb04b52bce37693e695db10dc50642cf859e0972573c3e10a6a4fa253dc555252928462b1843d0d4527b6a30873293cf1a2c91949c98bf6180caa149b3876e262e16a889292ef0e04a3f49578e22255a435c86b273924362e6922e920b1a2c17986432be124062c787ec91ff050429541aba25206ac76b48fd848a09b225ec4b30e0a14d4398965311462284422884d1ebe417c28284bd0092073409680f90f4646e247cc0830142040a479c4c1134123ae09d83fd09d9230636e831e90fb1c2434a887d28dd22ee1f684e89167154448248a7896a41e42b281212a89227e34a8d6e913b17eca7a48958a8e148a425c3e12966212c30c48898b0e58ca443c5890bed2216391852690b707440e788b490b334840948a7a907f48f42bd4833903e039c2e78f68903f173490b48139b0e114407388118b962d6233ec6b724b219f434290409017045c18848098cf619d416686c48fcf3f1c80f47e5a4d64f723f1c6952866279c31b47e186a61f561cb83b48fa717ec17d47cba2ae05ea3d7c3c702d2149a3d4c6812bd506060ae90a50302574cb0f479f86ca2da23cec30911351dde2e484c725111dc659d876386ca2d723a6c4090a4d12a623f84a88e6f011c1f3881f01351a9e1aa854c8ce714cc9ce4643846608dc345914087a746cc8f2432789360b4c3aa867303d2070c353832707a60244af4958687a71d54339849b0e6e190c374873b064e0b4c0f487550ce6070c35381c70122126c1e993c723fa442c86683af2c7e410484943d3821e0f4a321c2d303d21d541d487550ce6126c3218737a32607ba39ac8950e991b861b28afa8d9b0d9457c46438ce61b34393867303864dc48ef863d06720eca193c2d303d21d54353837709361b8419385dd07521c9c9c5852d0d261cd485388e6864f19cc35381c7064e477c3679146864f0b4c0f487550d4e01bc0368643064e1ba447583a8864f1a9c33980cd0e821a1419393268e2f12cc3829098864f19cc0e181c70052006c013810f012256bc3aa81e905a615c431e832707511b8606686730b2a474c38b868522b641cc1dc46a785a61d54a8046a588fe4bb2350c1cd03e519ce2c2858b27c1196e0e691b68c9758d49c6927e8c83191c77b463f8d821d5a2ddcde91fd2058497941a1833606840f185768b671aac9b940bd8a6e214c42b88210f82103406280bd03e516c6294843a8b3f240c8808e2c8adb3ddc85d91ca8a3f0aec13191da8a2f121c971451180f611fc47e450980b201540e2448fa4c2247a244c08d263910962de85f48837255c3bb94f4882b1a2c4a84413821e06721e8c05301610ece2a59198873f595c32a438fab8a318a1b0c67b054e12549bc435f9a7a36721aec5bb16b10d263418ebc867f14cc42d433d867a0cfc76e82631f790cfe13382611db50cf67db8ed904ca3ed219dc68b1ce50cde43987f92676186a19acc2515aa2cfc9fa8c2686671aac3ac432b8e5e447c13543298d5e47ca17dc3e10c310b9626484210a4d060602c805103010b8e36b84dc85931a4415442b9872e487a141cd670b3a361213cc1e32ac109de37686f5069109ceae8867684e30bcc1d94243897e100211dc68f0c51085602b81c684231e8c0974147828e1bb44d04147828e084432c8365185d08460a3865919e5051e37f9473042a08440d286ff1012211412195e304760c241c082710a6212cc8438fdf116a429c44d88a1028e05142d185ff0ffe0c7c15e83651ebe22ec1f2812d0f3e1f7c3d98275031e0d82138c23b0e460d9460b423b8e46090caf18cdb108a08ec5b08531108a097c42e82110966339c65f85a32246158c1ed843d2b5908ee3918cdb04be08ec65f424386e208d210ac725042a090a12fc531296508563928659192208441d188a310ba21143918c83049e31ec29894b3042a31ca120c3db141908563928c7b0d0a085412095471915090634287250e46320c63d84b3042a0904ad642578d0a542c151869312ed093e34292328493315c1b28bbc848f1b8c3a0424396a20dc45de4241991610f4a3a423b8d060856391871d0dda1d1c9448195042908d61b38bd2842b4ba42ee42118e3a30dc38e8cb683df07a42ee41d5889a48620c5c6911e81054624081dd10dd052607f80550166410c87c4143821e26ca08cc0f70911031e0f081be818303e491140bf80ae57f205dc6c5092a19ea017c44700571a0c92c400f80560c5c0a18f1702a23c3c007802f023242a478a96af2d5500ae19b802f0206050c78b800f02a23c3c01780c71e3e00ac78c96af1e2a082405d402b818e3c7c0a18f17017e054478783371d7600bc074802b018208440a48f11225e00e401f8f15052208c2063c02f02863c5c05f81511e1e0cdc75d800f018e030c07482bf1fba3cac03a877b240a))) (q (ReplayFast.packedGroup 6 0x165c76b81a7097900a6038806b0aaa4d3c273843a804b26f4030802506ca264c1b9859111a500962cd90d9270e009424f8a0106e243fc492402589c201842cd80df06a2081439e938700520094013806d09a2037418886f70bf20d944cc89732b06267a036c06d00d6152c0be812106ca26644b985351339037e86080610b36239c24491030aaa138406f938512fe1cc4451884500da01ac118817b0b0a04844f489268a0f261c4b0849f12751226036806b0a5a060a236c47f13e9018603086fd0b3608149c992ad0b36018423683fb0cd242c406f446d80c2155419dc07100d610ea11fc2611b6908c6036806b004a006c4bc41ed91ba0dcc4a340dd940e27da06dc1ed0ed50186030893111f50186473859b21b2081406d80cd00e201b40358025003601842a5964f2bfe149c851874103860cec21d862308da0f2c33440618b36436411885070dbe25fc4ec87311152445443a817700c23a9c87f898080c313840e382310b3608140d280dd019a01bc036806b00c2006c013827f016625f41d7833d12de222421989890e821a243468469123619a448a862b1d9209ac7708efb1da23ba4772823f01f60734083804909113b2627083ab00da03c401e96511fa203144fa8f84931301bc03586fb122a36cc72082651c8925f627080cd0eb2456c1db487589c2069406e80cd12fa26243a08377218a0edc17e868f1ec2565a118c01b004e21d4118498989c20eac037806d1d9226247ec8f911f8600fc7e84ec989c201ac7838eeb075e3bd4780498984c609947f883af1fcd25f6037806b0036009c92d8dc51cca098c72845078b361b7c9c3806d00d643040c1817b0a5a048447387331312228c4be88450a0d262681b88a3108a141c493c9271281141e9638506914f166445349838d0a19da36fc59b09c21b7c86c459ba1a2166a444c06f00d622244c18ecb04c23b324c1c26304ce3dba2cdc4e10b360d4488f48fb930e232a43ac01b004e496c47d459b8b363b244688eff130626244958875044a543a48dc91b06e224aa77fc58b1dcf1bec93d4ec98b363b2488f835109c124c61b4837312613b261b9892a911301bc0358f6b1d9209947b648758ab24d3a2cdc5590b361bec43a88888b37166c4c0d0b10cd125be038806f00d63f5c7fc8eff04c23b9a444c7410b0e44022cdc5590b36165495d888921e1166e2ac934f220204e476f9339114235544c0859b12dd26068478381130224c288fc559220544662ad910380da01ac0c151018ab24b0487850ff89c243ce3558f7aa18b1a2486250f1804a006c09f934e93d341e44f450e78b024a723b3d0cf0ef61d9a86fc68f24653bd6037806b04ce098477a50d19e76322c86842c9815a0b2286cc20500e201b406f854b27164fda868c559218b198cacb50c180da01ac2a58182a17707440f949e99ebe27a285ac70711253e2e2598f8aa16301c4037860d0d6e520a4e4c3490de24a22300c6011391426e1338ef49e77161c9fd4a2f945e535c5a14b8f94660dcc5a3497f8e0a1c1c4bf47cba57a1f2a5c1c58f09e12d465d1932b16a1192e325963524912e065c08b8f0a622e0a798cb41152f14d459d4a1b8a8e17d2281ca1b0a0506b60d68f3a951f2a5c54785a3154506b60d681b1034e3cc27e0d5331f82308a1c8c45f008e0ef41c5965d07d10046a828011072142662b7849307a9211e6c98d771aba211c6d15097891a1042644c7051911153e2a7858709e1420e1de9082a10b55349c7508380d212348785073827613b282ec20920ba574498b8051118608da82ec05120b9133626784cd006d417610490d0a0ab1d642ef5043875a4382590c5310a6a2c82820c48d2d8a053a80fc4830d9212b280cc6071e2e20227f4d3dd1c3a18a27f1d22508750b8e42282e29fc311ac7ce4fdf80aa08da539d4bb06d629ca527c36906ca293a7eecd4b1b3635fc2978d629fb71a1430a827d0ced3f4e75d926501393f3e04994029f8f02248a24fc589ee074a30ec5fb044a18727e0cc370b46305a6b5cd6b1b293ef63098615027528961b9837114493eee111822516953ede610853118253d0e7a18a3594de0d9c51a4fb58906517a7c7c1e5076a430a79acf35037d3dd60df81c70b0a58027a0d05903a53cd69c081a29e5b022c15690f4843709f410d440188021bc49474f2b8e1216643a54f198a9605740bf8f190062132c08883b325353ca629a90789e4f1adc92c46058c0a08ea792c3f70f513c8e1ac817e9e43125422a4f1f9e3605f21d2c3a5058a52ba78ec2af01f6589c13293969e3700cc011813e9e3305740bf8ef3009e04fa78bc6bb24b13c565ee8a7102523362789c4bf25693c46b078bdc993b1c0c64e42a185fe0a82634ccb90a6a32fa539c37314e50ade15d82b71fe9316e62d8c689e1f50b41b2837314d93c362e892e69e13045cb5641a1834215f2776c3812101337660c836519b93b6e76d8edd979e0da45214edb86e60d945314c898e0e1c046444c1f99c60d9460f4d8f9a7a363a09dc133027600da3cdc1cb0f3519f6306867c87671c8c1d9498d839626322cfc0410b3d0d0e07c83429cef03e473b470b8e16536a76cc6fd1e5911262248f8e9d8b022c93749b9890626e2356c67f0d5932de0708cb6939f12144e74ebd88b25a12475c55511d53aee23f91f485270a4ca944e73852e) (q (ReplayFast.packedGroup 6 0x4aa48da912c99673ba46598bec9dd30d8c9ad4ee59dd232bc1b28be89acb41e46b24301819e3b9214cc299060143c60c18a752d592b963838ae4a0e741cc8788a20a207131c86c510195ae14d45684c83a202320c63d51018a6a14cc63c4c95992a14d463f4f319e620dd45208535148d43fe5de8535177143c61b38a3a94570dcc51550378a6a14c460b4a2386e640dc51150d98a965322868cc330a6a303a53ac185021a060a4f4c9e9299629d26b6c4bf1ad93e9629f929691770abc77844eb8aaa13ac2aa88bb027535aea528d6a9eb3179c45a4f3d985e14d46054d73a9422faa658c36506d632c2641c5311905353e6a785351ae531ae15e92d68a1f143c6354d6d8a7e35b438f80e72442174c2924d3b9eb234ec79e8fa49adb4e3447692489aa353046a84bc18e0e2f02642c70319090a0e14185991ad943161b8836717a9430e1b48b649ac3358429a8d9894270dcc1b88a12a183533460650b1a162284c1b88a14a1630dcc1ba8aaea1430dd45b54d41a20a350284cd09906ce0d945995099969a0dc45d94ff182b60eca640cc990a6a32020f2c1e903ca148a5a1cff117aa0d9c5a1508581a2033c06983a911b5225e44b8ca12c362cda839c37506d22cd2835c555255d41a61ba8a14a06f0dc4a6e4c858e0a1c1c6424ef59dea0a8a81acf6b1ff140865e1836518b91f2e83e8139038e1f2c0e04ff9968e0d9c5ec4b5596aa0d9c62e4f85a24630a25c7cb8f1f0a0dd45264199899a06648f54ff186ca0dc45b14fd7957e0dc456c4fd382ee0ed27e7c1e70eb53f362e180e69f87230c8f386bd08a9096698b82589f7b029423a4fb180aa01640e34f9183ce0d3a44ac15d11293e161b88b8e9edf13342bb4f6d968a0d9c5eb4f6b86e23e4a789c731114621143fc947906292c8607080cf05f91b863708ada84b33c4c12c4b1796422c5a7a6c7ed0a7e16047a685249ed31bec30395ca9e9f07a42ed4273a62e09ca7a6c1e92ab10c862a5832097c72f8c1b18bce9e270b0c1514f07999614cc6674f018262573a77ed61117c5353e6ac85331a9d05660ac8d250a62347277dd4b115093bd6a5e82a492e71c841ce89729dd30d8c1b58bd49b230daca774d838afe1d026bad31726160a8a6adcd751b224b1c6ad4d07975a0d9c6834d6b9ad6360a772c585032a468a408c4c710213b8610c867895673b841b2837115653b865658367155d3b7e06780d30bb53b4606795569d9b1bf443589269d974a8445c4ec98aee1cf437b48f981ce232c47c4d51ab12354258bcb150a662c5a760c5dd03c615f2736c2a31fbe0a926c3c0b9218534060d38d3495f70d946794a11a11a126c9b94a078b3a12f2500cc3f13ef0d9468049f1ab1e491a2dbc5b724611b0e36186c101cd27a61b7837317d1278e1ca80e693b3107c6e74989896a26224e8c53d1e2526f62298674933f1614959499d815a16440e149998dfa47324c9c6932a3526262cc8a108a0f164428349878d721aec07344898d5619fc24483328daf14cc36b45c98e3e17243ad4489891203324c0c5d101cd25fe08188fa92fb25f422d84591e9925f6810845f1e9d25e649188fa92e717143ad463f8e3e174431f48dd87322372267c44d099d25be15182a712d703fc17f48b38b1e22cc09c85510be24dc40e049678b8a0edc4b0c2f712c1192e6ce864a92c321d4476958c8037006c7e7495f803658da266c01b0999252600d9084928f006c839494180363ef249dc01b15f504ee00d813a8303006c0c048138036204a419c01b10650f4e00d83d28b77006c2dd432980360ca2325c01b0c9502fe00d80be9263006c736492b803659b2493c01b1df9249600d92829237006c8c4491580363da2486c01b2c7d23ee00d963491db006c93f48e7803657f2472c01b2c25238600d95d291bb006cad948db803641aa46cc01b2b0d234e00d895e91a3006c96f48cb803645da444c01b24d121e600d91fe90eb006c83440e78036039a01bc01b006d21ae00d90348dbf184caa846d78b2e21aa358c01b0b0a1aac33f8fa9255a1b8c48683332c6a0bdc36945b98b7248c232dc6db05f5188e1f08ae70daa1b5c43c86188bd753a4942459b844a27422b1c2f30d124c6a283c0ad2b5a071421e951289c31834b1644d18b2227c2267c6831e4d12261658219040a3f32066d20f019a19aa19ec01b268e25ac0f486b10e3a19fc3068d8721424ba429492df2c5a0bd4369433b8062557a118d4e928e1081637683d52132485a0f6c01b099a278c01b41b38dee037e00d91b281bb160c8be40cd8c2627fa038c583089a1a0c944857b208a133c0cd406f8b921492036c6b7268901ae1968f6680c313fc7e9401b89c2006c1ab801b223208142ae8738805300fc32d4027877a0f9a00dc01b11da006cad0402588b2158a00dc59b00c200942c090d92c9e037406f84e106a2161476f8583040a4e1c4bf81ed0e6222ac436801b11b61cc4451884509664b1c01484da80371384037806b0036009c2f585950eb60ebc19e82370cc6141a014c0490e6222843ff801b019a02c427083ab00de01ac014837311a22364181837107c2238432c88e5048a54fc19181cf1fa23ec476040298366232a012c59b01be13841a88061270e0eac014802512ce250449589490a6a40dc45188ab108a21b4794912307b60cec2a5894724ea) (ReplayFast.packedGroup 6 0x2ef283dc49f153d41ce1b28a6a94eb127c567496f886e10cc0c28a751c3910964b7842524a525be92784259e1e1094920921f084a1c1c39788a3108a1ea421484330cb20ffc1ed86810c0e39bc37d90731a3e09f4469941b285214d482f84db1dba12c44b7849f2421109678787070e5e22843ff88a3108a1ea42198659086e0f6c340921f0df610941818d83283e0dcc1b28a6514d6285c25a824509be0c8c090907aa4b30d9465c44258e0e1ea421484330cb20ffc34086071cde487c37d925920e6347c6c1827d11a6506c2988edd0996109292cc7a9086610dc32086810df6360c91e8eeb05aa224c349928b26ee124c2fa525386e6294e1b28a52a49f28e41b48bb2a4873c3c920c37306ca50a424f8a5ea47b285491cc369159548ae5f9912317ed489e59f83751489488e24f8bb6a43f0fec3d452198aaa251a90bc49f147d48561b28a1692c358e44b04a25944a41ca909c6fb0d024ada908cc03176e2f2c4bb8bfc945728aca70520f86ea0dcc5a0520586ea0dcc59c51ff89364a2a41fc44d0692160c404849b01c620fa265c4cb12df1c7ca2c94a8884b109476c4253a62e094c4b749bd8142029c4c389bc97574cac5d550a1a3fe428453851ff86ce0da451b4b4fa6562d3a651c0310cee328c13f415f8e42057a1b0c27d06c13e6e3828f9aa3fb14d45c251e38c1a1adca8d42a18126023c06580d705413f8e7378af082bf0e740af834e99c7033ca92428f85ba0a3a648cfe3248d2be667c8cd70a5e338a572cae515dd2bc635f86bd01cd2b96572836705392bbe5788af915ee188c5774c7b893e330a584c5d312290a6602a8298960f1c7435b806d0eb2478ca2b4abf992231ec2f58c72853b2afc55b8ab922e22aea149c5c30dd61d4c1db8293053a008c9754b0396c2127c5ad4b0196122c04583862316052d8e5a68b65113a2d8a8fdc67f263547de1cc963a8cfb183435b867d2a3547ce3838309263147c667b8cc519fa188c66a4c4f98ae127c627456b8e3a1a1435b856b1e4d479638e86850d6e3c9c036875909260e6c2eb456b8ad61d02665cccb046232ea572c70515c9478e35b860d083a124c33e9482a3af2bdc6bdc49f15dd327ea5a8d5c990f165c25e4b2d897655ba550caa1190e1c3c64f4aa18e221c4c6bd4a93962e2cb4592852f16392a2e5508a8b0a5e2a4a8eac2dd112525fe4bf83b6996f32dc97b4d7d838e35f40e04fcf898e52a26ccc1652d5a3f3a6c0cd9901ca3b626a1cd811a85474e33d86750d7e4bda831c27d1a3d41564ff87568ebf09fc83180e101ca1afc82a875ea393580485181e30eb9470e0cf81e12d812d662e78b58a383113c8dfc6bd0ce901ee01f807aa37b1d3c4ff86749fb30ca433b49bd9fb2024c06f89bd006d15ae2b58756891319fc35584890da61bacb05866a9acb3d7c6b251b989362022783cf070a6214d466d4d7d80ae35f2244c6ab09121d5a71fc4830b421de26abcd57293638fa8dbc5950d262722893c35d01cd426e24d85de9b1716348be437b86f60e041bf8ca486f7313c1bd8c609afb071c05980cf2145355e67d8d3706f23262672c0d101a61b121c7cce5071e0e04ae28ca89a7b35f469e4d1f9aae0a8a504c67f1a3e19d24fcc71f0d7a55d24f2d1271b15275e4eb89e5141214bc4fc4d9984fe02ea6c7cf4f0a453636228924e9b030f846b14d7d850636342cb8d7c9a7b0a0c6cc435f9a7a0d7c6c785971b013fee24987568a5754e439745218a5605ac2904fe7806a582a76cd37710112b1e3068ed8958b3dd41db46419ece19044614abd958a2af455d9515158d02ee05d86769fb319dc33c809501bd3bae7ec93991dd609947f34fd99ff6426c7ec51b38ea21ca2812c2af2049444e27f86a4a0535ab488942879faa3d1c1438ff4a04b03cc132902385d21fc403a4f99a1e20ed2030cf9920523d44812806120453e3e8788f8f076146b622f922c9f1f060c7c7944c801f00f401d800ea34703c40fb51998ea60eda8cac68d247143f607290fca31b07a40f780e50751249649288e12685462ea6a872e9a3b344c1f08d1ca3130d946264c5998a2315c62c8623189d45fe5dc8bbd0c462eda8bcc363176501be0bb8169098e1c7c037517790e6211430c86db09bd196e32d89c2a2e314c42f54507a0f2448c0908506a2df024c04782a6a2d72fcc29a8bf8a2cf2f7c1b28ca4a2c752445f25161971614c45cb515b98122fcc81bc49f181d301681b8c050a66302264ec245193929ee2c5813914f545461ed81211705452e24f8ccea29304f409a89249def4fcc77b86d2a28f09145f548bb84ca22ea80ac2652029451660485eb17f12606a63947b04462cda2e9c5d31301450e07c917ea27f0d4491546238a6a188a80fc0fb203d064e24081929df703e477d4be781f22f9a352c0f10d4944e60f0819e9437170450d4f0d8e3e3c32224c58308913c2619c8f0886c30d8433b451f807e147a20dc7110835377623e8ddca25f0194afa4fb585663ed2409c4c71025447e07b967681830744060419383a2064a0fcc26303f143a615690e89df711fc8fb4be783a249f2540c68517cd257e77d85350a662a02360c6c112bd4466607836519a944161b3837117b12ad655a952c9b2349242e888fa8ec71d8c59d836717991d8e1b8876296e736445b994ee8a0f0f6c2834ee9a0f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54e439688a9222a05642e382ef1fd60ed47e4850306ee3d62177c6cf0cfe0bbc16a83af0da201cc8ab816d02e610c4136826f037e140c5a988c70baa2e344f98f72918f4fdc7ad93c70ce91b4621d85291dc10f363958105079a19a22e3c0b5020a0a742c28fa3079a16f63688300879b19fc1e6430185ee0c049c4887506521b944fd43cd876e0ddca6190a6853b0a7444a83cd142644021e6cf311456570c647429daa721cb4451887311b228bc51583e1240a34d49648a7e816b27bc082872b0cd2041405a85bd135228bc515853107c2481453e40b5879a056408285bd13e202d48c9873f248e1564a9c872d1152445414e88c70936125c369843b05aa01cc2e348c7a48e15642ef81e303ce07a41da83b705aa231c78f8c90918f01cc0b9826f1e7234d214ec29d142641a22e3d5390e5a22a488a826f1a6a2d4c47e85c68b830b4c1db45bda326491c39f85bd0b82231c43a83b72bde1b4a408d29f26cd0ffe08283ef8e5619a21e6c57f2325085604880950af505661ff83db020a20440ac95390b7e2c5c81e8895267a2e020acc811020a0f6c1ff83ef0b0a3e8c180892f042a101c01a83cd079205648c685dd141254821f7d53907de23624d4c9a9145e1ebc45183a322c20dc47db49a9aa72236639688a30f5e28ba1ffc1050e5619a41ed9539020a0ffc408903d112a241c30f90c1044a089c56048959e7a0dc48fe8b9c90230f6c4f79539020a28bca3987af90e6241c30f8d350b8f0dd486143ff87fe0f6c08285bfaa721cb44518873108a16fc48392a5297e30322dfd4e7224655e21ffc67f020a0ffc263892f07b6152c49185bf07de16149c48811210a1b8c2f982152622101c0ac9381078e171c293816911b116fe491854b098e28942c29389210a1b8c74882152622101c3d7938087ff15fc54843efaa7240f41f7853514550fbe281861f145d041632c810484a741f4513421b8b7e43b4322889482b3239c7b74105992a34ec08283fb21c626a2082c7a907fe0fbc637815f1932198c69d868f020a1bec737860711c2094c10d894902b131be3d48d3b192a198c64c83db292e31bc399415982b20d8c783425384a6096210ac137042934ee0af889699331a04ada8c94928f0d941b18bde86331a4c18c4543897e150c4a34c9582be503242cc85917e1323e29a8373153d320ea1a8d4098ff0d4478c4c7786a209c2492c40507e62492584c351027234648ab8184921f163c09e81c691a756ec7f441ad835a3cdc48795231a751dd62ee849b0da5057e3d483fb02bd092609c8ac482bf1dd430387a91cde1a04082815f0a5a09243318b092c1a10dc32c8c7726a23c0476c80bb11a609f4a8f4c7787fe39bc1f788e10c0e1beca4b934118e73c1c1b38b8096130924331815f0a5a181c3d48e6f0d02041432c843718e62c241b08f0111a52c2629686070df62c2463b833b06a252e48f4818298ef14b46384c738f5204143ba815f07fe39bc1f788e1086e14b430386fb26822c5c1a881831f0e3b8a638c3511de529ee0ae817e82bf181c3d48e6f0d02041432c83ff07de238453d82492896525c1b088d304e631c49b9815f15e131c653d86810f52181c33186590492525c1ff8e6f020a0fbc47086fb06c225243ba83db19261cb4637c8a3229221141b291d694f7041432c866314f64d443d486070d023b6407280bb262e49bc5594b098c0e1a0489f8d8094f72c2412449fb88a219d24b9c69312571b2c7874775a4261a0437d959904931ea4124896e884b0e5c5088973125509261a88105884a0414124868714f64084251d21106ca313a124c1050df61a0473787a90c0e0f6c92f8d4b18ee0d8433182490eea27ec29684a3190527ee399928522911dd663f8c950eea323a124d02113f60e8c451884518de127c1244c6f98de31c46398535224531de082909893f7326424f8c76820b27ec08286631c15475e941927c9c17382c370836523ad452645188452c4249a49154e0b95b62b3c24f8ad69a971094584c6fb0d024e224fdce0b2b3e10924d4c58f047645249d34105884a041486f8e0a8e1b26f44c38fda82af18fc5844105a4e6382c212866313f6567c93f868f0c0e1ea41b08e6f086e055c08283650a5a1bec78384a391a610a4265410586ca1c1c39788a10ffe35543d486071cde0c0c6348f07093e196446984f319ce26a467d8ed919ea041423d824528de1c3419185a7070e128c41241578a5a352c4698157026205f293fc7070e5a49cc21286631c16567c3d483db13f649fc942c3652507228c4229283093e32f48918cb8a507339c8918ccea4ff1c1c39688a3108a0f6c1b2927d99da448c66a5273a4e6382a93dc3651e0d3636408944b0b0a3634409890d04f60a8a939d49708493e4e1b28b5e9c1710943318eff13f60dc470583712bae127c7c9526f9db210cc21b951f1dd549a624f8f859f0a303a932cb3906ce2f2a930cb3f06ce2f4292fceff0849456e29692c093f71a0421286fb2b3227ec331923322b549061c0962ea447127c60449fb8d02109437d95990f52181c7378663244614b429a85311866305c32c8429186227ec61b93df0996234c1b08235846a2d024fdc6810df656644fd8bd2a447109426986630d021becacc87a907b61c1c39688a3108a448c9c48c292456487e24f8c22884b198c2125211a446) (ReplayFast.packedGroup 6 0x21744228701053a04144d489f124b2514429a92a506ca0f7c1f28aef23e2265c4ca8991044a1e4ca6883370bfe330c090812504ae1da413e87b91dd232f42c2938118c626f40cb81c093e30e8c45185bf127e270e24f91189353264c463829d020a269e57d89a706ca33024d3c49f2261267e83785b7224d264e4f788fc927f0e8c45185bf2bc1244e6e28e8304ce394247ec29d1226490c14e88fd06e60d9450b822529a2197453545518aa224ba47ec8fd053916fe43985be92270a740828f3b1166244c497c36506e6297a489c3a311ff228c2a8c87306e60d94a0f8a171fca0f842a848fd820a22ce1b2837314d10a7614e80b5020a30fc60188fd116630dc3118c1320fe41f40c38c2124ea30b420a849f189122ce47e829d020a300c61f88b318260f848ad89ec91fb0a7446cca5106d22f7242fc38110be47cc2ca88fe86034c8c334429d91b202d4180829d11fa093c5fc893f0d0a06941d188a310ba0eac5f98bcb140e2fd46c68bf7225a16641ad938291fb02d434288d9118e0c0414e92330746228c42287010cb623f424f8c0906a20f842f5825f22ee14b460b812114f523f61d188a310e6196c497884513261a4c7ed8913222e23f2489c68505463d9c4894993893e35bc5e98381177924be2fd82fb2445244e32d88fd893e3024618825f0c1a546c60b48d9816a0c044f7829c918f02d42b2c2f30d160edc1bb914c853b0a742b288bf879a3c3c44ac49f28511f2e5eb87af86d2292a2b2c5c70aca105414e83a311423554a1487af06d228e49208a448f5f0bcc3428bd10ee3530c8c84565853a159232dcc330c46303a2b2c3cd2836188ca14429d853a118637e8564853b0a741e683a311462114a0d825f18fe3b7214ec3cd0d0a0e8c451884510e61c04a0d83e10bd60bec12f89eb22ee17e476e80190e820a7404b81b727a60aa451c8a3b1496445c4c98f3e853b0e8c451883508c210f433a8693053a50d21e6ca3f06d22f2a180c0b5060204145fd83cd185e196c2e3c2f321990c060828bfb020a0f3461780b50602171c32dc49f1875171e5df83a3114235541798de9076e0ddc88593832c5e44342ca8c25133e30622b2c685256d0f364f78301820a505a05ac0b51a8108f61f08cb50bd502d611e80b5144a1554584423d816a0e8c451823d020a0c041b885c706e20e8c451887306ca089430f8b5d07c22d6a180c3a3114621cc38083cd06021594567865b15a115961d188a306ce21cc99e8bcd07c24992180c9ef06010f765fe83e118190f3618083a3114621cc3808b39167627bc32d43018746228c43990b1079a0dc41b98300879b0e8c45183dd10e60f321eec3a31146211459c8b3b04be31fc59e423d820a422408290c4835f0dc41b38bdc816b02d4512858f07b905661128b46816b056408280b52afe0e8c7eb88a30b8e0dc45678ad70c462b4205ac159020a02d4a7e81af2afa564c3119570835f2e8c5bf8623171502d60828159016a0eac38081af0aca06943b88371044640fc2fc87af17f22fcc32e8bff05ba55048908693047a546c5038bf48f5f0dc438083a3114621cc32d8c090cba40da3b8c1050746228c43987010ee2388c32dcae707c2140c30f45658746228c43987010aca28ac180920f15ce48120d7d0c5173a2dec24f865d174905660d7810502b255fc1d188a321623f5c2e3837115a22b3c8ad94e88b8f21cc55b8aaf157216fe1f0865a8aa31b6c4e141af835e171c2a892c10b7e0dc4a7f45bf8aa24b042df45c7835e0414a7e8fbb0f5e171c99e957d07c2564a3d7cb5716fe2e2c38386d187c24bd22e3c86911521cbc1b894188b7f441c51b41af82b204144f781ae8b7b0f8430f41af835e15961d188a310e628bc1b883cda67a0dd451583e1147d06be1d188a3108a21cc83b8a2b0ab20c041b99205035e097c2bf961916790c0669a8a290c3d06be1d188a310ba0dcc902922707c212d48bb81af0aca0a762ca9246816b2acc08280b529fa3eeca688d06816b02d437e829d060216f43e583cc8b7b02d42c78a24860302d408285bd0b1e28ba14ec0b5053a1bf408283010b7a0f741e6c3a3115221dc45187f9079a288c1b8822506e65234b338a30879b21cc1e68b451666227434a92ad171d16f60828a2f07bb41f409c8d190382455c95e89a686030e8c45188732a72163c2c08a2f0f5e0c041b883cda7ea5362180c301044a0dcca688a3086030f6c1d188ab10da22846aa88a910ee228c42e887316820cd45108b451666245c4898b391e5646442fd824507ba0afc34f8639081215541808533167a3e940b9843a860306ac954936f08190bbe0b984f0853b02d40acc8b3144902d605a9539020a056481e889505070a7428182830a6a44041b88ab8853b187c96490c11ac20e8c4518371066e13645c342838a06088c1128a9682b32acc6a081050e560564334426dab0a22ba0acc0b5020a0a741e682ef2a721cb4451887302b2152c141938306ee0ed40bc826c85072e341418d6b0a064b22177c67f0b0a3e8c180426d82b2152c05a8105053a0f3416a95390e5a22a488a81a5075605c452a85bd0b7e1754136826904de01041778abf171a22fc7e88f8885df17541228d3d27060c6c7c4426d8e5a22846aa88a9222a140c0258b53171a22fc840885b2ca209b418d8ed482b3041405a829d079a)) (q (ReplayFast.packedGroup 6 0x1ccc4f688a311560f6c42e886d106627048f28edd061206ac4e9c36917a127060a286912c96265e30688ff8d6e53ac20f8f67290520ce3488583089a037423b93370dc61b94052867b04f620ca36ec31511b1158e0a283150ac623622b2c55102890c2651d8a39148a292c52183091659128640a9168815702ac1fc8476862b051434183a311423554451885d11921b742b2831506e60da45e8942923223c3c34a8bd70c1a0c6425d84b5179e47e4a0d43158aca1b7446481450d060e8c4508d551146217438088ff132e46442cc874b1e1e22fc34a8381062a183418c84bb096a298c8fc84a0932f29141b28a6491ff2324a1445658aca289218cd1910632270236ec6dd028923266458144917f494c9274895949a30a46078c330a6a1b4679486d122591b7606e86e70dca153a368c1a72551153e1a492890d2657220a2c617028914ce2ce8a8c89432a14541924114c10f8e81f876d0e0e320218aca9f14b22a649208a6a828b0c540a2892e862b0f340a2c14506d6504c0a2d40d028a0dcc1f18145126208741b4831509421bf41198bdd0a660b3e8fb806d0d6e15ac16791e48a6753445eb44a19262087425090ff0e0e4bd41f0941a894308c4a0d431592620874250872f114621cc30f83e1062912863838bb287c70514498821d06e60e8c1b494d1114621cc30f83e107c6128444a8bd8894319745eb43e392620c564e9941a828b5034498821d062a05141f184a124a6534438383710e5e228c19b963d02420f6c8738fa50a66153c4cb91e520f62a9a2a7d0f3046514ce5518aa90cba22fa250c9d312610f8e529870711fe1cba18ac14514a228f451c87071262087418a86fd29a21cbc52588a310e6187c1ed89f3144a27dc2b591e4862b24c410e86d114810516498821d29a21c041d1903f11461b7443987f90c3e0f6c1f0814506ca0c54090941f0a9e29ac32e8a2114cd051610e83a3114621cc30f83e107c60f6c380903f0bfe17f436d94d1147223344648a4b148227cc52389f7148614cc452859d1f3638fc1c483870942051486449f7958e3e941068f7e93e70f8452089d388c208ca278c3fd09e126f6382917089bf0f8426f4997945a127c51949278c1a249a498c0b5281923f65698b3d27ea306a478c67f01c20b2c7ec48bf893e2ab243acc371826188c6014769a8de13d49d14749981a0f744f646b1abae08d20ccc01f033106f613281bc82931a040a4466b8dfa549a325c6132381154637e8d8a89ab12fc7a643ff9b3a35b2149c57f0bed086607c92d6842b0efc6ee419981aa06620f6c21503d906f623f89d28293039480c40b78e92052205ac0b526a202d410c80b507fe0e6c0de80b705264d1412bc68511e24ba448640cd8aa2070a05bc3ff016a095c0de80b7019a13522dcd21f17ed13563958fa70b7223ec08289f909aa479433445b9a896028439f93250aa3071c087960089ab22042e19486816f02d41ff81bd019a041412b872b0b0a02dc1788669268a173447d809124cd02de05a825707fe06f47d38293268a173447d80a1016d122637695aa87ff06f439580b5020a095c1db82f105aa0334342923314261a4c35b88d715e24e34642833d112647c41b2865b18750cf62e29230853b4b047e99256837b02d40de8219819a1adc1ff41bd8e5602d40828257019a06f44f78219160e19a210cc72b016a041412b80cd037a086414e83990cd20b3e306867d2a364f344ff429d816a01b4149c72b019a282210cc3b70eb249243ae8b212a3e1b8c2eb9357052656620dec105016a095c06685b91686354c47981bd06e22b945c0822506ca1db46658b5d16b61b548b841bd8cb623f41b392d117a5033605a9351016a095c066868b05e622b4a2583b7073624c2066c0b50d560a743638105016a095c7d486b10cfe48cc26a837707360e6419e82cf26360bdc1d788750c9603343ab84890dc604848f68741037a15445598c850432089411183de8aa33fbc7dc8f451f063f547f680f9010e01946354219990a354439688a3114221143ff8550819b19fc06684930431122633f86b10eae1b8c37584890cd6328c01092ff1ee915466a88d651ab631f44ab8cd089ab19fc35883b70eb246a437591bd1fce033214ec0b504ae41bc2c5867f255a1da4371839b1b9a0a7212bc0b526a226f445f9253016a28944cb89f713e622fc11287070e5e534481f88a3115217e43fc85512c7a1dcc1b2948d07b60dcc787812114d6439c35b825709aa479245fc99713ee22fa510c49f1e1d285e3498a13a8aa1d6232dc65b17fd27de51289f313ee284c39788a308c21542509c70724a527ee1b48a3893ef1cac05a899713f604144fb49fb816a28944fd89f29413041433449fba1da1184a9b872f11462114a0d8edd04be0f324fbc6b70cd127ce08288b39166505a4f8c39724f126f64b3923c93530da450a4997816a1aac7bd8a2492cf0dcc90a48fd96822ce43118b3a918f1cfc369476992ce46a21efcb33166a2d1459e8b3b061217ec2988f8a853b21d498d40b587be1da414e88fd016a231c1278993ac2e0d9467d862319b123f63b483df053a02d423088c711020d946648aff19b20894118853100321b62463c3df053a1e4e1b9836514e11da61ef829d020a27da1efc0b511fa093c05a86851326231c47e83a3115621b445487731146) (q (ReplayFast.packedGroup 6 0x17a42198e9087bf1a0c036433382b6051403683b707be028c2c8868320ca091cb06833305f90f7e0a2806d0e56056c1da8617047a0edc16a85912782070c090813107ba1a2459090a300de0a7c39988a90ee640d450b86ca87bb091c3ad81e3214615cc23a426d90be24ea0adc14500da056c0568591038609b40f0910b109e26c214fcb17289e3012136c14500da16440ad80ad047a21240e1810f0122185c14f852d066a09b41d882f105d6204c0d190a30306078c9fb842b141909b642480ad0b22070c08780910d2205a413682f105d61d0440986e70dc6428c0f18524853f02b44248281034a2bb414f82cb1e0a22647a842cb8866283214fc691015a0a042c881a502ee1d0414dcdc51132378a136c9b1059209f47bf4249888a039a0e2c3b902ee244a014ce191b8a39440148e3a82b701b4341814520ca248c0368249047a05140ad829b05960a0c87e81c5053d056e136892300da08f434181450a5a0cd420f872309c21a4c1ee815b0a46165464143dd8d721aec4c3888901460a0c851813127810cd693d8c04859709b4491806d0c2e08cc1248683047a05142c8829b089a0d240ea8f170d261ae47b3828305fa261c14f81e318c61654a1a957f076226d40b98eea8507113434180a3275d09b611e86172a721cbc4518873050608f412495390e5e22a443b806d0756185c14d83490d2641841ed826d06e20d945b182ca859f1a0c2ed9109150d0b2e5b08b67123a2d344908b6b094a2d9214fc683089a0d240ca898710110a6e0a285910e66228c422885d066a1ccc451885d108a05142c8829b06ce0a7a14dcbd305362f720cac591089a06542bd429f96822d2c59d88a7167d0a6e5e688a717a109b64f58f6c84930514036823d0e561a0c832826d038a0edca7c89dd210a185c1198591255a1b8c82283ab034a0ed414d81c903c6079c3a381c1136a175409081730492149c204865d053e0dc45d883a306ca228c89a8336853f440487f8c9d218109b60a2806d0c2e08f41198591255a09b47498e310596391a136c26d028a01b4341906513ba421447883a903c2164487e9221047a4ab437190450c2e26d42928c73059d09b603681450d06419411e89dd210a185c1198591255a411436381a5076a0a6c0e4829f283a140c7298e2904da3dda14fd289028a164430b82cf053e1ccc451884510ba0cd61b8836516be2d845b588a716b90b3e1198e3b1ca23ad4165c5e70a050a7e39988a310e65064944861704661b8c0a28591136a05c40c3865d128a0cd447e83df1f8249d4a7b8e5285371a0c83289dd06522a1c46d42499ca2399471d8dc5007e57da11ecc8b00d907160f483a905960b4c96d406d828a185c05a857727e201b437e858f24660a7c14d824880db185c05a821d10be0f8c357806d038a0d9463486170aee02d410e885f07c61abc03681c5016a08741b294d10c2e316478386d90e0e13cc00c92f5059e0f8466941c58a5a3014a6890c128a618fc22a867c80db1abc1f18617016a4fc410e8577028a1ccc451887300da0cdc1b2812125920714661870d059e1adc2af91c91e6507163568733114601b41b288450d5e08f48a5869a80db0f8c39988a310e602d410e86af0c2e15dc0a283dd25921a147b3827d052e1d2411b82cf00da478c79380590e7a09e40e243dd8c3e4b2434294eb07b90f8e05a821d028a1b74296865b07c61b540a2903f20fa322236ac6d50e5e228c19b91512c790f8e32d86dd10660d94634865b016a0874356883306ca0f8c36a872f114616fc4e18cce87c750bc1f148338dba14b496081448cb71b7429680b5043a0514a0c872f114621cc30f83db2a1a02d410e86ad28321cbc45188730c3e1b7429681452582196c8b583e124451b7605a821d0e66228c439861f0dba0f6c9fc81448edb1a140e382970cf619dc24a83d48dbb1abc05a821d0c2e15dc39988a30dba1db436d85f929a20cdc09083651142355442e93f1028a20cc65f868513260c64386485f806a516a386c685264232f4661858518c64e04747870c90671b7435686af0e66228c422823d13861ccc4518845047a24fc6ac46dd816a087439988a310e6051430f83db27f21ab435780b5043a1db436d85f90c2e15dc39988a310e61a1430f94d1283222846aa885d075605140d2887522fe196c8a283dd0632127c5f98bf7140e2fd439184c7083e217c5e546af93de051234dc61706ca47c2252c3a311423554380869b29021a54a3f81dd112612941c390ae8d5b185c35690f30aed1ab60a286170d5a02d42bb93f105e610541db960120fd1ab630b81450dba0bcc05a83b706ee1ab47bd86931ade264c43a46ada7e22464179858b07ae3ec437386e524b6241435680351fb609f405086af07a6267c22a46dd8c2e15de11980b48acb1a0c5788a868ac72f4c29a8bcc8893429c8db88b4862b04441884145828a50320ccc595139102ae30686830b0602ac22684490056075413e803703323ef44c341ab8f2623620a2c565144a06ac0a28707117d05164648315028a1a4439788a3108a158c1b9942924a60d94a0f85350606299483c84b52cce226c53585f911fe47922b1c8a310e620cc1ed861f044a259a18ac3150f250c263488583089a037437386e50aee47ac1a481e31f7a0ca20d5ca250dba158c4648145285222fca0d85350e0e) (ReplayFast.packedGroup 6 0x74407f8ff700d2120407480791fea3cb4877840d09ea10cc802407980ae400c7df80ff1fee03f403c807b052e4f3a03dceef1dc601ec7ea407983a201a424080e90ef61e043c280790f8621044cf84ac87ab3efc0e880ff1fee01a424080e907aa1e143bf88411e5a407c2ba43d59f7e074407f8ff700d21204074864f203e40243388ff51e5a19b487783d48cdb3efc07e8eef001238b21eac0ff1fee407c804848101d2129c22b866d095a1b1c7df81d101fa3bbc06980cf1cb6103444584f309fe18ac7c6867119ca3fd43a18ec5103216bc2af83d508aa1bdc019872102c9193e7df80fd1dde03a432789f28187401c4fb89f92006030c7a3864f81fe193a061d00713ee27e480180c31dde0404327cff705660ab42bad0090ce23fd2061c9f92006030c24080e91cb63efc6f5877b0f021e1443087c31082129c256845708be14a47ff855f0b5a16bc279869d1e5e109c804864f200a15d448181a91f5927e624089f9107220bc2148ebd1ffd27e607484a708b227524fbd007090227247a380fd01fe3bbc7fb89f713ca400c21487e31ffd27de7778fbf01d227ca4f2c0e9094e115c4f249f380c620ec41b877f0182000c03b49e58a5203a472d84ad203e1b1c80486450cda3cbc7e78ce493bb109c80249c993923efa4eac4291ffd27260439007090227544e480c093ab03a43bd8837094e117c7ff842b1f2e3bba4e4c06301063bba4e1cf711383261c80149b58362431cb2249b182de3e324cfc2db03ed264e2149000930f06940d48fad021e4ef24c0d4051f5925e68c78ffc92bf15cc0d149499e6a4932384c8370f7a03cc2f481f705be502a141c44d02910656341844d0506065483290450cea19ecade801a831711340c54619898e1c222b1c2410c31133634282a9234a029c2b1440387b624d20ead0610c0e075413e929308061332362cfe30d8924fe2c88ea6923b583477a480f9a0a0d94621463381e2473a08fc57313fd005e37886f3023d001e2468633101e4df400b80072cbe103a487c08b240d0c9e827832691ff1efc3da87c10f56042c0e9818f09e623f62af85d491e740b4479902b2a062d22479cb2f20562e9a478c8c3251614a493b48db8df65442329c43d0ca523460f488d09193087405a4271919209c21c1d4810d2a35bc1c19516919349e41ac48bf845e08b401b400f801e01da405c95f15150836106880a917303c403e48b5855e09849d2488988be12a63c888410f16206c87783bd071612a41f4862b0d8e5922443c10d22a624ea2e8c5d128f62fa41108b70910b2e1458c8c0a90eb08cc05a88968edb163c953958b170613146be435f86be00a43b68d6b1af120fe25990fa90131a0c41f4149a3ce052497b406f87ee1ea430386630cb21a3440491e701a601bc23880552759213e346943c832b065403848498fc656449e54833852208ca409c45f20960e2a18cc8a3114221746aa83188fc711f422c88b08f3f022c994448b8f4e208427f848b29f64ed219dc33b20a11db66b589e48ed3038406782fe8e932b8c575472381ca4592386c49b232d1c2620f815d11091b76943912505491b562c184e11eb91aee2a9908a8d5f175c3ab4629a41605ea299c5990a65182e11784030f51160e347860b045a18a2270c6f11c5621aa229cdcf082e04ea227c7090fc50fe62a392c107f102ee30380ba8343160c22681a084e708241394421841213821f5c68508a60fac0f643f99e7631fa1f8d0391ad10d16ab18360814b02940814159868a056456143458446089c56d4163872a058c1a24385889e0fb4ab3438387060e144ea40a987f202a423b43d98c1a108422583f107b11ab62cb8c288d47293c5ed837314dd1a6e34d8b4906ce2f6a34dc3710f3d1a26765870a8cfb30d4a0a8c108cb71a0c944844d07d518fe0d391288bb705749b98397213e571c13b964723a1174630b89808af75974013456384fa07b2291c093011e0a921b0c6850b1e04e49fc88f313420ff4378886b0eda0d82290c0a7121d1386ae893130da512961948f7a888b21fc45c876885971bd44a441978596221c2ac82ca81bf1bc406f81970e8d0fae8dc867487bf32c46b942cb828a558c1ef814506661cac0148359015a0a0422b82cb15da3d449168f0487bf00a41a4c34907bb14d4a4c949d0ac50d26a2394430ac50cce014889683db16149a981ec853f112c1f586132a9d091e263854e847b10b432a41c5a0f230520adc5912782070c098960080df1a0c22386a280db41f40a2402980da00a4ab1814480530514036815b005216443489065208e02b442481c3021e0f74b0083490eaa4a22014c15b028a01b42c883df0e82091c1dc861704660ccc491839b073208f40e28029053e25e405193c1026201bc851429f8ba24d7478681a3277d00a60a2806d047a056c19983990736248c30b8233048e16441ef8741038a41940d28c73257a00a49e080a30aca25e2014c3b902ee00a20e2c3b90b2206940e09067111226d4ab2812100520a7c2e98f0d277d00a61dc81730756071401443e38cd2107421d42478c2e08cc0ad833312460e6c1cc823d028a01b42c883af07be1d0482282471c62391c28183e301a6028c83381011bb6424423a84331b76069448d810f243a58ac85185730a423e3a1f1c591048e1d041d7839912f20bf491784930d46)))) (q (q (ReplayFast.packedGroup 6 0x3e32022c0fd1e8e01e437786f50196396c02280431faa3dc40888d66817f01cc05f8433030506460d8869c822f26347d640bf80e6018c7df800300f203a40678f09022e05947fe830d050a3dc40c2803d084e01dc800877b08fe064407f80bf1fee400c046911e850b01e400180cf022e05941868f091ffa3efc065805b02d64d9447090052006023423e8285034a0fb470e4285839e47847bb87090f823fdc33680ff1e8d07c62af8338823b01e437786f501a2396c14082850239000e03c84f300063ffc1448eef2c4e1dec3c0878510421e9c3e188411d764004285851b200a3e340f881d31ffa3eb40ec811b05263efa19cd3cb20050a4e2f494090fc60694a0290028513000c7ff84f301d203f41448f471f7e4004285851b200a3e342f481cd136a3dc402782930f161e343d588570f86074c29b86a11f5a134c0d2942a852747740d281a925623eb2144c0031ffe03f47a3804708be13cc75d8823105e1e2428b4003800611fc4c9411da01a3fd2001c003200a10d4777811d1f7d000e041800309e601e40678eef1f7e17a41448f8d0672045c28d923f2002016c87287c30f9214dc269829303963eb49ba92d48527471c7bb42899f7e17a407481cd121607c67df81cd09e601e40748e05111e074c18b80051f5a4b641d580c480073efc7fe81f11dde0404001968a83e3073c0018f47010e13cc07480630076047480285e9018a38b43bd87810f4e21bc3e1837d0f3650240a78fad034a49347c6400381d203f407f8eef1fee3efc1d681cf023a401486d80c500061c2208ec50b05124002062c5e91f2901e607480790c9e40142508eef03e23d1c07f8ff71f7e17a408e8341052603147168ffd0f020eb40e78fb28683396c241847f08fa402480090030a2614649ac40c5823a07c47a380c51ffe015c327900509423bbc7df85e901fe3fdc03c80e91cb60a4c71696290f0a1b1c36488412012129c8ef8457079618f2149c11d09e603147ff8fbf09423bbc03c80cb1cb600f401f8f711faa0e9c80086a51f1a147428a8886823b03147ff864f200a128477781f11e8e3efc2f480ff1fee018c03c80e9019e032c72d83a7200211fc08e900905661b2480f83432c5220dc7c68003007a00fc88f886f23623dc47ea8ffd039604341a08fad22a624ec2b88142823b0e9c800847f03e23d1c327900509423bbc7df80ff1fee01e408e8e2d1172000c38482931ff91c2603181cf223e1c2208ec1f11e8e193c8028fbf0bd203fc7fb807901d21e043e18293023a3ff2149c0d30eaa184414981ee874f2754062c64f200a128477781f11e8e3efc2f480ff1fee01e404c96270f021e143e18841203e1f8c8049003079e279406291a307560eb47fe8755074e4f6432292248f7711f480141f183e23efa3dcce5b0e8107c62508eef0076193c80280790bd238b43be87810f0a1e243e188410f363eb43dc8fff0f76115c22d81f08f7703a406793ab0136129c7b8847d13811ee62508eef0c9e401401d8e2d0f0a21043be87890bd201e4067845f23ba1f8c9d589c28d3b261c7b844a18c9e401403c80e9019e03f47a38fbf0bd21a747ff845f0f7206940d881a91ee23eb44c384132006157c23e84a127951ee607e8f470d3a3ffc22f864f200a3efc2f480e923ba1e343c887c31082129c0628f768d3b1a7421590008d3b03f47a380871f7e04047fb864f200a01e4074869d1ffe218c22b845b20060f247f9811f0abe3eb40d481cb0f7224440c78f710216204a3dcc47f00d217a43dd87b90f6621043cc87bd1cee0b6c0fa486388fe3efc07e8f470c9e401403c8efb107620e4877882f0f124eac7b8851700121034418c4f91027059c7c6451781fa3d1c7df93ab1ee203a4067809b0a2e06940d4855f0f6f104c7d6469d9f7e03f47a3845f1df620ec877881b126e23d47c681671ee1193e21c8079085a400408c8fbf03233d1c777803b08fe03a433682890f161edc3e08831107606d47ff8191094e1e6c22b845b0aeb3eb40f8d00b2005064607485e119c6157c28b845b200615cc7d681a9039607c41b181908a2f03a406793ab0136273c4e141b5836a4872144c4f30a1a1a947c6411980f210b404c80c388663ffa04ccfbf01fe3fdc07e8eef200211fc03480e9008227d403b862b0ef61e143bf88151082026436386c92012477c7fe81cf2cea3af41448ff48133208475d84f31f7e03fc7fb847f00d203a475c84ad2006178413c8fad0112072c08c8f2d0ae901e603c90070bce3efa03cd0070186400403c8f471f7e021c034848101d2074404c80c121ea20dc33684a71dde117c1eac4371ffd02661ea848101323bbc0808ff7055a3fd4327883b107243bc417867120060f0422d891f0a2e10fc27f8fad0abe068c7c6464f81d2129c22d82898ce2400a04cc3d5090203a401d866d0f1620ec253845b200619c47fa8289036a02621eac48101d240241ea8ff702023bbc327900308b6204c253464fa0120f547fb81011dde3efc034864f0d3a22bc409c66d10751a761ea8ff71f7e07440808eef090203a406986990d3a204c7ff866d1076218c25385af08ae157c9bb466d8efe37aa327ceef1f7e021c060877b1bd50f56043806905661b2410c8fbe80f3030c800900707aa400c07e8eef200e01ec03c8ffe80f71f8c41c882f1d7901e680183c11f7e) (q (ReplayFast.packedGroup 6 0x5ac80280bf1ffe06340008eee831b03140d280bf1ffe10ac800826d1f7d03160628fbe8003264c07a81db0002122c9f240c582d602fc7ff80c5086e060a062c1d101f212040b590050bc602fc7ff800302ce3bbc031814f115e129c36384571f3a3d1c043803b1bd603143bd83ab03ee03020a7c1d101f220ec41e89f30efe1f0c6f5807d204e468c7a382d71faa43e47fb40bf82d6401405f90070bc612047df814f1f1a059c77796270b3e1e140d28841043222c20a7c1d101f212042f184f7031a064c2d6855f029e3eb40858fc5223a1ec40d288410432129a0a7c10f036a08640ce84a703c220ec8978ffd0f560e1c0a741b5834a06e40f88f46831b03e440c8865107a1f1425381b50d4102fe7df83db02d640140888e5b0bd206347c681e702ce3bbc21d962720b6125c28d877b0f02157c2ee881523da1f0c424904d017e400c4eb8fad079e3cbc2b7879b0c923d1c02988e0831b05ac802818d04320a2477782db10763bec14942db82d640141448eef21de24dc149c431200106360e6816b200a17a408881a51eee1f043df90ef0f561ed43c4893723ba40047a3849703723eb408588ff03a6434c0c6900f209a13cc2af85d703d23ff41da837910050a260a0816b037701cc0c1416b82d610b480041b5834a086205fc49704f2078c80180bf0bad05ae219816b1f1a3efc0ba8eef0d4a13fc803847f01f2152c0018fff0082589c1de89f50ef61df43bf87a7036a3d1c1448fad037206ec13c80af235e0f42144c6a509fa14040e6806301f2022408590d30eca0c2c301889b230220047e5831e850b3d0475d426d81f2179c24587bd0d410866001845708be085e1e88f4683ef0aac16d82ff1fed06460b38eee82231554802811103223ffc9578217200210ec41881f6842f10c477796270f0a21040fa87e320063cbc294864508ae402424188b083ef15540c88fff200a134c10b900108623bbcb1381f70f01085e0c88fff0aaa40142698ebb03ee209a0c8c555200a134c00183f509c60fb421b84291dde40040c88f4713420f420c8cdeb0f021e143e18841042e13d48038fbf0bd21e6c77d8fad08b6047c8014111897e26842aa8111200247e4279900509a6000c1e88f4703223ffc21b8eef042f43940fbc7c90a6e07d62f48fbe83233aec023845f0af504468fc84d3000610c42148eef1ffe4abc48080412c4e14a41e8877d200625f43e383bf07cd032e996826c813303bc88d809a80f3117c39b404588b6129a001c0cb1e8e03f4777806301fe3fdc00190071f7e07442f38045090201e407480cf02223fd404c82971dc622e43bd87810f0a1f0c42092d503ee22bc7d682db1f8d044603181d10bce120404582ad1d8a3cb410c87c30efe07dc16f88b8813301e406880988197000c8038fbf03a2179c24080e90196129c41e87c303e604447b88fbf008a033c0d281a90f6d032e22f80cb1ffd044600190071f7e179c24080e9008606c40f88fff019655dc04d40cb808a034c22b845b26ee400a04cc21704fd01162af804501323eb40658f4703523efa065c00300f2157c04c862d1f5a01140d28fbf034e3dc4088912a813301140d28079019e34a2022cfbf008a3d1c0019007090201e407485e703a206447fe80cb1f1a07c47ff80990006401c27f84f713ba40020f8c45f2aee47720c8c003200e07442f380451e8e03a40f98003200e07442f38087090203a43de87c510c221042d784a70e8a116c80490030ce20adc4e4886f02a301a480040458006401c240807901d203f407f8eef1fee3efc03185e7008a032c7fe83b1075a0ac45f387bd02a2491c4e640cb83a23c2427980998b5a21943e281f2808b000c8038fbf0bce03f477780e91f1a1a843e087bd0efe122cb1389d52001000e03c80e900063efc14280451ffe020c777962700821dec3be87810f661e243e181f11f5a02648ee965103e63d1c2f080ff19c63fdc2af83ad031e3ff408580ca813301147ff80831dde589c3c288410f021f0c03c80031f7e0a1407481911e8e03fc7fb809919c6178480f81f720120eb43088ffc813306447a38fbf03e23eb40d38f7100f20444022809920d644aa0f8c0451ffe020c77796270ef6205404c8079019e046c0ce940503e106460228fff01063bbcb13877b102a02647df8079019e06a40c88fad2006046c0ce80bf8abe4f2a04cc0451ffe01e40018fbf050a03a40d280991f5a02fc08080fd1fee3d1c992804708be4774848878d0f221f0c42089b920120c9c7fe83b1075a0ac44e381f5116e17a423f9005023b10bc80040bf81323eb40d280451ffe01e40018fbf050a03a47779627008248743bd87812ca23d1c3d987c301fe07cc7fb85e1075a338c7fe855f1e12063c0858f8c813306940228fff00f2000c7df82850dde1bd407480d11cb602fc77780632c4e48743bf8f4701fe026405080a31fee40349b18ff5200611f479640bf834a01147ff807900063efc14280e9020203f47fb8f4708be47743c687910f8621044dc9009064e25e2022c0bf1dde011421a9004808b02fc77780fd1e8e01e47df80cf008a06940d48d291f59011605f8eef01fa3d1c03c80031f7e0a147bb87c51082047402283c707924004801845b1df504767df807900060a142f480bf1dde03f47a381011fee04749224285839e07347fe80cb9e12) (ReplayFast.packedGroup 6 0x7cc3e288410f82215c3d187bd012a10f40008f710006472c457800b001a030c05f80c081df00547a381a5087a01e492884670f9a1a443dc40799dde03d403c40eb855601348ab8037050209ec0fd8fdb1fea09d4acd80ea817b17940008f7107760f241e78fff2002136427a80bc802b00047b881b7002903b60008f71013306c400a4079a00a400c04a80011ee23bbc01e80630006178c24080772c521dec3c0878510421e9c41687c9108226142538f8d08ae030c04c8fff09b2256c29b900109e614a4797855f254e18ac32280792012039c1558f0b0b5200244ed886e8187218441084810bc6400c24884952002402427a90970c621a54b2d85390d321cbc2d583c31f8e41c204cd0050bc63bbc24080011ee200f403b87851082129c22b93770abe3bbc80280011ee200f403b877b10c220842f184812c5210a480084f52cb610442d685ab078a0774227407980023dc40ef81171f7d00560008f71002a041c7c681091f5a025c4a44015802a02640008f71008601e4777816b1bd6226422b877d050242e409784d30186189c76740c38502025c00180ed2b2a0a1a03cc437002b3ffc8ee878b0f46487477780011ee2010c0619005002a135c03c812d023a47743c5881b21de1e1c22f808700d20ef475d838b07d21d84387821f060e43ea03cc0011ee2041c4d84015a3ba1e2c3d180ef008601e400a812e818747743c587a301de13648e5801500f1026607780011ee2010c061900501323ffc26c91dd00f21e2c00a82108133026406190051f7e17a408881b48133030c80286c700023dc4021900108fe026422d900307923efc23f80011ee2010c04c845b2006115c07785e91cee20f43e181f30f3607447d6811f200d030e061811d0d8e00047b8804308fe043c7ff845f0131043e21a80c39dde487406140ed9dde3f547fb8ee322d903ae16382d31fee3ff4062c0f7231d02be4ad954b2395013e27a84ff13624012023c0011ee2079c0f18f8d1f7e3eb40d386a0801315640044027811a11f422c904880130004218818480030004023819100123ffc0138f8d021a086480981671dde03ac0574027818a3bbc027810f1f5a009c80080091ffe396c0ba962709061dec80487a70ca213cc0e940c5804e0a4a027c141008e00040628eef009e3cec09f40c5832206ea057d12b1e8d01160208e2c804f00240c89005008e00042f0804509a6161c2748113004e3e3427c8fa110a620843d3848b123e074c80389812005009e00080450012064495784d31ffe011c2f0800328fa3efc7d681671dde010407880770efa1e043e387c3004e1e6c22b8216808b011c0228f47015e03147c640af81da000c02380451e8e02bc34880010b12064480280091ffe13e423782851f5a043ca02924681db000c02383d11e8e01160c8900500123ffc02380010bc211fc10c80ef02ea129c777883b02ce43bc49b8f8c80130644000818d085240040049003240217d2004c047000606347f08f47000215fc0c890050bc212141e080451dde059c7c684f91f7e10340e680ed0012209c23981a920ae1f0c7d6964d24c6104c1be81e11ff901162428047000606347f08f471bd61e144208044831b06442fb8000808b00042f080f50326011425340eb9bd61e1442087810f8603ac02380010bc2129c240847d200e400ca02818d1f59064e023800307a200042f080f5013506462ac800082eb011c00085e10432589c8aa88b0808f00042f081a5008e3d1c0dc8fbf1f5a072c0c88fff01f207cc3e0877f2c4e3bbc0c981752009064e8ad80008323011c7a38fbf03723eb40e58089034a00042f080f903e61f043e2877f1082064c800806908fe473c0c88eef1172409c04d84ad05b23f5414c8ff68323064c800847f1f7e00042f081a501f205d40c890048327064c0dac42b1ddd064e0238f471f7e06e47d681cb000217840d280f903e61f043bf80031cb6409c7ea914f2b31026e22b84650f76129a023c001034a17840238fff01363bbc7df811181d637ac0888781200e1f0c85d409b9f7e00040238fff013605d480281a50bc210ac800847f0323204c004c1cd0d4213e400487bc808f011c04dc0ed1f7d011e023900502ea069490e8eee808f026c7c6804703223eb400085e11bd61e043e1818d8f363efa023c09b1f1a04340d281df1f7e011c22e900302ce3bbc2cf91ef200d011e023816b0321026e0008047034a178422f809b0f1a1f0c3508fbe82d737ac075921a8297301433e40c5821a44aa05fc2ab01cd00060b5900503ea0002022c45b1e8d000605f8fff086e0002004c8210f4e103400a814a80033efc07c8001200e02fc7ff816b1dde03140048f471bd604440c1878503ce21044c3900308fa0112004c0f900060f4422b8465200611f4253883b10721dfc4178e2d00121102062ceef1f7e03e40009007017e3ffc0b59005034a04447a381b91f5a072c7bb87c30f02409c7ea80c50305044607c803b1bd61df43c087890f86026c972879b08ae15d2062c10d034a3bbc0009007017e3ffc0b590050222000c72d81b9229e3eb40e58f770f821efc3e287c30efe1ed44208e2d000a063c2af888320b640048728efb0c4e13cc22b8e7304660cec14c8e6c800302fc7ff816b200a03140d280011f1a059c7778fbf031a13d44c9418d92061f0c87289928003))) (q (ReplayFast.packedGroup 6 0x2ffc29a8bed015231241b68b4701620f6c7c284c70cb61b9406e40b1811e303c29a85e10162418444a40a997da023c607862317fe3104a6288a310ba211429a87771f0a0f6c1b680b3168d026e054808f181e14d461d86230e662ffc45188450c1a02f41ed8f85098e133c04d40bd811e303c29a8c3b0e66228c42e88450c462ffc44b80b394ee02c603480ad08ee30a2054c08f181e14d461d80290c461ccc5ff80a907b6023c60786832736183462480af20c230a2057c4b5063102a60478c0f0a6a27b461d409b8a9e312204cc6fd0e3e19acadd93510621023e787808f18761a04919408f8b1e023c37e80990c2e02d48e682328133023c4b2836116e9023eab18f0e8027547c009407b8152037c1234069896a141a02fc703231618da027c02d0126007404a82390d0a19ea026c3570001011e34291be808b23b47bd401f95a6088c59e40178b12162c498401385fa23ec914400d8d1e0a9a005c1bf0b2500266c891ba800703540f18017006d00067df800b0bce03e40049003090e00047b88003200200347ff8049077e116403d84a71dde20ec217881b118a4012006c993000703b47a3800b0bce03e40e880092006000c1e0800d1ffe10cc80284f52cb6209c87787c3107601347bb400d8012400c1e0800b0bce03e4243845900f6129c777883b001a43bcb2d400d809e002e004900308fa004c804800d1ffa073c00f9005200e0024801808d00023dc4001800b1dde00f40788e2d00be1e0415b87c3003617a4023400b802640240068ffd003e401c000800301f2002c04782b70132006a005c01f200a002480180011ee2019400580691f1a40042158fff09b2011204cc1e702fd023e80380132012126c0068ffd039e007c8028009200602340008f71000621bc3de80ed1e8e023c04c81a71f5a078c07382c71fee0eb48d34099839e0024801808d22b9004e00980ed1e8d017e031805e802700347fe82bf039e0024801808d00023dc40098eef00c600f4078805fa15a38b2009c0131ffe00347fe82bf003e4014215900100d2073c0049003011a000c07c85e9205e473c420804d834a026c7ce4013803e4014004900300023dc426c801300ca002c7c6804588b2002480183bf00023dc402483e7102e207440a87a5087e04bc2af81a5034e51f47d64013803e40140068ffd01f20024801808d039e0afc0228eef077e00047b884d9009243d43ca926d0f46206c87b87bd07ce115c22e8f47009a49448ab81a5050203148e58ff700264bfc2578ff4808b018c07890ad0089003600f9005200e002480180011ee2000c07680f90bd23d1c047887920120034777803d00f638b4b148fff0ef61e1436480570fbe21047fb809b01664bfc14c82811fea3f540ff84ae801b03b47a3801f200a03e48038009200600047b8800d200210dc7ff8459017a116447a400d8006023c43c900903d20024801849701ce0b147fb86c9042a003200fc4331ffe0024801842d20020f04242845908723bbc02f9626802b3b042ea400980023dc47df800901323d1a004c0c31f7e00547ff80011ee2000c07c800901c611ec2488493092a400480380af201207442f381f3034a069c92880b11f5a3bbc00f962713ea053c0ce877b115e157c43086950b5d00267df80151ffe00240008f71017e0304279850b0a1a40047c6847f23ea4164b2240c1817e3efc00480011ee20304800852926c6157c2178fad131a3bba060c0bf0012396c0608eef22ae03ac2f691cc81d703047779157050249440d2804d08fe01a405f8fbf01f200047b882791f5a07040448109039616142eb81e91ffa432c7fa867125fe40247fb82bf0d92410a060c47f002a3ffc1de8069017e16547df80f900023dc4024843d2c4e27d43bd88210f663aec38780c10bc209e47d680890212072c0d387a1031e46d43b0903109760c14301906c818300547ff96270f021f0c23f8069017e3efc07c809500023dc4001804701ce0aac0608fad0ae6047c2ef803315e24722060c0890396069c31940bf9f7e03e40008f71200e07442f391a1015f00547ff80090f821dfcb138eef023a00547ff87c10efe589c77790ef200e013c75d407988fe4ed427f87b1105647d200ac433001301e40578009001b10ac7ff4009818202bc00a8f4700f2013405f9007001a3eb480280011ee2000c05884651ec63ffc2f184d901de14dc29d84f30e560024075880a81df00047b8810910aa42e48e580eb834e3efa057c0151e8e01e402680bf200e40140008f710006400427a80af0162115c2328fff1d76597447a40af817e401c802900100f200047b8800d1f5a04240d280af07a901e605f9007087a01e205fc0bf002a3d1c061c46908ce1ee205fc0011ee2124c0068fad002a3d1c05f8023009a1154777855f131a3efa05fc0bf1ffe00547a38003016203060d28fbf00023dc4802800d1f5a04240e5856c817f00547a380031cb64c4490091cc801b0034803857303c602fc0d2819e817f401400a8f47001a401c249857326f23ffc0008f7109b2012405f8f8d1f7e17a48a140bf801a257c80340bd903620ec77d400d802a3d1c802843d00023dc42f1807901de3efc0e880bd01f207cc3e087bd0f8a1eac42b8841130a3e340ef8115001a3ffc23288af017e12440a880c2817f025400180eb01cd003607c85e303a2) (q (ReplayFast.packedGroup 6 0x41ca11ac6610e71089e43c83b6844749ec0a5421f86e22e0210cc2211721085e26284c3117e0702108c36506d632a20ffc597153507de30389830176339448e41f581a6036435e800883e318fc76b41df86b6159a0e0c401020906ee383953a818b073c06241b78e0e47520dac0670f3d06c61fd86d4834f130c1c2419f915a0c22086c10d2051010e01e8042833b32145504195811e311a017c6b9005d064e4e884d4831b00fc3b388b483030d94026417586d634ca0afcd97192d051e026810f86ca047a026c10f186a527c0268c33028e057c0148192828f043c61a949f009a30cc331814682bf1ac4a4f804d0b8e30ca0a3c181185d043e0268667186501360268c310cbe051a026c15f117a527c358804d185e05d4adc818d06a61f8435d854d186e578c60b946f021e168c69f9428831b057c4028bbd15ae047c0c6818f86ee255a0c6c04d185e527c8888175a93e30d40c28028809b057c45e949f02ea30d402683530fc230dc34a92cb25f501360ba8c3515ae527c5de8641009905d60af88a92989057ea4f911502ea30d40c28bbd005230bc0a38c31023e06340af821d15ae0914a62826911420b543ff93ff12ad06360ba8185293e30d4014818d185d051e61a8185177a4ce44508d55293e00a461786fb0d62051c61b871d0d6e15ac478818d91b650a20a3c11f293e00a461786b1177a3cfc77686930b2a3f6ca1488db028e057c478822f03d9061661a86c7293e047c0c28c31273630dc32c8c2f031a0da40c78a46830b527c315818482eb05d40ca8665185d06565fc86b110d21a140ca82fb2bc648cca1241958bf6197c61841858e0606120a7c0ef029d01a6422885d00d1064e32b8c2e809b09140264181830200a20c8c369023d061639788a11aaa30cc6188191186e50cc34a818483234dcc3498397023e1c0ca4a89f1136630ca0c0cc31023e508ca68872b03020f6c0c68a0d0c2e140a0c7c235074622846aa88a310ba211439589550c1a064c611818f0a42064460b95190d264c7c7ed8ecc83231bf425f83d9124d063e39595e300d214b40a58aed18e106361d58c35129e254c5fc818d18664d4461b83a3114621743588191023e0a041b4818f148e30c483e8193032a308a0c6cbf90cfe197408f8c3106d2060452383e10319064661a819118622324a684191986a305c382872f114235545fc91712bc64e6c358811f186e06446118fc1097659bc3a54195908a578ca7483e12c4a052c0bfc12106a205fa0c9cc350746228c0c895e32852062c5fc94e90a5a18640a541918d0a25420c7c5fb29a20e0c024869504c2017a0c6d2332bc506064f58c3482d7181c3408023080a38ac7e187a925ee474c0b1c0e508a904be94f86de823704b408d411f823e046e08d8cf8823f047c5e9812d02d633ca096c12f023f2f4c08b866719f219743318cf515ee570c6794117823e2f4c08b9429025a163c1a889a102720fc40e0412d99ee2f4caf1812d06a2058c0948a670faa33ec0c0818d0d2a33d4314860d0e4a1a4c0bf8cdb09661f5467d83a3114221340a08f351f563e6c20485a319ce1d142248655016a43747c3418d8e0235bc0c2c377131652e20c0c52d14f63c1a0b1c35102c605fe0ae8628825b0d44090812d02c7578c66d8f070e2d04b60908bd302c602cc679812d0db1058e393812117a626ac10e80590db233cc30386811ed2196413993dd02c64d442a5815d212606045799559061a0fac470416b82d62bda0bac4d12851047e67c8bd30e360dac08f8cac82d71cac0b5865919e905ae67c8117005233cc67c8c57048a4ce405988a91142190410e91150ffe0004134953f221e0d6208dc11b02a3198408f414f920e21cc44888711aaa1a54a19946f27422784365412f97a600a408b412d844a2bda08fc55d255504762c68ea682372f4c08bc36b1959012634a95168087010c0248ec2822b4a3c082411388ae24c2088c49725cd043e1f085fb120e212c439844481df2274962890681db3d9c85582a281d7426c36940dfa14a44ec9f540dba02a3c0a061cb5315922ac41138ae88183537c5988ba9044230fa05fc8f31c8d02f66f780191ca1026e6d58db32ad23712047ccb301361a0437d80bf0136023c46d8f0e811f023c868809b020a087456d87331152228488a87ff0cb2310405e8bd926a22f0c1228957221e09a205ec0bd1ff102feacc8f0e817b312404d86fb017a220478740bd8136181c34080b11852023c6078c3321a202bc84340b39e4a0412058c0b10b0a3c3a058cee7013502a62ca81ec813732cc04d8c1d011e303c1d580a9186602cc0d280b10d5a12f2059cc3b013630740478c0f0a624e744518845015230cc96394b317fe065c18b88ab10da228442687050966258c526812306a202cc624859d2a2a2294a1f840b0a0a0afc24681d901b502ce0478c3b013630746078531273a228c42294b317fe1f540cb40b1811e303c04d8c1d0a6230ec9ce88a3108a52cc0ca8bfe8153026c60e808f181e14c461d939d11462114a598c8b17fd026e61d809b186632cc1fc80288137026c0548c3b011e303c3118bff032e3104a6288ab10da228c42e884517b20d9c5a380b126a23122058c08f181e14d405883db1f0a131c3a384490316068408d8377251902a661d8c41298a22ac43688a310ba21140478c0f0c46) (ReplayFast.packedGroup 6 0xd9412c430992420dc449941d5a9561a3c42e8089011a48cca4b808b06ca266c0dbd2711345022e044808d03a90216451885d05da091c044808d010a00a4045828112520bd4a5583092466525c1b281d4822b238c1b9895881170c341b882470052228c4ac892d11de181c3f4885d0fd6091c044808d036e022c349821d0cea041408a844d03ab250c938894a810b02141b8836712650216176830d2956228c0ea8685010a48cc1b2824710ba0224046899b24e2268c2c28311025a127c29a830f13290c461b2808d0112217493889a3048e2204b1886e70dca27142a785bf1329021645181d510ba0214044808d049e250c938894b0622220437385b706ba24348664311811a022442e894324e2252c2c28247009a127c29a893d061f4a94056844d07b6492a186c92106ca245a0eac2f5061a24cc0ea825986ce245a0eac1d526a225c20eac8a31142355442e8247010a02240468259009a127c2b3893d03aa252a12cc9330df6220412c430d91460bd41b287eb11ee0c34490822101150c36340836506120dcc46a43098df624fcacc89950603127c08f428f86ca2712045c08701160a3a123c24727fa24e417dc36312650bd64d7836512b10bb64c783651271091e0a8824684fb4e2412cc3691199091e4b48365137d08de45680d682eb131426084c3022e148401b406d82ea08dc03681970052459c01489bd17c108de11b814480db00a40368efd02eb05140ba8237832e0ccc871836082eb0d8c1b58197009a09f45e5406d805208dc0ba806d06d65124311804c82eb051483e823702ea00a41238d370c463482123c029289208dc014817507c227ac3118c671a6604b46ab841f04624e0c8f9852d0b2a51da11bc02902ea065c03d8617046e345c6898b6d18c202646878535210e22846aa8ca506f63bb4b1785951a22440c68a932b160108de0cb836b04b106be2c284cd1f6207b20bac197005206bc11b8099048e01340ba836b1a3905d64f58174848f08dc04c824704fb09f41b282ed0c4600a465342ed86d609f601486232889091e0148197048e09ee5ef825986c62f2a123c029032e090e1b2836b194908de014819700f608dc01481af0486065c0a2807b16f22e7c4f583db07c22404af1424396e6051401489eb0c460f6c4808b6e846f53c459c41af932e1a1444b407b994201ec05a82810c2e08ca03dc07b0502289203dd563046e06bc1408b77035e01ec1ba8371009a0a041b69535140e2dba0d7c07b06ea0a041d581af06e21ac41b38763140e2f3a03dc281144a01ec14083710d621d8c311926480f70a040d7837107461ac445183670ec6248c29a885d254a0f6c341807b13122f420d7c1af046f32840f2d3510051069e1a885da81b30e4c4f140d78126025406b80d91ead04ce83e853d13a24a446c2805304860fcc0998e6f0d1e22fc8318036826b045c11b4053809e41f409a401d803a014a09ed141055104d653c814513d1026625f813520d63e944e888eb20fa14fc8fc804f022e026432e86630cce24644a08543082e069c09e824705da0bd49f988cb07fe0d6411b81e5000224c463687e702bd091e09a8fa523f241ac08b80990cc624644a085432a9e105c3f6873f13a241f4123867123560bec77a4247a3f204d483581170132231c3f6413d826a3e948fc906b022e026433189191282150caa787ed0e7e0bcc7368671118d045e01a813c813304d47d284bf11d61fb408b805312821cfc83589d120fa14fc8fc8543082e069c12c86590f5202640fb827b0522091c0b48d8f076d096609a853f1f4a12fc08b823504b205a4180425990be0962029c02d1cde014a12cc1350fda42747d281330e7e12fc475907d23f2013c37e87a922de347c13e85430622183c3344135a0fa04d4a06413d8d0a185409e413587f614fc11a83ed097e23ac83e91f9133216040c98134841f024c0b041938d0a08dc107813d84fa058208bd07d2819032ea79823680b7045c02640538e7e08dc8b7404f80a6032c187830d009e025401b83cf1b9d013e02786fd00b6139c8e6405b8d0a032c379867b0126014c186830f2a9e00da029c04f0d0a016c029813d0b1a11e209ec04f027a064c2a081b3846a50320c9c04f00b204f409a404f9b9e10a4065804f00460074186854282c319dc790867a809f032c186830f0d0a013c8b780371f4a0f1c6e7413592621a8a027c0cb0de604d4737804e826b3e94065830d061e249411b40cb81964d0c30386150d0a1c9c25f86fd1f4a0c241fe823722de06ca065c727268604d430986070c2a1a1425f86fd019645bc09d4135a686181c30a8ac70d0a1c9c0b08309026a09643938397032504d609a940c84b30d3c91b8258861700fc28843098a960584393842913bd045e1b28116860f414422942fd8a96474217dc0a101fa164c29f843a85b70174028843a83eb0bdc8fd400983ea1c7c48a80090d7e174a15fcdf70e810ade444809c855708247ef41ff89e62a3c2ce81fe85270dcc532423586ae08d2144c2fb0db6137a143c0671f5d0a16ad18bd684330d9466f401f8432007c60c4219844a086213ac3030e221ffc43394cf064618e425881410e9909b612283030e2217ec1128fe510e221ec3ff88670fba0c7c19186371c4e09a40ec82bf0d2e0b8400842618702106a123c68f01764be41dc423986e6))))) (q (q (q (ReplayFast.packedGroup 6 0x234ab981af096a448c938804302120e0c44d86370c6a080c1de8396873301143318071016632dc4618b21067b1d441db42fb808a236c0828071053b32dc0e2d0a51f8506be7af8f13038901160d79351005201141cd829d168626747b081e30dc61d6a14ec04507364e3414e80710aee49e48f282ec808b4d4401480451685070e0e19355038d03360048af10aca1aba022c045035e1cac17d83b724f22434a2a807faa3a1d6a022c29d26a200a40d782fb00fe034c06680ad008a064e4d3804d011e127c5fd40cd835e01c40668591067a06fc05a885f00b2064a19ec1af00e203342c8960102b74fc405a407f835e243447d80a1020606bc1dc807102b605cc03f80b51656071a14ec1af00e241bc14e833d2462170c48688dd076d0a760d7906f00e215dc1e1829d07324d5c91880a31f990a7639581af0aee0f0c14e858b20de0edc4b08a128787162c837839b076e2584590429d878641bc91885c30eaa039c051829c835f4d440d743c3858e170213fc90d05e2171448a4071a6a209fc0148071116506be01488b280e301c42e785cd04fe4d4401481af16860bec48641af80e209fc9a880290b0a17341db83b90ffa23ec5a18e8f014205cc081407187860f24067807104fe0f0c1e383c90aee033c9978685121a028409e81ae87930f1c99788fb122a1d743768b5915e10f1e2288489103d0f0e846802904fe22ca1dfd56b011d09fe05996310df609fc9c4862720c2198c1df83c3009a485c04743c386ca29b452f9631093e509a1dfc6632c62189c8308373009a023c24f8369073b0dcc5e5427f8d1a189408241a184fe00c40d041ff83fe2a3c2998a9486930dcc7e04345810214aa19cd4990099039639080e4863f10dc3d4430780be2f3c5698957177509de1b98a708433086449f87ca843331040d3c49f17f9017e10c8c1a80931a543a185fb062e069c02f9481009253446b788a9116a21dc3e893a308fe03ec19c4253a28e2ed2062c1cf056203143e1831e81cb0e747c894b681c3038407283990d6a554a10dd0bd04a108461a888968383168ca8c8653206102060e0872f0e0a02040d3870318364e6c5f141c1834e0204397870503824e6c10841c181021cbc38187050431069e040872f0e0a0e8c6108733074602040d38d4f0e5e1c141b989ef1529069e39783a30e0a02044fe8c2106e22e5c1b983451529020604081a71f02013c1d1907d2141069e0d389d90101069e0d38081009e12fc37e87330a5a1cbc38186ff0746283c5d6807b1b3e07041838da4834f086c399852d034d086e040804f04a50206399821b01020d2210dc3bf043609da1dfc0810e5e1c0c1ef422f845e50e40824277877e02060ae835107f21ccc296872f0e061bfc1d181a71ac2107c991948b13be131c264827715e63d3c12a9053010231c21dfc3a328810ec637d88d2810b02149044287810a0a1a1d3c0852a790e5e0429542872702143194385810a420a1c1c0850c01096e042825a86fb021428f437b810a447a1bcc08513590dd60428fca86df02148ed4361810a3ed21aec085205d0d6e0428ef886af02149834353810a4eea1a0c0850ed50ce604293028667021441240c9810a0322193c0850ec90c7e042879886230214437430f810a1fba186c08521c1091e1238e9083df126c3aa81ee85f74cb47aa42ed82a219a2136c54b121a1c34a6441e5873649e20c7c1e5052633c40f2818f0cce57ea0c7c29304da198c0c7428f851e49820c7d35100522c9c6469339184a22843ff83711732197493c8d89031e33a2149cc2904fb0d94676426da926523a0f2ccf105da09b40f2827d05f60dac65541e584fa0a4c1b281e519d10a4e149827d05f6047c1b9830994ca24fc24f8cbc852709f41498365134a33a4212802885273bfc1b2829284db33c41368cef05f70d9413e42ed99e209f4147c3711f2509f6136828f17ca0bb45fb849f009a27bc13e42ed851e30aca348a4505da0bec39986730a6a30548fc8c0685f730acab18c0729c6228c4398691015a24fc9408c250db6158a176c28f1916527a147cc2b05da0a3c9a888db00523092176cbf705da0bd624f804c85db27bc147c9d3148909b613694a302a22f9213ec36f148909b61b5815104fa2c1468d855d0cca413432f8d2d06aa34bc1128c6506061c4441f826c84fb154c11a948f0aa608d4a49425990221152123c0191bed07ae3f8807c803b0e6c8e6868505e2007447d8af1130619e43758ffa83ab213c33441b786ca2be20a7c373101504567b58194811b2e4c1b88c1a811702140a740898e522bc48d981ea810f168434f9434810b02141b582fb010b091c04280890e0e24b41b28974810b091c04283a3010e022c4b84087848e021404382ec8117091c04283a3051d021e9cd8086811302143978246810f53144ae408585da228c04281d506120224043841504b1021e17a94ad048e00a42d9867f106a52ac9c486e70dca021c0458365138a153c4ca408b848e25c42a7893c810f023404392a28113228c04586fd11462174044808d0cfe48cc08a85b305ea404413e89a3138a159c08d4115848e00a408a408b90ba0224046808b061a0d940db430d90ba266c1b2808a8613091c39589bb06ca06520eac1d5114509f64518365009a1fa442e8089011a25c42b3827d129507560ea82598612) (q (ReplayFast.packedGroup 6 0x152c8e88429082e55ecb03800d140623cc72782151c9500b605c802d0a960112016c2c30dc61b9c9e18101005a097417c815d213e0c8406c4045858602e4022825c80c338243d68dee808b08447794037826e04c416180b91ea6069439e86fb0dc61be437e873b0dce0a04467896b0e46210cace8255006e01140bb81690bee0b9414d84190876191c030814b11ce1d6444c80151ba650740958a5680c31bec6d88db3025657e418e40459b7622646ed401d80b22b12006c00b001a198c022400d808a003449f8003003a0ce4659849f00850116006801d000651241ee8044808f3b9402381810259011e77294490c46010a022d4491dca08c44f683db141a010e121827a803b27bc005400d8006225a005c003281900265ca8371174214bc5c44003808a39bc00180431d4e491c2e185c50bda24348cc80451cde000c02184250c0e40ec34786fb00e2002c13f825925160edc3aa85f48007011402186fb26a2000c004865911ae10e42188607001a04bc26588be801300240228043023a0414116806126a219641fd88d709c2155490c86090039002600180450012087418f4009808e0024001807326a20114021866300e20eac39988a311521fe4422911506ca047c066948d06e6037c06a830919d9037e08f80450cc63b6c67088db093e32ea06ac6d7240649d2066cc5d18a631445708c550e0a1b5c93a84bb0b2e3e6c0d7826f039603dc084849d05b20d02023c0450cc600249a895370e6222ac43688a310ba2114026808f00e2127c02380cd14762f3c5e68bd103e206ba066c071008a0134331808f093e011c1d5942106d23b6c6438a44808f011403883ab034a236c5fa8bf32a5e12f2004c06126a20114021852d0c0e39bc006822d00120cd400ec6fb042e0fec37b831509d900260228e6f0006020c004400d81660112001c0450086198c37d8003001a0bc402382c1003902de65c836517e5011e0228043001a0184038810511b602dc001839b0d1e45bc4868111087614b43a1818f023a1ccc4518845019a04840238146819b0114021800300c24d44006839b0d1e45bc486811100e2041446d80b7087614b439988a10ffe18141d780cd0e86063c1bb8629028203542ca80df060e12ec7cd40df8376494a06ac04500861a3c331800d00c2041446d80b700060e6c8b7890d022210ec296873311521dcc16a89730ead03360018061001a010c1cd80450d1e45bc4868111016e152c21d40b7808a0fdc082400d808a010c753868f001a0414154846b0f51003602180450d1e148c001839b00c23a9c038800d0c0e02dc2c980a5019902de022860726a2010c347852300c21bec038811d001609648f3829712fd011e7949420801b011402188db00061a3c291806100e2181c00588fb014225fa005c6bd0c9641540234003876e01843ad807f008a010c753807101aa175c00683b503c605dc00184e507ee041414c800a80070114021806100e20ed40bb875b00fe175c0f38583016e041411d860b0c12000a05bc0450086198c296873311521dcc0308071076a05dc3ad807f0bae078c16a87590d261a3c05b81bf1255035602182f105d601843ac807f008a198c9c686590d89003602180610eb21d6c03f9351008a3a9c34786fb00e2175c06a81e702fa037c7be84e7021a041446d846b076219bc006410d8df61884add88be81bf0184038804500861d6c03f85d703ce05f406a858300860bc40309351008a198c37d8607016608bcadd82c1006e20448f34061808a010c33186fb0dda1bac38f871d01be05ec17882c103aa0184296801d040a0ed421d80898a5a1cac0b984ed04450186021935102f601c43a180450cc61c7437581d5031e037c34780b70e3e1bb4753808900c2068c08681bf09da05ac2c94061808a010c38e817b05e2198c37580df05820754044871f00c20ebc39988a9222a1dcc101843b040b3cbc8f342038dd61c7406f82c105aa0874039826f0dc2080c3a7898284070b543ae86930d9501869a8804500861c740bd86630dd6037c34780b703aa022438f8281076a3e643a9843100c1022602280430cc61cac38e86eb0aaa01c43a1818f02f60bc406f82c126a2235c38f86fb130600748f386930e9e0ed421e873302e2228c454808910ba21dc0c3856924e21b6c25d8c79162a53d402f416b82d611c20eac0450cc61bac38e862701bd07161d790f082f70edc0bd80430dd61d444c1417b808a010c375871d0e3e1bfc9a8868f00e21d0c19e8675087a063c0bd818704f21d741bb913921be051c397833f1146228442e87ff24e259e4183417b808a1c7c02186630dd61c7406f868f0c4e0cf433a8f2f052e05ec1dc8f65037d05ee0388743008a1c7c02186eb0d1e063c19e867502d710f40a3833f1db5037e39581d50209010e022804311b62892021c043008a1bec038810501be1a0430391d3040a204429490510dee3f0c4ff820d273e1d7a06fc17b057201c402180450df6041406f833b0ebe071206fc04514220414038816b01bd05ee0388045053a0412046cf3502f5010e51280451dfe0bec0228e6f0d021c8438e871f0dfe1bac37d861700e21d0c05990a524d608748e98cb7087a3cbc7e188c308ae111c34986bf073205943a09195067a119c23187e52d0205f4769852d0e5a063c45188a9108a217443b94292066) (ReplayFast.packedGroup 6 0xa1c1ae877b10560e2c20791591b7d027e2198dc51c76399474e8eab00c603d415d847f06ba0c44415880c8113197400982d50df61be437e852d02563f7401b8403087501fe00783af02da10dc21c817300fe021670c8e3b1cca3a747558e01063603e415d847f074d01fe00986f90dfa1b9c0a58089036d002600783af06a204c400986e50dc61ba4373800902da10c421c968102e6195403f849509363b2469380bf1c7a399c74f8eb51c360aec1a14009801e0d4432e801305aa1bec37286e30dfa002404f86550d2602140068c8900521cb4451884501aa24340979517077d035601486fd001a1b9437186550c561bec37486e708f6125424d8ec9017e0e7c71e8dc71d5a063c6af80f113ea448a042c6e50dc6002404f86550d261bf400783af06a2197400982d50df61be40428da1193635dc6ae8d930966035403f849b1b46167439a88510636399a06ac6f90df630f448694ec813f003c1d783510dc61914216841d0eb224340664085801e0ebc1a880130df61b9437186e90df21b9c32a808511e60bc448686c308f6125424d8ec9017e38f47338dc71d3e073c1be40858dca1b8c32a8693001204c400783af0cba0b54042809f126a0f6c21d8fd30d721be4486891b1e85027e34986fd001e0ebc09880130e7a1be439d8d9b1afe06546d38d630d120f6c6a18373087611bc5558fd3092a246a042c6e30df201fc486869a8013197400982d50df61b9437186f90dfa14b40958fdd0012195421d869307b624d401bcd51193d002637c80130dfa052c007841d121a0354004400f8e7a464c00782c30df21cf437d86fd0e76037c9ed866905fe225c4b5864701d20a5401b80851086027c023810c806f1be437d86690e76225c161896b052a095414093db0026087409582a7006e04242198155026e376a0aac31721ae0cc40bb8df91c6636f43d68e10826f36ec8d68e8a82133a740358e90806f0a0410e86f906ee00dc0848a78822738ec75b81cf06e903de39e873b08ae03da084c73d0e76044c49880f788f210cc6f1922d1b8900de39e8037038d037e05c8896810b38a47238db31ba63954198832d00c637ac7048e490efe07341ba400f801e1bf4006810c801f04c400986fb0df203dc14080b927b619a417f896b0c5603a46e58ed101be02140078db1246a36d46e38db703a20c5c0338481056a075a007c6fb27e21be40078e931cce39d46f2835904020ad46f583170435003e00794110bce10cc6e891ad1c69003e24086fd009a578c00788071ba1003e03181d1001e0e4c44c8dd5056a375a007c6fd034a04a49ee8df11be6003c0da877a81bf04c407b80b905fe372c0098ed112d64f6c14080df1c5236cc7298dd30bce064444c40df826203dc05c82ff1b9625ac9ed80df0026577409b810881ef04c406f80130df608cc07b82f9226e04046e5813781d20c5c37186e90df21bf4aee83472bce0d3c0aa81691e6a026c0cd80bd035a202a098c6e50e765832095c6fb0df21bf40a58a93025608946a88d7680c31bec37c823311e600b46d98e2902ee05c4030412d8e7a1b9c1da81e903c23a4c2bc80be821b1be45f740d58dfa1be410f814a81871bec37c81111d1102fe37d86f906bd004e06a8012817b38ec7328e9d1ca203c4a91402f8df64cb44868232805b1bec37c8233017d004e096802d0dca108c0178b212a3e004c84a9681058e546a009c6fb005e08cc009810d005a13cc37c86fd0dce152c03988f3018615dc0148701074622144508d55083e532464585950a06420475f85352ca60e1c1c484831d5613ec6e24073817a391a017c02d005e13cc37383b30a9601ca017c02f084604b437d86f90e7604c42a58137222e0a541f185f3015a1a8a098c10d084600b43738ff1121900be01686e71fe2043409880b508462434017802c826304340148013025a00b416a86fb0dca42a4a8d86931ade04c45df838117a904c601486fb06ca545c67e4013821a108c009802d05d60bc40ab813100521bec50041578dc6055a09bc10d005a1b9437186e71fe209b2098c6f9189502f627986e70766152c0b480bc8027043409686fb0df208cc09788f31c8e0ebca7286fb04661be44798e2916420434211873d0dc6172400980ff1ba6070c8e18a3503523882097c6fb0dfa003401494fc825b1974016411d8e7a1bec37e8503110a0474794912d2552229c680411d8df6539a088cc6d00da316a086c10d01aa03dc05c873b005a1b9437382c512d60a54a8d91c521b1043601686e324aa1be406a83591d121cf437d8c6d18b645cc03641098df20d6474480f701721c8c39d88cf01be1b94b06968112d61d2491a829504c6000207bc0df0df20d6437d86fd0466391c47985d101860034a9580c106fe3a2206fcd870ed1035601686e7083e0bf2016c6fb0df200b433440858df620ca016c02d09e61b8c37384390862149c039c16702da091a038c785108222ba022c2bd039e0212016c6fb017201c41198045005a1cf437c854b232601cc4798e411ca235240af4073817200a403940cd8df608cc7488e511cca371475b80f509060ebc0618263018200fc15e837907123a72039c6fb168501c6022802d01721bec37c823306b248d40008e4704c62ad2022c02d01721b1c39e86fb0dd21be437e86e721264ea41198351058a4b8489b80e90d9e))) (q (ReplayFast.packedGroup 6 0x496c02e804b1b7237648d68e7c8097012c009820b24b6017437d8233050244f4007806104ca37548d68e5e80c3004c89e80fb0416496c02e80390df608cc1408a890df236a46df809d08be1e4425488411b8226e43228dc88097004c89e820b24b6017401c86fb04660a04544800f0df21b8402580fb00c236a46df86c9013a117c6e484a90c8a3702030c62b0d92018472f8ea9037a191475040618c56084c3bd877d10421e241c5809d1bce19146ef404b800e36e46ec8e7d153a084a009c007008a39140078e5903fa36e401f80f50df200bc3708a890c561bf40098281247607e4115877b0efa2084867876f04964dfc1149665216a0c0c3228b1d1cfe0c941c5888b0e2612cc1e290b6808b003c01786e1151218ac003873b008a012c6da86c92cc637243eb80130c8a20ac154805b9b823e7c1c5834c80972a24007802f0dc2011431580070e7603d402586c91cd2004c32282a91cc248ec3bd882122be0e2c7318aa51cbd012e544800f005e1b84022803f0c561d9cb3140458c56003c6d98e41037a1b2472686451ca900be01780451b660994720404584ce08fa017c0071b7239141318e5880272a2431586fb0df2003c00386e1002636e47228e5901ea07e491d88f30e0e1dec44990cf26fd004e31586c9002636cc7208e55037a1914726401381f61bec37c86fd11e600340608d6f286a0ac424081dd06ae36d401f836e801f1bec37c8669005e1bec37c864d001e08cc0098db30c8e372436481950dc205641108ba480271934007802f0026191c37c86fb046618ac21980450d92395475b8267007e23cc0258eaf0a620c92025c6fd1a8e2b42022c6e104ce3944039802d8e7a1be437e91931fb9004e37d864d001e225c1d58233005e191c00480f50c5600b47578ea91caa0e2c8c38012805b1be415986c9032a1b841338e4d1c960e2c41487f306e20b9a007c281005e18ac00386e50df21cec00786471b921b240ca804b005a0114154404b8d920acc6e080fb1b7e0e2c41487f306d60b9a007c02f0df6018c02586471d5e1b2437082671d1a393401682ab2266003c7508ddf1d32385422f81d906c1012e3238281005e18ac37d804b00b63aa4020838b104620ac3c48785013a004c6f382ab1ca9016e23f80f5005e18ac02d89f51d15016e00386f90e76016c1ac80ed076d016e23f832d0662016c4fa8e1280b711fc06f86c9056611fc92e825a8097001c39d802d05520a8c552804b1caa3acc01f8013230e457a025cf6705661b2437082671c9e391c8c2806b066239240ec8e08805f001c3158db90c9a39fc323802f1bb2405c372873b0b6a39f4022caa50ce900be00380f5005e391437d86f90e76025c154889711e602d422b828d245900be00386fb0df200b442182ab046639f401c8dd905020ada016c05d1085004e1338188801300246df804b1b65003e00386fb0e7608241988f671cda08ca004c041007e392a003c42300261cf437d86f90dfa003c003800926a20d441da8e3122ea0ddc3148121008a00b401780b52326211a017c35108ae322c017842d087210cc07c8e8d1b762424745402d8012003c1a88007076a4d448ba8629008a391c1ca8e3100261cf439d802d016a322c017812b00f6051c21c84330bce03dc2378e93092638e2016c009001e0d447188007076a4d448ba8e0f039a0e5418b86fb005a02e4176862b0c8e193474a8e8d208213fc12b8e92808b01644214009800e1b9439d8f67279219da003c05b0012003c39e86fb05da02e43679193046601fc216804506a2001a022c00f0012016c39e86fb05da464c03f842d017208cc3678045000f36ec0008e8d1d2a391c1318006808b004c00486f9033a003c02d873d0df60bb48c9807f085a10cc29680b904660bdc36781310dc61cec1d7817102ee1d64769806100521cb405a88a31156115c422885d10da0114060811d0492318c51240458d8e36cc7208e291c92395407a804480c31bec11986f911e601847208e490636382203fc6fb05da02e411986cf00261b8c37c86fd005e07143ac80cd025600dc7208e29005217a40af405b8012003c009873d0df610e48c982ed017208cc017805b0df6003c00482ed017208cc367873d232610e421880130dc61be41d7816d02e601fc3ac838d018204ac479885b1c75016e37d86fd005a3a440148d50805f0d44748812b1c8d002600780130e7a1b9437186e900120ed40178101086210e432a91930d8207bc02d834b1d223a34749816709ea091a02dc013076a07bc37286e30dd21b9c0968e930ac23b2405f402f801218ac00780130e7a1bec39d805b019e034c07480ff05e200bc0448f99086611e42bb802c81130c5c0008dbb03f2391a02dc013001204c46e5800f076a19743158089244211ec20e809f1f3238c474885e900b5027e2198e311b763a2c74680f913e902261da86e50dc6060c216823d03de38c46dd8e8d1c1e444c74940098e7a464c00783af06a2004c37d86f90dfa002421884290c8a10b4044814b006e0d940148af8811337147528e9d00c603d4b13877f0225002600481c9001e0ebc31586e50dc61954349807f0112027c21d8fd302e203546d88e351c6e03d423640d59da603546e08dfd1c2a398474c831b0f59035607c847f01be035472f89f51b69037e6de89f51d2d035623f80f90576) (q (ReplayFast.packedGroup 6 0x3c36380071bea3c746f84033800a00cc030c00f000e1cec36986930022165437d86f90d5619c415188f300b750d40604033800a01742798019001e10a401980110e7a37bc70481d31c424d8c0f18573028655ea002c05d09e610a4019806101ea016c41d877f000a01da030c00f0cba1cec37293170cf5016e00780f50d8e1bec02d8233050200140328061001e1b1c0038eb91d01019600786c7000e0192002c007000a010473e8e5f1d46384c23e82af06a638d2025c00f0d8e001c02580659cfa22ec72f404b81ea003c363804b00c322ec75c8e6280b703d4004802f00b6012c032802f00ea1e0c3f9877b219e1e9c00786c71c2e393c73181d3031a43a485f90251c4a0c5c7388e9b07564ae202dc007001200bc00786c71cfa397c15788bb06da016a02ec007001e10a4216865d01ea1cec36986fb0df21bf402e84ab1e5e217c004802f00ea1e1442080612b4a2a4a032c0f5005e01d43c28841001e1b1c75c4061801e1b1c7528eb91d6100ce008800f000e1bec37c86fd0e76079c28d86d3085a0174255885f006600bc0b283171b9607bc54980bc80b703cc811401f800e39741328e7a8023007c008800f0d8e016c0308e1b1c3210cc70996270f0a21044578e0680c3016c00786c700c210cc0b88e8b1d2638c4038962680c3016c07a800f00221b1c7488eb5090205a4a088e01095a4554585405b803e00446d6878f1b89012e00786c7000e36e40a68e80803f050437186e7128a003c003873b0da6007c10e804b00b61be460f405b8df63374a6886a900bd012e003800f0e761b4c37d801f10be01741198281233e004434986c70df21bf40258dc71d0a3ab473382af08fe09940de87f500c218bc02d884b1639018637d86fd001a1c1439688a310e650d458f87d31661012e03281db09fe012a02ec49923b1012e00786c7000e39fc6e08e61007a12041578265061d007e008800f000e1cec36986930df61be437e801f009600bc323931709560a8c02e88f3001a03043bc84ff1cfe099c6e0405d9ca613fc726404b800e1cec36986930df21bf4025805b00ba2c7440785fb10962c4437c804b101e001c37d873b0da61cf40308eb51ca610cc47991af0ce20a8a030c70f0dfa1be458e84b315ba001c39d86d30d2613fc8c1830515f90176003873b0da61a4c025805b0dfa0034649872d115221dc02e8b1b163e17ec3bc84ff0c69017600386fd001a012c649873b0da61a4c02d917100ba24c492380070dfa0034649872d1146211439d86d30d261cf437c807b157a417c15183db0ce246ba02ec6fd001a001c39d86d30d261be4923807b157a0b2458795151625016e37d86f90dfa2cbc56c800d16620dcca8a8a1d13de2ca2025c0070e761aa4369401f801e001c39d86d30d521be400880070df61bf400f8b23164a2b4c58a800d19260dcc2f58a19161a0dc41648aba803f001c007806500221cec369802f262e12ac151802d0866007c6d98e531c8a390c7268e4b01ea076c2408f2d21de3aea00fc6fb003d00b600389128023003c003873b0da61cf437186f90dfa1b9c29685ef005a0504292865d152604ac0258e471ca6391401781db09ee3bdc98b832d0956054c24080fb00223932025c52d0dc61b9c01681410a4a1bf439e85ef0df2003c003865d02961bec39d86d30466217cb58843b05b64ccc32180ad029d00f6003803c805b001c016803d81ea03ec6dc402d8e7a14b42f7803d1b8e00b46d6804b107a1f0c02d806100ba36aa030c01909b213d46df84291b81017600390b2807b0174007803d0bc6012c41d883d0efe1f0cb1390271bd62c2c030806b1bda05a4703406b83a2468a030c6fb0dfa3a2c7238ddb12de08cc42f80ad266500f670d865d0e7a14b42f780611d26001c74286c70e7605a41a88e031dee00f48128e6680c314b437486f90dfa3a4c1ac832f06624ea4a08880280bb001c37c83ab00ba3a1470d8e9306b20cbc71e83ad1d3d01761d5873d0a5a17bc2f1836b293d016e37e85e32bc6527c6d68dbb02d236c46d581d102523dda025c5e30902003c36384ac808b2234707402d9b8a1bf46e3966b0bc6578a009c5310031003e0078007151218ac009802d008a36e47358e5901ea59a48754045805a004c544800f008a012c07a873b000e1bec1198e6d03f60084152885f27e218ac03e877b219e598402e404b80261cec00386fb008a08cc73681fb054a00b43708a890c56003c6da86c92cc237243eb86451056016a016c013151218ac00780070df61cec0178233054a012c0308db51b7636dc033806b00e63704322841f085a37246e286c9005901ce1ed80fb081211fc1c5843b21de05c47968dad039a36c2035c6fb10be1bf46df965508662a949998dc11b8a370c22b8f9f21de20ec77d8db080c31cec00386fb046639b40fd8021054a217c9f880f504ca017672b82ad050218ac02e8e5f233a589a02ec6fb0dfa10a455293331cc2398c056915f027e20ac02e8df08097004c39d80070df6003c01782331cda0084152885f27e22a2431586fd1b7239ac72c80f5009639f46a68aa526663a04056915f027e20ac6fa805d8f0a2c2a025c62b000e0104025846d1cfd012e37d93f10c56001c322841f1d0e120c03b877b219e06d49b081c9062e059470681cd1c5d004e00386fb002608cc105913d0502) (ReplayFast.packedGroup 6 0x1c39d86d30022005475b80071d060acc70c80050df61b9437186f90e7610c421b8eab1d4a1b2407d81950cd21b843158655070a41740ec8e510212088411282a317490046002800f02da05e40b98013086210dc6938011003638647528eb5020e01e2008c00f000a05e40b9816d002610c469386e70dc6251439e85f100221be4a0e95f31ae1004e002800f0e76004c37d823300a2496c0b98007027a05b407e932d20ba1b8c3748879069e0082009c00f000a05e400284310026007c00c8121001e001439e816d1c3e0e3200fc011002623a4090800f000a001c37d86f90e76394421884371d563a9447982a9054603f40b682cd1c7638640e6810700f23ad443c80850c8e35d2009c00f0026006e0028179003d004e00780050dc61b9c296843102da05cc6e58527025637ba008c6e50e76004404980950cf50046008801b024200840078351000a020c0b681790d261654a1a849b0dfa003437186e910f20d3c16880e703c63ccc42c8027002656fa013c0071d3a3a0c1d68e3a80430014041800f02da05e400386f91e46296c113401b801e00140b68015001e008470080110b2a1bf40068693000a1cf437186e7286a10c42fb85271a9d005600a800e8023003c0028011003605e437e80050df61b8c37c86e702da05cc4a28e01025600dc36c8c04803f05cc700401b801e00140bc801f0242069400886fd001a1a4c00386fb0036009c7418e3b1d6a03ec0e884812822578c0f987bd0f8a210425383e1140a36541bd90a6803f003c0028179001e008400886fd001a1a4c003801b003e009c7418e3b1d6a03ec24094112bc6013409488df1546031485340278dfa1364a0e95e2803f008437e80050dc61be43738e01283a01340b68945029d006e37e801b283a578c00f80131bf500860b98004803f10dc002401b800a10dc752401582f20012008c00f000a1cf40bc85f0801f372c004c005086e3a2c21c8e9108623a340038e790e7a1b8c37c86fd0e761b9c71883b90bd2578c26c82bf02ce149c7078a93068613e416b8d24800b003c003873b0da6004400a81e90eaa0b4c1d486e70012001417e4015802a002401086e90df2006c9d4802c8037001c00a8e7b004239741578dbd01e6007c00786c7075607ac17440158036372c00480210dd24ea400383b7006900260048011001e001c39e873b0dce1b4c013857d002a1d540f4909a802b1cf43738009004e15f4008800f000e1cec369849b00421ba437c83b72326175c00a81e701ca48d41ac8e791d1200040228e30804f001c007802f0e761b4c0088755012a126c01385cf0d6a039c01080050d8e1b8c37486f902060edc552843b2bce48d41ac8e8b1cf23a2408c8e3100820eb4812402f801e001c39d86d3002200cc6e58011001e001c39d80210dc61ba437c8775076e079c1a783590185009e008873d0036464c2ea401b801e001c8fd400980360044004857303c6003c003873b23f603aa00dc011001215cc37180050dce152c0d185268013016c0078039004e008401d802f0012001c07a80750f0a2104025801103c61cec369801b000a10ec01e84f31b9647ec768403d801e1bec010802f0cba1be42a5805f164a2b4ca698b22807700e400881e3227a004400780070e761b4c081801a804f00e439e86fb0dfa1cec01e800f000e1cec369869300b60084017800500221654363803b1cfe398472682af007e3bc414080268077001c00791fb0022078c01c873b0da6006c166805b01ea10cc39e86e50dce00ec02b85f7059e029405181a080770084017801100ba00ec1e08060807700ec01f8dd280c3121403a848f0ef613cc40a958f0abe110a02ec021005e003c36380071d02398c7278de1055e00fc1458ef080af001c00791fb0022078c01c873b0da6006c2198021005e016c39e86fb0dfa015c20385f707763b4476f84f30abe01741858e4e80bb12148bd891e80b700e400881e30122001400786c70e7a1bec37286fd0e7637046e18485078219d419480e91d8e115c22d84591b5236fc02b913d0866101c2fb809b03723c6a01ec85f227a11d499940398dca1cec33d40358df61be40884021800a00442ca800f0d8e001c37d86fd0e761b4c32e919f0d26574477b93170546008401a80271b66391472680f51c86391c031847f055a0cc41968e091c92076479680c90efe115c2039508804f1bec37c86fd007100160088595001e001c37d86f90dfa1cec002865d0da61a4c013919f262e36cc151803991e6003402d4027800a10b46e280070e7a1ba437c86fd1b6217dc2f48027076e37fc91a93a91005009e002842d1b8a36c42f4873d0bee001c6dc8db5055e019c01e800f0e761b4c2148dbf00221d5416981e900724f846d69061039a009c6e193631b5e0ea40858317074a0eac7bc4039801e001c39d86d30022146c019cdcb03dd00b61ac8e88800b003c363842d08520014752804100663944016814d00c23ac2019c0071d06003c32e86c70df61cec1198421050222ec732400580ba13cc003800f085210b439d86d300221bec37e8019000a00cc01c80410012190c6fd823327e201c49ee4033800a01742798019000e003c214842d0cba03d439d86d300221bec37e80770ef61e9c019823327e21084140806500d64f7403880590c8501c604a80ad014216c42e5832880d7)))) (q (q (ReplayFast.packedGroup 6 0x2d0a010c0151dc9005e29a9087115621b4451885d108a1b42009c01500261b3400989670042005c33186e0802f005c00983651af5004e0098551004a004c91e86870dc229d400b4025802a2b62009c01515b2005c0128acf0026127c3704013801a2b7c00b85e12202421c4508d5524722854ad480131565009691c8a15004324fc5594017802e01345598acb003226a200bc3651566259c00c811e802b0084a068003006a0204451802110ba005c00a84c1000e12fc37884b100a61a14230942906321e4c0324021802e005401580530982130c3788685041e05d200ac01700a60054230806c802b014c00a802b1262093c00b4015802a02044518873002e087430f83db2802503200ac0530056005c05a80210102228c439821d0c3e0f6c4508d5500064b247ae8029005e186c36d885d009e185c0218581000e0054012402fa0d6045a014c21d009e185c2c784ef019604847ed802f028e0cdc349805f0e163112010c02100a600e40148017000600ac342823702ea011c01780b5043a534401d4047802e00e4029802b0042000c342823702ea163c30b8043819602d201cc02b125e00ac1e64017802e00d60a28053003201b200bc02b0c2e02044518873108a00e4023805d002e010c144825f0b7a0c4c01a8bce8087005c010c02b0085005e029805d008e0204451802b002e008400c839d14bd008602380390056017404088a310e6014c342800d002e331466480491986008410e861f07ca186c2fe85ff0db618344c888450c2e047c63480af09ba001c5e5892f024a161419383510f9e3ec4028919b0001008601580b4802f014c34288730c4616f408f821d002e008202ec0470102228c439802b00a6017431185bd043a24c400c814680bb014c342805d075600e400680d7008e020401586170e5601a41b28369147e065400c8049028e2ff4503860d17ea02bc00380b510be16147d8803280d3003401583651805017601c80470056185c02e89bd06c600d477e405d8056251a023c047005602da023d4210072014c88c8019093e578a01cc05d2892011c04088a310e601a410e805d0056014c2de803914e501a6015893113de011e015805d0c2e011a02ec5c700a500ee661836517f900ae645803b000e154402e802b032e02040298691001a228c43989670f26507ca138fe50bf202ba033d32d054100ae02e802b2819017600780528057065c029805700ce00ac0c58053009a000c04088a3000e017486a8c1280bb14d4034402b80a6019c2c88037011e065c02b804d010222846aa88a310ba1a4402e804900d6001c8c886930aa201c4306802b015e10f40ef8bcc80e343040348c0c80d7014c0c58067832e014c02b804d00061a4411b808100ce023c46c80490f9618340558007015e1544a104067832e014c02b804d033e1544003806700ba0ddc63b4067809a000c04088a310ba2114609806502fe3ca2032ca5117ba25ec610405d810222846aa8d6f211e5174349805c80a7225c30b8577007a2892028c081114621cc96488a90ee6445418b824d04a20b6402886ca806b00d4395889700a6011a01ac89714361cac099815d0a8e1c9c8b9800d0e7e005c2c588cf27e2217c9ee817d20ba00d492886dd276d01869958bd4807b164401e405d8332001a02dc68b007d015e34885890041014615982bd04d1012eab68a26808b156c96781b280830e24079830c800b00146c1403f800a4e2201ec00522f900ee00280dc807300141eb4037800a4ab201ac0051acd00ce00288e4805f00145b4402d800a1bc4165402785c63c4a010c0050e8100561a481fe80270014179868b0ee24e24003401188a247fa007c0051ec1001e00780110d4e003c0088667002a152411a8d31002634b40c789cb000e319414782810042009c69786950482022a013c65f001d008600780110a9208d400a86671a620084695849f1a2100860038019051d00460078665001e001c9678011031e005400781510cce348c695865f160a34c42ce887d1a5d00660028880801f00540079162802b0d8c1b58bd0801f57ec0018cf1003200a400a8049052657ec00c80290b8e00140074015800a008400a8007004e00b42c892ad04f900b6afd80190052185c00380b5026a015402c805106a20232013c021002a57ec00c80290b8e30a2010c005002a57ec00c8617000e15dc2c892ad1735005600a8021004e0014afd8019001f185c00385770d06566403d8f93001d009e013894d06ca2692013c027000a57ec00c8029000633c40038685110218340c2802d20fa1484a9894350d26127c7ed867517ee112c766402dabf600640148185000e301c311853513da09045fb4027800a57ec00c80290102228c439800319e21c0400382251fca0d9497a86db0d0a220408d9581199a16fca448cbc8043309c1b28cea803f429400dc6070d02058433192f702c6052200cc01100270a3c0098007127e3bfc00c8365060232f200cc007127e16e200acad506ca2bd2009c6630525004667483651849003e59f807b1849002631d86390e8a2302003c00706ca5212003ca6506e62f42002c009002614b40088005000e1cf437d86e50dc61be439d86e7001e05cc36985f7086219a42938655025641741c64009802614b4002873d02da17dc0044013800a004c0b78005002605b474840138022) (q (ReplayFast.packedGroup 6 0x38c45682f3004a0edc06c80370036164434586d30d26002400c814711a2016c00389e7001a089469c955a800b0bcc01283b90032051c00580048037004400b802105e60a5c00d8059004a031c1db4021915a129200dc017052e198c4824017802200dc45682f30cc61a2c8d591a500aa005c77a805b0269005e02a846727e20f4a008c0d1019e07d42e383a904e1002601080090036098400a400d86ca0032005c66300020044434865d005651b41b2800a80230d942f08351115a0bcc01283b700b6001c00881e501c23dec35988f880230ddc45e80112c5e005a000c00119fd00ae000880e805300045f7402780021a6a012c0010d45008e0008a1e8043000463a401f8002300200ec0011789006e0008d44802f000468640158002331a009c0011a1100460008c5e801b000466b400b80022bf2004c001162100160008adc8007130400340018012198c0058009001a000c0008011182600946068005127e2fcc6079481093e1654918804c801b0034008c00b0d0a48cc002400d801200141b2800d000200140058009127e0d9465c8011093e3352008c6630011003677f811e80030024002800b127e000c0088013028e00041b2800d093e3322000c00b0012001449f8013028e004400180150002127c6014001801600240008081000a24fc0828013028e00441168607045e1a1405794810152001a009c0050032002a008c009000a3bfc004872b0022198c0ca40118012000c1b2800d0cc6342a006c0010102228c0058009000a24fc082821d028e14d40138121045a181c1178e6f0d0a000c057800718c607b42ca8011286a177434995c100650006004800500020eac77f8663001a002c004808f004a000ca9c8005127e041410e828100260d1490688a9222a0d946818d0b136e047c62e8087048a54fc01a826b05620102006c00b0012001477f8003127e005c006804d0a6a127c5db8c0312ee2f2a006c025000654e4009872f00120014005893f020a0874006832b002e22a488a826905b203cc45087ff1aaa228c3fc8eff06ca047c627953f06065234191849f024a076466480872a920cca00bc00b0012198c0028eff127e009400a83650056047a006c0250026002c00480051dfe24fc006803b002a0d9418040158016002433180051dfe009410c804c801b09142514001801200043318cb2800300040098003004a002c0048005127e04143958359068a22a488a8a81052e0a4410e8281034a0b7c13788991e91000600586850012181c0128005127e0414139872b06b20004009800d048a4624129400d80161a140048607004a001449f810504e61cac1ac800100062a0414b82910742004c00a850f01b63d2c313843120360e4480e4009800a002c342802100120bcc01e803f016a056c09a80a70039002e00a8b43000a000c3318eff004a00341a288a310ba02cc14180070b22052421e800b2a72004c00b9271030e142489d88c30d26006c8ea801f06ca1ac4a338b4a803f047ca338b6a80371cac3318114802f00342a88762801b00140018eff004a002ca9c8013001a0d9c08f8017093e475466186951991005e3319104801b000c331800b004a004c0068b55175e2eac5b3400d800a3bfc012800d173e127c5be400d9606002c0018013005e127c5a8400b8016198c002800b10ea164401b400b802a2d0c002803d000602cc00f8003004a02cc0a4800b08a21a0489d88c301760b4c2ec94b9112d002e05980030d020014011803f0035000e0018897000a093c0064009804a0fba002c0290cc628943428025005239bc00581b1001a0024498800503ee0a440d58a5d04723c3c9ff889e801700249218004801300a43038005144a1a1401286630aa20fdc0069061000e00241a28365023e09dc057859919a6520466a4009a07600a2002c0151166002451280250e5639bc303822f0cc60654059822d000a3da401688bf053e005c1e68081114235543e5946f0b2a127c2dd85450099001600581ab0072289434280090016198c0218005009a00943958195010222846aa8edb2a92069a021c08111423554451885d000e06ac0e08eda80731cac5128663032a0024303800b0102228c42e8685004a15444048057000e3f040268065015e520460640098012005e00581aa8013009400b8931043a2f04009872b0072010c0038047050a2f5c5d994c5006a228c45488a10cc6217488a88771aaa1ffc0ca81c104d6520417082d90011011e01280470025010e01280130086011e3d7932b13f5010e5128039002e1a145e586630162001417a4039804a004c00a8c3900c22efa00bc025002600542a8800d002e00e461c8bbf00c230fa01cc44d0aa200340374017944a001c01c903b144a001c01c86070aa200343428025009a005c5258a51148202bca624017809a00940038551001a115c5e08017178e31144b68c13298a12d429a88a3108a3ca426d8123024e3c541c1879c802f001c00b802500262ee45e6932b181900e600a8a490aa200346058057187e005c02640098b4a00242d38796806b09143ed94c4804b19640128875002a196401c8034804b00d402b8659004900d632c8015168600d432c800f005100d632c80151686196400a80350cb200540c94039803222ca01ac6a91ef63b92017cb4f16fd00ae63d8d02805300544594025802a) (ReplayFast.packedGroup 4 0xba011c001007d00160118004806b00d40234065800a007c006843705dd00e651285510272007c3b640058052001201ac49f007d001600280348037006c7888038805f0d9401740138026019a030c01304a5017e009874880bb004c1c7405b802632c202cc0131965015e009889680ab004c62d40538026143a028c0130ba100163308004809f1c64002404b8e2a0012024c0131df9011e0098bde808b004c51e404380260e82020c01317d500fe0098bec807b004c566403b80262fa201cc01317e100de0098bb4806b1ce4002403380262cda017c013189900b60098bc88057004c65740298aba0012013c139002d0096332800480470d540024021802656a200fc5570009007602280048037004cb1195a68013002427540178026503200ad4490027054400240118cbe0012006c58f03660012004c555098621ac09d84f0800b0094002800f004d001600683650012178400080048013009c0088009009900461b2800d804e002400a80010602004a005d07d004a150411a84bf0132012a002c04d000a0652004c0190049001e3889074800b127c00f40018cce00a401380110042038c45682f3004a0edc06c80370b22279c33180010cba00ac34586d30d260014003802301de0072003c0050cba00ac33180010bf6004400b802121e6))) (q (ReplayFast.packedGroup 3 0x12dc25c8245044a1c4418185fb07ca135ca4687fb066e1fdc03187d9100221fc134800714160c8c1ad889d1c4e03cc3d581d9040e1234487400180ae000402c80092b620064026800906c6003c96840098022008c01e8041001200cc012803b27ea21ec3ee805105ba09a40028060801300740268001006a003c02283690059000e0128003000a0004025800b003e00340328039002600240188d99004e05f2001c005007e005c00585e111fa000a00bc01b0007000c4d0801680370044012803f0086002c023805d00aa014c25d801b00be166c01b4047803e3dca01fcf3b009a3cec0874037805e45e401b402f86d6) (q (ReplayFast.packedGroup 1 0xc0008365005500161b580008007000c00a8001000e00140174007800200a401085fb0b36091425980070c3a21c41b58049009e09d2003c59b0966) (ReplayFast.packedGroup 0 0x180010022016a001c005004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39376 : (runProg 6 (evenMask 217) (s39376,get4 s39376 0) p39376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h80 h84 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z4638,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5371 u90 90),Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z6154,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3787,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5472,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6510,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),(R Z5116 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2209,(R Z5576 u93 93),Z2209,Z2209⟩,⟨(R u57 Z3019 57),Z6835,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4338,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1566,Z5268,Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z5816,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z7202,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨Z875,(R Z4921 u90 90),Z875,Z875⟩,⟨Z1805,(R Z5389 u90 90),Z1805,Z1805⟩,⟨Z2596,Z6238,Z2596,Z2596⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R Z1123 u94 94),Z5040,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u40 Z2045 40),Z5502,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2848 u53 53),Z6602,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z440,(R Z4199 u93 93),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5158 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2236,Z5616,Z2236,Z2236⟩,⟨(R u121 Z3057 121),Z6893,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4390 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1601 u93 93),Z5296,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2409,Z5860,Z2409,Z2409⟩,⟨Z3413,Z7287,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z4942 u90 90),Z922,Z922⟩,⟨(R Z1894 u53 53),(R Z5409 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2643 116),Z6350,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3903 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5536 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2868,Z6718,Z2868,Z2868⟩⟩,⟨⟨Z493,(R Z4274 u90 90),Z493,Z493⟩,⟨Z1386,(R Z5201 u90 90),Z1386,Z1386⟩,⟨Z2271,Z5731,Z2271,Z2271⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6937 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4416 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5322 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6002,Z2434,Z2434⟩,⟨Z3471,(R Z7416 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨Z971,(R Z4969 u93 93),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),Z5432,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2703 116),Z6422,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4098,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1201,(R (R Z5088 u84 84) u93 93),Z1201,Z1201⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5556 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,(R Z4302 u90 90),Z535,Z535⟩,⟨(R Z1473 u61 61),(R Z5228 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2310,Z5782,Z2310,Z2310⟩,⟨Z3317,(R Z7068 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4570,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5342 u90 90),Z1729,Z1729⟩,⟨Z2454,Z6078,Z2454,Z2454⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5375 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6178,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),Z5018,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1993 7),Z5480,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z6534 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4166 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5121 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z5584 u93 93),Z2217,Z2217⟩,⟨(R u57 Z3029 57),Z6866,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,Z4362,Z609,Z609⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨(R u126 Z2388 126),Z5823,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7763 u28 28),(R u65 Z27 65)⟩,⟨Z885,Z4926,Z885,Z885⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5394 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2611,(R Z6294 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,⟨(R Z1128 u94 94),Z5050,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5512 u93 93),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u117 Z2852 117),Z6626,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1369,(R Z5172 u84 84),Z1369,Z1369⟩,⟨Z2240,Z5624,Z2240,Z2240⟩,⟨Z3069,Z6898,Z3069,Z3069⟩⟩,⟨⟨Z654,(R Z4395 u93 93),Z654,Z654⟩,⟨(R Z1605 u93 93),Z5302,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2420,Z5954,Z2420,Z2420⟩,⟨Z3424,(R Z7298 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z4946 u90 90),Z938,Z938⟩,⟨Z1902,(R Z5416 u90 90),Z1902,Z1902⟩,⟨(R u116 Z2647 116),Z6366,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4057 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R Z5541 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u40 Z2888 40),Z6734,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4282 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R Z5206 u90 90),Z1390,Z1390⟩,⟨(R u100 Z2276 100),Z5755,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6982 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4434,Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5327 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6026,Z2439,Z2439⟩,⟨Z3489,(R (R Z7449 u28 28) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4973 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1960,Z5437,Z1960,Z1960⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6446,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨Z1207,(R Z5096 u84 84),Z1207,Z1207⟩,⟨Z2183,(R Z5560 u93 93),Z2183,Z2183⟩,⟨(R u121 Z2953 121),Z6800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4307 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5233 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5794,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,(R Z7078 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4590,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),(R Z5346 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u40 Z2472 40),Z6102,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3527,(R Z7525 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,Z7627,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),(R Z5380 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2548 121),Z6198,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5023,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5488,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),(R Z6554 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5146 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2224,Z5600,Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R Z4377 u93 93),Z623,Z623⟩,⟨Z1579,Z5279,Z1579,Z1579⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z7223,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4932,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5398 u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2630,(R (R Z6310 u28 28) u80 80),Z2630,Z2630⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5058 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5516 u93 93),Z2083,Z2083⟩,⟨Z2856,Z6658,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4258 u90 90) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1375,(R Z5182 u84 84),Z1375,Z1375⟩,⟨Z2245,Z5629,Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6918,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R Z4400 u93 93),Z663,Z663⟩,⟨(R (R Z1653 u80 80) u94 94),Z5312,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2426,(R Z5970 u80 80),Z2426,Z2426⟩,⟨Z3430,Z7367,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R Z4951 u90 90),Z943,Z943⟩,⟨(R u117 Z1911 117),(R Z5421 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2656,Z6386,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z4062,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R Z5545 u93 93),Z2131,Z2131⟩,⟨(R u116 Z2917 116),Z6750,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z519,(R Z4286 u90 90),Z519,Z519⟩,⟨(R u76 Z1426 76),Z5215,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2281 76),Z5768,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3255,(R Z6997 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),Z4450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5332 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,(R Z6042 u80 80),Z2444,Z2444⟩,⟨Z3501,(R Z7483 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4978 u93 93),Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z5456,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2761 117),Z6470,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4128 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R (R Z5105 u84 84) u93 93),Z1222,Z1222⟩,⟨Z2188,(R Z5565 u93 93),Z2188,Z2188⟩,⟨(R u121 Z2961 121),Z6809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4311 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5241,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2334,Z5800,Z2334,Z2334⟩,⟨Z3328,(R Z7097 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z779 u12 12),Z4598,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z5351 u90 90),Z1743,Z1743⟩,⟨(R (R Z2503 u80 80) u128 128),Z6118,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3547,Z7535,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7727,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4912 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1794 100),(R Z5384 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6218,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3833,Z268,Z268⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5493,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2832,Z6574,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),(R Z4192 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z5151 u84 84),Z1353,Z1353⟩,⟨Z2232,Z5608,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z6889,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z638,(R Z4382 u93 93),Z638,Z638⟩,⟨Z1588,Z5286,Z1588,Z1588⟩,⟨Z2404,Z5846,Z2404,Z2404⟩,⟨Z3386,(R Z7253 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R Z915 u90 90),(R Z4937 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5403 u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2637 u52 52),(R Z6326 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R Z5532 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2863 117),Z6706,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4263 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1379,(R Z5197 u90 90),Z1379,Z1379⟩,⟨(R (R Z2267 u12 12) u36 36),Z5642,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3120 u128 128),Z6928,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z683,(R Z4410 u93 93),Z683,Z683⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5317 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2430,Z5986,Z2430,Z2430⟩,⟨Z3446,(R (R Z7401 u28 28) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4961,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1925 40),(R Z5425 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6406,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4078,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1189,(R (R Z5082 u84 84) u90 90),Z1189,Z1189⟩,⟨Z2151,(R Z5550 u93 93),Z2151,Z2151⟩,⟨(R u57 Z2941 57),(R Z6779 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4291 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5222 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5773,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7055,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4562,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5337 u90 90) u93 93),Z1706,Z1706⟩,⟨Z2450,Z6058,Z2450,Z2450⟩,⟨Z3509,Z7497,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3782,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1049 u53 53),Z4989,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1976 u104 104),Z5464,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6494 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4136 u84 84) u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1229 u84 84),(R (R Z5109 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z5570 u93 93),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6817,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4318,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,Z5261,Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z5806,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,Z7155,Z3341,Z3341⟩⟩,⟨⟨(R Z784 u12 12),Z4616,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1751 100),(R Z5366 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z6134,Z2507,Z2507⟩,⟨Z3564,Z7581,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4646,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,(R Z5372 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2522 57),Z6158,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3789,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1077,Z5013,Z1077,Z1077⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5474,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6518,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4154 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1239 57),(R Z5117 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z5578 u93 93),Z2210,Z2210⟩,⟨(R u57 Z3020 57),(R Z6839 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4346,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1568,Z5270,Z1568,Z1568⟩,⟨(R u126 Z2382 126),Z5817,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7744 u28 28),(R u65 Z23 65)⟩,⟨Z877,Z4922,Z877,Z877⟩,⟨Z1808,(R Z5390 u90 90),Z1808,Z1808⟩,⟨(R u116 Z2598 116),(R Z6254 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,⟨(R Z1124 u94 94),Z5041,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u40 Z2046 40),Z5508,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2849 u53 53),Z6606,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z447,(R Z4200 u93 93),Z447,Z447⟩,⟨(R Z1365 u28 28),(R Z5159 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,Z5617,Z2237,Z2237⟩,⟨(R u121 Z3058 121),Z6894,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4391 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1602 u93 93),Z5297,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2413,Z5862,Z2413,Z2413⟩,⟨Z3415,(R Z7293 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z4943 u90 90),Z924,Z924⟩,⟨(R Z1897 u53 53),(R Z5410 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2644 116),Z6354,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3911 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5070 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5537 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2869,Z6723,Z2869,Z2869⟩⟩,⟨⟨Z506,(R Z4275 u90 90),Z506,Z506⟩,⟨Z1387,(R Z5202 u90 90),Z1387,Z1387⟩,⟨(R u76 Z2272 76),Z5750,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3211,(R Z6942 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4418 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R Z5324 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,⟨Z3472,(R Z7419 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z4970 u93 93),Z973,Z973⟩,⟨Z1955,Z5434,Z1955,Z1955⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6426,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4099,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5089 u84 84),Z1203,Z1203⟩,⟨Z2171,(R Z5557 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2949 121),(R Z6796 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z538,(R Z4303 u90 90),Z538,Z538⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5229 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5786,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,(R Z7069 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1731,(R Z5343 u90 90),Z1731,Z1731⟩,⟨(R u40 Z2459 40),Z6086,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3521,Z7515,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3606,Z7609,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4670,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5376 u90 90),Z1779,Z1779⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5481,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z6538 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R Z5126 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,(R Z5585 u93 93),Z2220,Z2220⟩,⟨(R u57 Z3030 57),Z6878,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z615,Z4366,Z615,Z615⟩,⟨Z1574,Z5276,Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z5827,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7791,(R u65 Z28 65)⟩,⟨Z887,Z4927,Z887,Z887⟩,⟨(R u100 Z1848 100),(R Z5395 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2613,(R Z6298 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u40 Z2054 40),(R Z5513 u93 93),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u117 Z2853 117),Z6638,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z460,(R Z4254 u90 90),Z460,Z460⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨Z2241,Z5625,Z2241,Z2241⟩,⟨Z3071,Z6900,Z3071,Z3071⟩⟩,⟨⟨(R u30 Z655 30),(R Z4396 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨Z2422,Z5958,Z2422,Z2422⟩,⟨Z3425,(R Z7303 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z4947 u90 90),Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z5417 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2648 116),Z6370,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4058 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5542 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6735,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4283 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5207 u90 90),Z1391,Z1391⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5758,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6992 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4437,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5329 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6030,Z2440,Z2440⟩,⟨Z3495,(R Z7457 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4974 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1968,Z5438,Z1968,Z1968⟩,⟨(R u117 Z2755 117),Z6450,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4118,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5101 u84 84),Z1210,Z1210⟩,⟨Z2185,(R Z5561 u93 93),Z2185,Z2185⟩,⟨(R u121 Z2955 121),Z6802,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4308 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5234 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2323,Z5796,Z2323,Z2323⟩,⟨Z3324,Z7082,Z3324,Z3324⟩⟩,⟨⟨(R Z754 u80 80),Z4594,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1739 100),(R Z5347 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6106,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3528,(R Z7527 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7631,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5381 u90 90),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5027,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5489,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,(R Z6558 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R Z4189 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z5147 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2226,Z5601,Z2226,Z2226⟩,⟨(R u57 Z3034 57),(R Z6886 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4378 u93 93),Z625,Z625⟩,⟨Z1584,Z5280,Z1584,Z1584⟩,⟨Z2396,Z5841,Z2396,Z2396⟩,⟨Z3382,Z7224,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4934,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5400 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2632,(R Z6314 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5518 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6670,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4259 u90 90) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1376,(R Z5193 u90 90),Z1376,Z1376⟩,⟨Z2248,Z5633,Z2248,Z2248⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6919,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4402 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5313 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3441,Z7392,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z954,(R Z4952 u93 93),Z954,Z954⟩,⟨(R u117 Z1914 117),(R Z5422 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z6390,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4066 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5546 u93 93),Z2136,Z2136⟩,⟨(R (R Z2928 u104 104) u128 128),Z6757,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4287 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1427,Z5216,Z1427,Z1427⟩,⟨(R u100 Z2282 100),Z5769,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3256,Z7031,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),Z4466,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5333 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2446,Z6046,Z2446,Z2446⟩,⟨Z3503,Z7490,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z1044,Z4980,Z1044,Z1044⟩,⟨(R Z1973 u104 104),Z5457,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2764 117),Z6478,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5106 u84 84) u93 93),Z1223,Z1223⟩,⟨Z2189,(R Z5566 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4314 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5242,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2336,Z5801,Z2336,Z2336⟩,⟨Z3335,Z7100,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u12 12),Z4602,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,(R Z5363 u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6122,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3550,Z7561,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7733 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R Z4914 u84 84),Z859,Z859⟩,⟨(R u100 Z1796 100),(R Z5385 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6222,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3835,Z269,Z269⟩,⟨Z1115,Z5035,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5497,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2833,Z6578,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z430 65),Z4194,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5152 u84 84),Z1358,Z1358⟩,⟨Z2233,Z5609,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4383 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1589,Z5289,Z1589,Z1589⟩,⟨Z2406,Z5850,Z2406,Z2406⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4938 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5405 u90 90),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2638 u52 52),(R Z6334 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5064 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5533 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2864 117),Z6713,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4270 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,(R Z5198 u90 90),Z1381,Z1381⟩,⟨(R (R Z2268 u12 12) u36 36),Z5646,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 Z3204 126),(R Z6932 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z685,(R Z4411 u93 93),Z685,Z685⟩,⟨Z1659,(R Z5318 u90 90),Z1659,Z1659⟩,⟨Z2431,(R Z5990 u28 28),Z2431,Z2431⟩,⟨Z3449,(R Z7408 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1928 40),(R Z5426 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z2697 116),(R Z6410 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4082,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R (R Z5085 u84 84) u90 90),Z1191,Z1191⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5552 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),(R Z6780 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4294 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u30 Z1450 30),(R Z5224 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u76 Z2287 76),Z5774,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4563,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5338 u90 90) u93 93),Z1712,Z1712⟩,⟨Z2451,(R Z6062 u28 28),Z2451,Z2451⟩,⟨Z3512,Z7501,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3783,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u117 Z1053 117),Z4990,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R (R u117 Z2770 117) u125 125),Z6498,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4138 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1230 u84 84),(R (R Z5112 u84 84) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2200,(R Z5571 u93 93),Z2200,Z2200⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6818,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4326,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1557,Z5262,Z1557,Z1557⟩,⟨(R Z2345 u125 125),Z5809,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,(R Z7173 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4618,Z811,Z811⟩,⟨(R u100 Z1752 100),(R Z5367 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7584,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4649,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,(R Z5373 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z6166,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3792,Z194,Z194⟩,⟨Z1079,Z5014,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5476,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6522,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z387,(R Z4158 u84 84),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5119 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z5579 u93 93),Z2212,Z2212⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4350,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1569,Z5271,Z1569,Z1569⟩,⟨(R u126 Z2384 126),Z5818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7750 u28 28),(R u65 Z25 65)⟩,⟨Z879,(R Z4923 u93 93),Z879,Z879⟩,⟨Z1817,(R Z5391 u90 90),Z1817,Z1817⟩,⟨(R u116 Z2599 116),Z6270,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨(R Z1126 u94 94),Z5045,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2050 40),(R Z5510 u93 93),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2850,Z6614,Z2850,Z2850⟩⟩,⟨⟨Z450,Z4222,Z450,Z450⟩,⟨(R Z1366 u28 28),(R Z5163 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2238,Z5618,Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6895,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R Z4392 u93 93),Z652,Z652⟩,⟨(R Z1603 u93 93),Z5300,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2415,Z5868,Z2415,Z2415⟩,⟨Z3417,(R Z7294 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z4944 u90 90),Z926,Z926⟩,⟨Z1899,(R Z5411 u90 90),Z1899,Z1899⟩,⟨(R u116 Z2645 116),Z6358,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5071 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z5539 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2876,Z6732,Z2876,Z2876⟩⟩,⟨⟨Z509,(R Z4276 u90 90),Z509,Z509⟩,⟨Z1388,(R Z5203 u90 90),Z1388,Z1388⟩,⟨(R u100 Z2273 100),Z5752,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3231,(R Z6949 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z703 u94 94),(R Z4419 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5325 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2437,Z6014,Z2437,Z2437⟩,⟨Z3475,(R Z7420 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z4971 u93 93),Z976,Z976⟩,⟨Z1957,Z5435,Z1957,Z1957⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6434,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4102,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z5093 u84 84),Z1205,Z1205⟩,⟨Z2173,(R Z5558 u93 93),Z2173,Z2173⟩,⟨(R u121 Z2951 121),Z6798,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,(R Z4304 u90 90),Z545,Z545⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5230 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5790,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,(R Z7070 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4584,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5344 u90 90),Z1732,Z1732⟩,⟨Z2461,Z6090,Z2461,Z2461⟩,⟨Z3524,Z7516,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,Z7614,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4682,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),(R Z5377 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1093 30),Z5021,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1996 7),Z5482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z6542 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4172 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5139 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5586 u93 93),Z2222,Z2222⟩,⟨(R u57 Z3031 57),Z6882,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,(R Z4370 u93 93),Z620,Z620⟩,⟨Z1577,Z5277,Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z5831,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7827,(R u65 Z29 65)⟩,⟨Z897,Z4930,Z897,Z897⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5396 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2625,(R Z6302 u80 80),Z2625,Z2625⟩⟩,⟨⟨Z293,Z3864,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5055,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5514 u93 93),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u117 Z2854 117),Z6642,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4255 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1372,(R Z5176 u84 84),Z1372,Z1372⟩,⟨Z2242,Z5626,Z2242,Z2242⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6901,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4398 u93 93),Z657,Z657⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨Z2423,Z5962,Z2423,Z2423⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z4949 u90 90),Z941,Z941⟩,⟨(R u117 Z1905 117),(R Z5418 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2649 116),Z6374,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4059 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z5543 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2905 116),Z6737,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4284 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1392,(R Z5208 u93 93),Z1392,Z1392⟩,⟨(R u76 Z2278 76),Z5759,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6993 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4443,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5330 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z6034,Z2441,Z2441⟩,⟨Z3498,(R Z7458 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4976 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1969,Z5441,Z1969,Z1969⟩,⟨(R u117 Z2757 117),(R Z6454 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4126 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R (R Z5102 u84 84) u93 93),Z1212,Z1212⟩,⟨Z2186,(R Z5563 u93 93),Z2186,Z2186⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4309 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5236,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2325,Z5797,Z2325,Z2325⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z773,Z4595,Z773,Z773⟩,⟨(R u100 Z1740 100),(R Z5349 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2481,(R Z6110 u80 80),Z2481,Z2481⟩,⟨Z3530,(R Z7528 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7688 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4905 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1792 100),(R Z5382 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z5028,Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5491,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,(R Z6566 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5148 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2228,Z5603,Z2228,Z2228⟩,⟨(R u121 Z3045 121),Z6887,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z629,(R Z4379 u93 93),Z629,Z629⟩,⟨Z1585,Z5283,Z1585,Z1585⟩,⟨Z2401,Z5842,Z2401,Z2401⟩,⟨Z3384,Z7231,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z4935,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1859 100),(R Z5401 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2634 u52 52),(R Z6318 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z297,Z3880,Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5060 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5519 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2860,Z6690,Z2860,Z2860⟩⟩,⟨⟨Z473,(R (R Z4260 u90 90) u93 93),Z473,Z473⟩,⟨Z1377,(R (R Z5194 u90 90) u93 93),Z1377,Z1377⟩,⟨Z2254,Z5636,Z2254,Z2254⟩,⟨(R u116 Z3105 116),Z6920,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4403 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5314 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2428,Z5978,Z2428,Z2428⟩,⟨Z3443,(R Z7398 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4957,Z958,Z958⟩,⟨Z1919,(R Z5423 u93 93),Z1919,Z1919⟩,⟨Z2665,Z6398,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),(R Z4067 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5080 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2140,(R Z5548 u93 93),Z2140,Z2140⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4288 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),Z5219,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5771,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3257,Z7037,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4554,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5334 u90 90) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2448,Z6050,Z2448,Z2448⟩,⟨Z3505,(R Z7491 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3778,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1046 u53 53),Z4985,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1974 u104 104),Z5462,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6482,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4134 u84 84) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1224,(R (R Z5107 u84 84) u93 93),Z1224,Z1224⟩,⟨Z2194,(R Z5567 u93 93),Z2194,Z2194⟩,⟨(R u121 Z2963 121),Z6814,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4315 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5244,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2339,Z5802,Z2339,Z2339⟩,⟨Z3337,Z7104,Z3337,Z3337⟩⟩,⟨⟨Z782,Z4610,Z782,Z782⟩,⟨(R u100 Z1749 100),(R Z5364 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6126,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3551,(R Z7568 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7734 u28 28),(R u65 Z20 65)⟩,⟨Z864,(R Z4915 u84 84),Z864,Z864⟩,⟨(R u100 Z1797 100),(R Z5387 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6230,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨(R u40 Z2038 40),Z5498,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2834,Z6586,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z431 65),(R Z4197 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R Z5155 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2234,Z5610,Z2234,Z2234⟩,⟨(R u121 Z3055 121),(R Z6891 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,(R Z4384 u93 93),Z647,Z647⟩,⟨Z1598,Z5292,Z1598,Z1598⟩,⟨Z2407,Z5852,Z2407,Z2407⟩,⟨Z3390,Z7262,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z4939 u90 90),Z917,Z917⟩,⟨Z1871,(R Z5406 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2640 116),(R Z6338 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z5534 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2865 117),Z6715,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z484,(R Z4271 u90 90),Z484,Z484⟩,⟨Z1384,(R Z5199 u90 90),Z1384,Z1384⟩,⟨Z2269,Z5652,Z2269,Z2269⟩,⟨(R u126 Z3205 126),(R Z6933 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z696,(R Z4414 u93 93),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5320 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z5994,Z2432,Z2432⟩,⟨Z3469,(R Z7412 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R Z4966 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,(R Z5428 u93 93),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6414,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R (R Z5086 u84 84) u90 90),Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5553 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),(R Z6782 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4295 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1455 30),(R Z5225 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5777,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7059,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4564,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R (R Z5339 u90 90) u93 93),Z1718,Z1718⟩,⟨Z2452,Z6070,Z2452,Z2452⟩,⟨Z3515,Z7503,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3784,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u117 Z1056 117),Z5003,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5467,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6502,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4146 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R (R Z5113 u84 84) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,(R Z5574 u93 93),Z2204,Z2204⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4330,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1558,Z5263,Z1558,Z1558⟩,⟨(R Z2346 u125 125),Z5810,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),(R Z5368 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),Z6142,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R Z7588 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨Z833,Z4666,Z833,Z833⟩,⟨Z1763,(R Z5374 u90 90),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6174 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5479,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6530,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5120 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,(R Z5580 u93 93),Z2213,Z2213⟩,⟨(R u57 Z3022 57),Z6852,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4358,Z599,Z599⟩,⟨Z1571,Z5272,Z1571,Z1571⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨Z882,Z4924,Z882,Z882⟩,⟨(R u100 Z1846 100),(R Z5392 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2602 116),Z6278,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5048,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5511 u93 93),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R Z2851 u53 53),Z6618,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z458,Z4230,Z458,Z458⟩,⟨Z1368,(R Z5166 u84 84),Z1368,Z1368⟩,⟨Z2239,Z5623,Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z6897,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R Z4394 u93 93),Z653,Z653⟩,⟨Z1604,Z5301,Z1604,Z1604⟩,⟨Z2417,Z5872,Z2417,Z2417⟩,⟨Z3422,(R Z7295 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z4945 u90 90),Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z5415 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2646 116),(R Z6362 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5072 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z5540 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z6733 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z512,(R Z4278 u90 90),Z512,Z512⟩,⟨Z1389,(R Z5205 u90 90),Z1389,Z1389⟩,⟨(R u76 Z2275 76),Z5754,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4425,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5326 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6018,Z2438,Z2438⟩,⟨Z3477,(R (R Z7444 u28 28) u80 80),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z4972 u93 93),Z982,Z982⟩,⟨Z1959,Z5436,Z1959,Z1959⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6438,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4114,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,(R Z5095 u84 84),Z1206,Z1206⟩,⟨Z2180,(R Z5559 u93 93),Z2180,Z2180⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4306 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5232 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5791,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3321,(R Z7073 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4586,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u36 36),(R Z5345 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u40 Z2463 40),Z6098,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3525,Z7518,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,Z7615,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4708,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),(R Z5379 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u54 54),Z5022,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1997 7),Z5485,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z6546 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4178 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5141 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z5598,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R Z4371 u93 93),Z621,Z621⟩,⟨Z1578,Z5278,Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z5837,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7837,(R u65 Z30 65)⟩,⟨Z909,Z4931,Z909,Z909⟩,⟨(R u100 Z1853 100),(R Z5397 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2629,(R Z6306 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z5515 u93 93),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u117 Z2855 117),Z6650,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4256 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,(R Z5181 u84 84),Z1373,Z1373⟩,⟨Z2243,Z5627,Z2243,Z2243⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6910,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4399 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1637,Z5311,Z1637,Z1637⟩,⟨Z2425,Z5966,Z2425,Z2425⟩,⟨Z3428,Z7329,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z4950 u90 90),Z942,Z942⟩,⟨(R u117 Z1909 117),(R Z5420 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2651,Z6378,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R Z4060 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5544 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z2911 116),Z6745,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4285 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨(R u100 Z2279 100),Z5760,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),Z4446,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5331 u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z6038,Z2443,Z2443⟩,⟨Z3500,(R Z7471 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4977 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),Z5454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2758 117),Z6462,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4127 u84 84) u90 90),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1217,(R (R Z5104 u84 84) u93 93),Z1217,Z1217⟩,⟨Z2187,(R Z5564 u93 93),Z2187,Z2187⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4310 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5237,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2332,Z5799,Z2332,Z2332⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨(R u100 Z1741 100),(R Z5350 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6114,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3545,(R Z7530 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,Z7717,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4907 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1793 100),(R Z5383 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z6210,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1108,Z5029,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2831,Z6570,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),(R Z4191 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5150 u84 84),Z1341,Z1341⟩,⟨Z2230,Z5607,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,(R Z4380 u93 93),Z632,Z632⟩,⟨Z1586,Z5284,Z1586,Z1586⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4936,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5402 u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2635 u52 52),(R Z6322 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5062 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R Z5520 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2862 117),Z6698,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4262 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1378,(R Z5195 u90 90),Z1378,Z1378⟩,⟨(R (R Z2264 u12 12) u36 36),Z5637,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u116 Z3117 116),Z6923,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4409 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5316 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2429,Z5982,Z2429,Z2429⟩,⟨Z3445,(R Z7400 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4959,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z5424 u93 93),Z1924,Z1924⟩,⟨(R u116 Z2693 116),Z6402,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4068 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R (R Z5081 u84 84) u90 90),Z1187,Z1187⟩,⟨Z2145,(R Z5549 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2940 57),(R Z6764 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4290 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1439 76),Z5221,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2284 76),Z5772,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7054,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4556,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5335 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z6054,Z2449,Z2449⟩,⟨Z3506,Z7494,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3780,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1047 u53 53),Z4988,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,Z5463,Z1975,Z1975⟩,⟨(R (R u117 Z2767 117) u125 125),Z6490,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4135 u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R (R Z5108 u84 84) u93 93),Z1228,Z1228⟩,⟨Z2196,(R Z5569 u93 93),Z2196,Z2196⟩,⟨(R (R u121 Z2964 121) u125 125),Z6815,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4316 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,Z5246,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z5805,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7149,Z3339,Z3339⟩⟩,⟨⟨(R Z783 u12 12),Z4614,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1750 100),(R Z5365 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6130 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7737 u28 28),(R u65 Z21 65)⟩,⟨Z873,(R Z4919 u84 84),Z873,Z873⟩,⟨(R u100 Z1799 100),(R Z5388 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6234 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z1121,Z5037,Z1121,Z1121⟩,⟨(R u40 Z2044 40),Z5501,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2842,Z6590,Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z4198 u93 93),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5156 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,Z5615,Z2235,Z2235⟩,⟨(R u121 Z3056 121),Z6892,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4386 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),Z5293,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2408,Z5856,Z2408,Z2408⟩,⟨Z3412,Z7275,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z919,(R Z4941 u90 90),Z919,Z919⟩,⟨Z1893,(R Z5407 u90 90),Z1893,Z1893⟩,⟨(R u116 Z2642 116),(R Z6346 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5535 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2866 117),(R Z6716 u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4272 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,(R Z5200 u90 90),Z1385,Z1385⟩,⟨(R u100 Z2270 100),Z5725,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3207 126),(R Z6934 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4415 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5321 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,Z5998,Z2433,Z2433⟩,⟨Z3470,(R (R Z7413 u28 28) u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨Z969,(R Z4968 u93 93),Z969,Z969⟩,⟨(R u40 Z1937 40),(R Z5429 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6418,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4093,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,(R (R Z5087 u84 84) u90 90),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5554 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6793,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,(R Z4296 u90 90),Z531,Z531⟩,⟨Z1461,(R Z5227 u93 93),Z1461,Z1461⟩,⟨Z2295,Z5778,Z2295,Z2295⟩,⟨(R Z3263 u125 125),Z7064,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5341 u90 90),Z1720,Z1720⟩,⟨Z2453,Z6074,Z2453,Z2453⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3786,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1070 u93 93),Z5007,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5470,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6506,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4150 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R (R Z5114 u84 84) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2207,(R Z5575 u93 93),Z2207,Z2207⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4334,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1560,Z5267,Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5814,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7185,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),(R Z5370 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),Z6146,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,(R Z7589 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39376 ok39376)
