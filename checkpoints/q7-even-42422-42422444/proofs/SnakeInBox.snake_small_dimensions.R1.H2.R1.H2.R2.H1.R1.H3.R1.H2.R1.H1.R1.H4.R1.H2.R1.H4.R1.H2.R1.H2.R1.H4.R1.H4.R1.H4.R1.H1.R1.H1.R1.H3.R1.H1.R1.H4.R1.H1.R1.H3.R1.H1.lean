import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27070 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918844284206678088) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 128656552181836) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412161093) (lf 882780300735184904) (lf 46734412161093) (lf 46734412161093)) (lf 1108012517094375590)) (node (node (lf 112710479126669) (lf 1053936881005592600) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 1117021363871088712) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 882806691967041556) (lf 114912455598217) (lf 114912455598217)) (lf 1728691)) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 9150612004428334268512) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 909828290536620064) (lf 62128917192777) (lf 62128917192777)) (lf 3211569)) (node (node (lf 102814874558611) (lf 14631141420) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719513) (lf 828739306377019400) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 936856486981271620) (lf 66526426767385) (lf 66526426767385)) (lf 774702707851493400))) (node (node (node (lf 873787397950718084) (lf 1026937269984591883) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2885984291) (lf 15302344804) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 7305586270103599759372) (lf 117111747289221) (lf 117111747289221)) (lf 15772442795)) (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (node (lf 1342096881098178570) (lf 8855464088253328293964) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 129207314768067) (lf 8781370837496880168982) (lf 129207314768067) (lf 129207314768067)) (lf 16712122552)) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 1117021365750136932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966728) (lf 87967910264864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 100067638165556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911211163) (lf 675614716802023432) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 936853183077679166) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 900805696441352220))) (node (node (node (lf 13221798021) (lf 128657893621771) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 1053965470992695360) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486189767) (lf 7231862344203410636812) (lf 127007486189767) (lf 127007486189767)) (lf 1080992568731861164)) (node (node (lf 5436219409) (lf 8486457120597125791768) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 936849887629803542) (lf 13758980293) (lf 13758980293)) (lf 3244301)) (node (node (lf 12282175639) (lf 126454307012636) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740197) (lf 9127657480) (lf 101716973740197) (lf 101716973740197)) (node (lf 186922882998340) (lf 101166076330020) (lf 186922882998340) (lf 186922882998340)) (lf 3342681)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327662) (lf 6272631650169745866760) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789603) (lf 130849266532440) (lf 15369789603) (lf 15369789603)) (lf 1035922481355735084))) (node (node (node (lf 10268778629) (lf 1117024658043895920) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 1053958874459701320) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 882782498684698636) (lf 57729259986953) (lf 57729259986953)) (lf 62129856716849)) (node (node (lf 10403094675) (lf 9150611964845915668504) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 128657894621280) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 6272631663363885400096) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 101715094462613) (lf 12483657772) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 10738139168) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577519767) (lf 101166479114282) (lf 16577519767) (lf 16577519767)) (lf 3482023)) (node (node (lf 35736342732825) (lf 9150666023434607001652) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624206496) (lf 792708307113869320) (lf 106115624206496) (lf 106115624206496)) (lf 1892455) (lf 900819990092513334)))) (node (node (node (node (lf 548899) (lf 1035937874518523976) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 14228602964) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342723) (lf 936823495189987336) (lf 112713432342723) (lf 112713432342723)) (lf 66527500755045)) (node (node (lf 112711552966797) (lf 7822230218754297856024) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 136352864600136) (lf 11879620745) (lf 11879620745)) (node (lf 110514207752328) (lf 882786897804951572) (lf 110514207752328) (lf 110514207752328)) (lf 16712130743)) (node (node (lf 117108257235091) (lf 98966515908636) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 126458870415456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573321) (lf 1071957877122252832) (lf 123709085573321) (lf 123709085573321)) (lf 3424565)) (node (node (lf 120409073901723) (lf 1053967668673806380) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297241) (lf 630578721601978376) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 108864000032838) (lf 122060489244874) (lf 122060489244874)) (lf 900803497418096664))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 131957100331120) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 5903651734897633214476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 129207851638955)) (node (node (lf 1695903) (lf 8412616101106624823320) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 9150621000632472748108) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995074) (lf 738672808166719510) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 116558702215196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 136354743648356) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 7453232293481722200100) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293511)) (node (node (lf 1279039888305586188) (lf 1053947878001082420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816283967642) (lf 693629116385280008) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457315920) (lf 891820485338775620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 128653329661963))) (node (node (node (lf 319495) (lf 1080989263955099748) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 125357211287616) (lf 15369281699) (lf 15369281699)) (node (lf 15503843527) (lf 738667311682322444) (lf 15503843527) (lf 15503843527)) (lf 132507192058063)) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 1351106279510458380) (lf 1053967671358160980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 855766399552307222) (lf 114912724033677) (lf 114912724033677)) (lf 3244303)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (node (lf 101167217918116) (lf 93467883945996) (lf 101167217918116) (lf 101167217918116)) (node (lf 1531272257522401300) (lf 855785095410728998) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3490145)) (node (node (lf 6375858207) (lf 9150593965840568942644) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 738665112659066888) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772442819) (lf 1116987274648551468))) (node (node (node (lf 13490135177) (lf 7822122132363240767512) (lf 13490135177) (lf 13490135177)) (node (lf 10847144912193109417990) (lf 14631370824) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 76972793987084) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792661942320)) (node (node (lf 12013723795) (lf 1080992563630833688) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1080989269525135460) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 738678306798600224) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 101715094446217) (lf 7822320301741961707564) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841255) (lf 11006705700) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254024700054) (lf 101166881767472) (lf 135254024700054) (lf 135254024700054)) (lf 3424633)) (node (node (lf 53330676293657) (lf 8855301946572114755638) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 891813890416492552) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 12214255623)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1786042) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 6272559594774731063308) (lf 125908377182403) (lf 125908377182403)) (lf 66527500755017)) (node (node (lf 918828892453732493) (lf 8855247886883911794712) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882275492) (lf 9150539935839179931724) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 6125039690877872898070) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2039929)) (node (node (lf 86321931657349) (lf 12483526684) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 9150666047623862812768) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 7674737335355692335136) (lf 132505178579145) (lf 132505178579145)) (lf 3359031)) (node (node (lf 981886983952629915) (lf 9150620983040286703660) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 666607517547266056) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 111063023288394) (lf 1826911) (lf 1826911)) (lf 1026904286984699928))) (node (node (node (lf 10000343173) (lf 15705260039) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 16107651184) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 6272613637970259607564) (lf 1630279) (lf 1630279)) (lf 1925325)) (node (node (lf 1140957193) (lf 7822338305145354944536) (lf 1140957193) (lf 1140957193)) (node (lf 129205167055019) (lf 9150666036628746534988) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 747680007421476886) (lf 44535388921869) (lf 44535388921869)) (lf 3514795)) (node (node (lf 30238650343447) (lf 1053965468576776220) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 9150666050922397696102) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 765702102512386084) (lf 14295916739) (lf 14295916739)) (lf 3440973)) (node (node (lf 88521223348365) (lf 9150485879449511854132) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 6493974564656153624584) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 107759119564868) (lf 123710025113761) (lf 123710025113761)) (lf 10469212171))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 131954281152576) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 792710506137124876) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317913796814)) (node (node (lf 11879587985) (lf 8486511163792654336024) (lf 11879587985) (lf 11879587985)) (node (lf 11611234445) (lf 8855473099850629562452) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 7674566195271317061658) (lf 1695823) (lf 1695823)) (lf 3326231)) (node (node (lf 18143619768329) (lf 8412526040109193527340) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217803412) (lf 9396092940) (lf 101167217803412) (lf 101167217803412)) (node (lf 117112082825364) (lf 101166210678822) (lf 117112082825364) (lf 117112082825364)) (lf 3457381)) (node (node (lf 14966595743) (lf 9150611980239078457396) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 6494019600652427411464) (lf 175926223028256) (lf 175926223028256)) (lf 195720049893444) (lf 900818890580885556))) (node (node (node (lf 352267) (lf 9150287705672744402968) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 123158724870216) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 675621314945531924) (lf 48933703852041) (lf 48933703852041)) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 15436824678) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 747685506053357600) (lf 16040714439) (lf 16040714439)) (lf 3162411)) (node (node (lf 828746454143238280) (lf 7822338316140471222316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 114362363281476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 96764003287088) (lf 66526963769429) (lf 66526963769429)) (lf 3539321)) (node (node (lf 87046201075363972785569808) (lf 125356540198966) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624729795) (lf 101164197412872) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 15704997899)))) (node (node (node (node (lf 1597575) (lf 128656551280651) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1035953271103864932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 6051207673089068548108) (lf 125908377215173) (lf 125908377215173)) (lf 66528037642313)) (node (node (lf 1187975) (lf 12483493912) (lf 1187975) (lf 1187975)) (node (lf 101166882259080) (lf 1053965471798001740) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314784459) (lf 7453205264187376533526) (lf 129207314784459) (lf 129207314784459)) (lf 206716307046488)) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460881) (lf 8855473108646722584676) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 909815091565248544) (lf 132506252353737) (lf 132506252353737)) (lf 3350935)) (node (node (lf 18143888236565) (lf 9150666019036560490540) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184537) (lf 6493929528659879837704) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321423) (lf 12348883032) (lf 15101321423) (lf 15101321423)) (lf 1116976279532273688))) (node (node (node (lf 11074117765) (lf 136354072682616) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 7674566187574735667212) (lf 113812943986883) (lf 113812943986883)) (lf 1974445)) (node (node (lf 3288473609) (lf 9150503878454858579992) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064430763) (lf 14631469140) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1495237412451287052) (lf 855785094336987158) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227913)) (node (node (lf 100615582834835) (lf 1053967667600064540) (lf 100615582834835) (lf 100615582834835)) (node (lf 20669964324) (lf 16108044400) (lf 20669964324) (lf 20669964324)) (node (lf 1728659) (lf 7453277329477995986980) (lf 1728659) (lf 1728659)) (lf 3178833)) (node (node (lf 87971467526284) (lf 8265096207105371308084) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691372703) (lf 720650713075810312) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709957996704) (lf 936859780147445834) (lf 123709957996704) (lf 123709957996704)) (lf 918828887084204043))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 9150503904843137646664) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 909828289194442764) (lf 57729796874311) (lf 57729796874311)) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 15705210964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 882790196339834906) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 48929945329673) (lf 8412535047308448284716) (lf 48929945329673) (lf 48929945329673)) (node (lf 170428463505446) (lf 9932832788) (lf 170428463505446) (lf 170428463505446)) (node (lf 14967005335) (lf 91266445148198) (lf 14967005335) (lf 14967005335)) (lf 3244399)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 765686709349597192) (lf 106115691323553) (lf 106115691323553)) (lf 1603338648727093284) (lf 1080962875676033076))) (node (node (node (lf 80999653353768227677749252) (lf 7379472332187444281368) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 125357748158536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 720657311219318804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2023635)) (node (node (lf 29139004497941) (lf 7527046286976412385308) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 16107913328) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 792721502327144480) (lf 62128917192783) (lf 62128917192783)) (lf 3457325)) (node (node (lf 10404098780955983101962) (lf 1053958872580653100) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288719541) (lf 13959495760) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865689) (lf 999903583229689918) (lf 66526426865689) (lf 66526426865689)) (lf 3383707)) (node (node (lf 106113677910169) (lf 119860190724168) (lf 106113677910169) (lf 106113677910169)) (node (lf 8338874188302428700867) (lf 7305793433487435923464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295) (lf 1523723))))) (node (node (node (node (node (lf 286725) (lf 954873081225707592) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 1117004870257147980) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 7674737322161552801800) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 8855211858086892765208) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637129) (lf 15705112648) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792580) (lf 936849887495585812) (lf 114362699792580) (lf 114362699792580)) (lf 135255098540210)) (node (node (lf 46732801122309) (lf 8412526031313100505116) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605713) (lf 125359358771296) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 936849888300892192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244337)) (node (node (lf 120407060603027) (lf 1053965469650518060) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 7231754255613330292744) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987383320) (lf 107764488405060) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 810731504870522904))) (node (node (node (lf 1089541) (lf 128657088634964) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 128658297012326) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 675616915825278988) (lf 125908377182341) (lf 125908377182341)) (lf 15772246187)) (node (node (lf 1433735) (lf 7822320290746845429784) (lf 1433735) (lf 1433735)) (node (lf 1342097980609806346) (lf 9150611993433217990732) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 981897982156300482) (lf 6125057705276382412822) (lf 981897982156300482) (lf 981897982156300482)) (lf 2039992)) (node (node (lf 117110136283269) (lf 1053958871506911260) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 15705342052) (lf 12282405043) (lf 12282405043)) (node (lf 8265082710607389065360) (lf 1071944679627096096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162439)) (node (node (lf 1279039888305635348) (lf 918836590645182516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454634) (lf 675614717875765256) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 104460584681534) (lf 1843297) (lf 1843297)) (lf 954848891969896476))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 9150593972437638709312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794375) (lf 7453223273088327909388) (lf 15503794375) (lf 15503794375)) (lf 1957999)) (node (node (lf 9731940489) (lf 1053958871238475800) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 9150593983432754987092) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 101165136805910) (lf 112713566560397) (lf 112713566560397)) (lf 3293453)) (node (node (lf 12282159251) (lf 1080992563899269148) (lf 12282159251) (lf 12282159251)) (node (lf 101716973740181) (lf 81373255860236) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922882998292) (lf 101166076461092) (lf 186922882998292) (lf 186922882998292)) (lf 3318163)) (node (node (lf 2080595991) (lf 1026940573888315444) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 6493992579054663139336) (lf 864796144299327646) (lf 864796144299327646)) (lf 15772475619) (lf 128654403534855))) (node (node (node (lf 13490004101) (lf 16107233392) (lf 13490004101) (lf 13490004101)) (node (lf 10846928735012479320070) (lf 9150539933640156676168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 882782499758440460) (lf 48933703852101) (lf 48933703852101)) (lf 62129454063665)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 15034171488) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 6493992592248802672672) (lf 14027448519) (lf 14027448519)) (lf 3244321)) (node (node (lf 88520954929289) (lf 8265006130714777223212) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 10738270240) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830104774) (lf 7674728333653995716650) (lf 135254830104774) (lf 135254830104774)) (lf 3252619)) (node (node (lf 53328528777241) (lf 131953475846196) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 792708308187611144) (lf 869299194036617376) (lf 869299194036617376)) (lf 61029942616135) (lf 918834388602028086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128656283328584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 123159933567072) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111478853827) (lf 936823496263729160) (lf 117111478853827) (lf 117111478853827)) (lf 57731273498697)) (node (node (lf 774704907479523460) (lf 981883685014241304) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416491657) (lf 8265096220299510841420) (lf 12416491657) (lf 12416491657)) (node (lf 114362699792520) (lf 81370840498196) (lf 114362699792520) (lf 114362699792520)) (lf 2023655)) (node (node (lf 99516339626131) (lf 8412535038512355262492) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 1080992568462671968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595529) (lf 855771896036704288) (lf 132505178595529) (lf 132505178595529)) (lf 3473717)) (node (node (lf 120409073868947) (lf 8855464070661142249516) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 5534689829625983565832) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 1071965575314260038) (lf 122060489244826) (lf 122060489244826)) (lf 918817895927611416))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 136355146842232) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 6272586616372495335436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071985919098699946)) (node (node (lf 1695919) (lf 1053952274168610840) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 126457528238156) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398212802) (lf 738672809240461334) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 128657491460124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 1080992568865325158) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609772716176) (lf 747687704002871332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3457353)) (node (node (lf 88521223397525) (lf 105565196386356) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 6051252706886319079432) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 909834882774548548) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1080949679992307723))) (node (node (node (lf 581639) (lf 1080989262411497483) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 1053968769527627840) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 765688908372852748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192058031)) (node (node (lf 10805715081) (lf 128657491427352) (lf 10805715081) (lf 10805715081)) (node (lf 1351104630041640972) (lf 8855464092651374805076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432077) (lf 936831192845123606) (lf 14027432077) (lf 14027432077)) (lf 3293455)) (node (node (lf 18143619768341) (lf 136349911810076) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167217918100) (lf 96766418878476) (lf 101167217918100) (lf 101167217918100)) (node (lf 117112149942421) (lf 891813892429758502) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 7231871349203642138632) (lf 1581121) (lf 1581121)) (lf 15772442787) (lf 11543085063))) (node (node (node (lf 7379382255801213173892) (lf 8412417942723020161048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 8412724213885960978504) (lf 11745419427) (lf 11745419427)) (node (lf 48933166948361) (lf 5903633724897170210836) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792259289136)) (node (node (lf 14161207443) (lf 1117021360649863192) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 15302606948) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 6272640670563140157472) (lf 14966972619) (lf 14966972619)) (lf 3211559)) (node (node (lf 6789122479188201341064) (lf 8265042159511796252716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100617327796375) (lf 12349423658) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830006422) (lf 7674728336952530599984) (lf 135254830006422) (lf 135254830006422)) (lf 3449251)) (node (node (lf 87045020344130017658339344) (lf 8412634131997808754742) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 909828288926007304) (lf 13624713411) (lf 13624713411)) (lf 1612349146718330918) (lf 109963646132296)))) (node (node (node (node (lf 1597573) (lf 954875280248963148) (lf 1597573) (lf 1597573)) (node (lf 7084274890716363292816) (lf 128657894359136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747322053) (lf 7453151215494289850380) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 9150395792063801491480) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96768164659336) (lf 116561923440716) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416455883) (lf 6493974572352735019030) (lf 120410416455883) (lf 120410416455883)) (lf 206716307046488)) (node (node (lf 99516339658901) (lf 8412580074508629049372) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724066449) (lf 891800693055733792) (lf 114912724066449) (lf 114912724066449)) (lf 3522871)) (node (node (lf 981886983818403986) (lf 126455380754476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622837) (lf 666607518621007880) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 114361558040656) (lf 15101321435) (lf 15101321435)) (lf 1035911486239457304))) (node (node (node (lf 11074084997) (lf 15705260043) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 16644522104) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 7231844329804901122060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1925293)) (node (node (lf 3288473613) (lf 8265060162915189489688) (lf 3288473613) (lf 3288473613)) (node (lf 129205167022243) (lf 131955086458956) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 6494019608349008805910) (lf 42336231399437) (lf 42336231399437)) (lf 3547567)) (node (node (lf 10256524826167014998022) (lf 9150593952646429409308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 8191120070829955956772) (lf 14295916691) (lf 14295916691)) (lf 3457357)) (node (node (lf 87971467575444) (lf 109963242962996) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691405487) (lf 828750301493461000) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313232) (lf 936857580050448454) (lf 15101313232) (lf 15101313232)) (lf 810742499986800684))) (node (node (node (lf 1630343) (lf 15301640203) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 136352327729216) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 792710507210866700) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317913796782)) (node (node (lf 14027071633) (lf 1053965468308340760) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 9150621005030519259220) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 720660608680460314) (lf 6376005711) (lf 6376005711)) (lf 3162395)) (node (node (lf 48930482233367) (lf 1053941280394346540) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 87970862596116) (lf 1499191) (lf 1499191)) (node (lf 117112082825364) (lf 1071957877524906022) (lf 117112082825364) (lf 117112082825364)) (lf 3506533)) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 7231889363602151653384) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 195720049893412) (lf 954862086109429812))) (node (node (node (lf 614411) (lf 85772107743256) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 8486529204579442917448) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 693635712381304852) (lf 57729796874249) (lf 57729796874249)) (lf 16174948529)) (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 131957100593264) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 6494019613846566944800) (lf 16040845519) (lf 16040845519)) (lf 3195179)) (node (node (lf 828750302635278472) (lf 112161729380396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 13154058308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1071953475720118320) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 88521357631641) (lf 15704965174) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161600707) (lf 1071957875511640072) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 131953878499339)))) (node (node (node (node (lf 1335443) (lf 1117004866834595916) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 128658162794596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853765) (lf 6124994649384040972300) (lf 117111478853765) (lf 117111478853765)) (lf 16040943819)) (node (node (lf 1302673) (lf 8412580072309605793816) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 9150593979034708475980) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 7674566193072293806102) (lf 120410416439491) (lf 120410416439491)) (lf 2040054)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174817457) (lf 9150621013826612281444) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 8781559994178788212768) (lf 123709085524113) (lf 123709085524113)) (lf 3440961)) (node (node (lf 18143888236557) (lf 131952938975276) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 828744803935240200) (lf 16711622809) (lf 16711622809)) (node (lf 15101321375) (lf 130854232637528) (lf 15101321375) (lf 15101321375)) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 1785863) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 1053958873922830400) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512067) (lf 720652912099065868) (lf 13490512067) (lf 13490512067)) (lf 1876173)) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 1053944579064422562) (lf 8412724220483030745172) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1495239061920055308) (lf 882806692101259286) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260681)) (node (node (lf 10268893331) (lf 8855464061865049227292) (lf 10268893331) (lf 10268893331)) (node (lf 20669964308) (lf 16644915320) (lf 20669964308) (lf 20669964308)) (node (lf 14698569923) (lf 792723700276658212) (lf 14698569923) (lf 14698569923)) (lf 3391829)) (node (node (lf 2214846491) (lf 8412670159695316156468) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 720650714149552136) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101198496) (lf 114356189331536) (lf 15101198496) (lf 15101198496)) (lf 954857688062918700))) (node (node (node (lf 9740205138888510980100) (lf 131957099724811) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 112163608428616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 936849886958714892) (lf 44535120453641) (lf 44535120453641)) (lf 1974385)) (node (node (lf 1812111379) (lf 8486529178191163850776) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 9150666041026793046100) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 891797394520850458) (lf 6375989319) (lf 6375989319)) (lf 3473693)) (node (node (lf 48930482233353) (lf 100067101294636) (lf 48930482233353) (lf 48930482233353)) (node (lf 170428463505430) (lf 93468823470106) (lf 170428463505430) (lf 170428463505430)) (node (lf 14161600663) (lf 792726998811541546) (lf 14161600663) (lf 14161600663)) (lf 3285391)) (node (node (lf 14966579351) (lf 1080992565509881908) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 765686710423339016) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469) (lf 1116991672695062580))) (node (node (node (lf 81000833945388945089052676) (lf 7822194189957278826520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 8855473093253559795784) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 828752501322055700) (lf 114912455614661) (lf 114912455614661)) (lf 2023603)) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 16644784248) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 8781442900588476366880) (lf 53331750395977) (lf 53331750395977)) (lf 3506477)) (node (node (lf 1270031589404983306) (lf 9150539918246993887276) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639157) (lf 852056) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769417) (lf 104465953521726) (lf 66526963769417) (lf 66526963769417)) (lf 83571943604235)) (node (node (lf 123705863954585) (lf 1117002671233892424) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 7674728314962298044424) (lf 1613893) (lf 1613893)) (lf 1108016365720846534) (lf 954868683179196480))))) (node (node (node (node (node (lf 548869) (lf 119860190306376) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 13691732044) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 891787498916200456) (lf 55531042054213) (lf 55531042054213)) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 9150359763266782461976) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508041) (lf 9150666034429723279432) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 101165002588180) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712130791)) (node (node (lf 86321931657363) (lf 8855247889082935050268) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 8855473106447699329120) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 101165807894560) (lf 114912858317001) (lf 114912858317001)) (lf 3309873)) (node (node (lf 120409073885339) (lf 9150593961442522431532) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 7674476113383164837896) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 936857586492899398) (lf 122610245066907) (lf 122610245066907)) (lf 819738704125280280))) (node (node (node (lf 872488965) (lf 128657088217099) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1080990366889279590) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 675616916899020812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407411962027)) (node (node (lf 1695879) (lf 981894680130682904) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 125358016593996) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576194228418) (lf 6272631657866327261206) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 8855392004271011168284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 9150666049822886068324) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 1071944679627227168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211591)) (node (node (lf 1279039888305635340) (lf 1116994974249844788) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155454618) (lf 5903651732698609958920) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332689952801) (lf 7674737355146901635140) (lf 53332689952801) (lf 53332689952801)) (lf 954848888546885643))) (node (node (node (lf 73735) (lf 1035953267681312868) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 123158187999296) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 7674584201973245181964) (lf 13893165251) (lf 13893165251)) (lf 1648378493358686254)) (node (node (lf 10805715085) (lf 8855392002071987912728) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 101165136936982) (lf 13758980237) (lf 13758980237)) (lf 3162383)) (node (node (lf 12282224791) (lf 15704752156) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 90169349013516) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522401300) (lf 7674728330355460833316) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3408225)) (node (node (lf 6375596059) (lf 128657491656756) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 828752500516749320) (lf 864796144299262110) (lf 864796144299262110)) (lf 15504007363) (lf 128654403534859))) (node (node (node (lf 10268844169) (lf 16644104312) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 116561655005256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 891789697939456012) (lf 57729796874309) (lf 57729796874309)) (lf 1657386792662138960)) (node (node (lf 14161191059) (lf 8855473066865280729112) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1035953273251348580) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 828752502127362080) (lf 14966989007) (lf 14966989007)) (lf 3277089)) (node (node (lf 88520954912905) (lf 1053947877464211500) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 12349374500) (lf 105015777091735) (lf 105015777091735)) (node (lf 122059885166742) (lf 93465468403754) (lf 122059885166742) (lf 122059885166742)) (lf 3375481)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115221553312) (lf 855785093397463048) (lf 106115221553312) (lf 106115221553312)) (lf 61029942616103) (lf 128655075369014)))) (node (node (node (node (lf 1106053) (lf 1080973870792310856) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 125358956822628) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571876035) (lf 999873890375893000) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642343)) (node (node (lf 918820095555379332) (lf 8264952076524132401176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589961) (lf 8412670172889455689804) (lf 12416589961) (lf 12416589961)) (node (lf 114362699776136) (lf 828747003898052630) (lf 114362699776136) (lf 114362699776136)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 128655343976476) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 1117021365481701472) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353743) (lf 855771897110446112) (lf 132506252353743) (lf 132506252353743)) (lf 3506485)) (node (node (lf 837756402579759250) (lf 9150611975841031946284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703129) (lf 5903624711100845686792) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489179290) (lf 936859785516154954) (lf 122060489179290) (lf 122060489179290)) (lf 954846692946640920))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 1917114) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 7453178237092054122508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974507)) (node (node (lf 927837191354318982) (lf 9150485864056349065240) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 1080992567120494668) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 6272640665065582018582) (lf 1679437) (lf 1679437)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 14631010332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1117021365884354662) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 7231889378995314442276) (lf 1745107) (lf 1745107)) (lf 3162443)) (node (node (lf 88521223397517) (lf 7822320306140008218676) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179870104141854) (lf 6125039683181291503624) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1585320401457250336) (lf 936856480538820676) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1117018060974129252) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 126456722931776) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 765688909446594572) (lf 1646665) (lf 1646665)) (lf 131407411994831)) (node (node (lf 11879456905) (lf 14630977560) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510409228) (lf 9150611997831264501844) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758931085) (lf 82470352125974) (lf 13758931085) (lf 13758931085)) (lf 3162391)) (node (node (lf 13745439023113) (lf 7822230229749414133804) (lf 13745439023113) (lf 13745439023113)) (node (lf 828761849185206420) (lf 12349177868) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295908548) (lf 936849888703545382) (lf 14295908548) (lf 14295908548)) (lf 3391845)) (node (node (lf 10805829783) (lf 8486529193584326639668) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 7674593206973476683784) (lf 35738356162593) (lf 35738356162593)) (lf 8634112179769926238370) (lf 11543830572))) (node (node (node (lf 106507) (lf 1053928084912439320) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 1053965471529566280) (lf 12282290339) (lf 12282290339)) (node (lf 57729259970569) (lf 828744804740546580) (lf 57729259970569) (lf 57729259970569)) (lf 16175194321)) (node (node (lf 12013756563) (lf 15704719384) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 128658297274470) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 828753601639006240) (lf 16040714443) (lf 16040714443)) (lf 3227943)) (node (node (lf 720660063086346376) (lf 9150485875051465343020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 1507416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 882802289893998640) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3473785)) (node (node (lf 87046200935750735069642768) (lf 8412724203990356328502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 936849886690279432) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 125356808921188)))) (node (node (node (node (lf 1204359) (lf 1026932874287022156) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 1117015865373425760) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840344261) (lf 666609716570521612) (lf 125907840344261) (lf 125907840344261)) (lf 62129454227529)) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (node (lf 101166211170440) (lf 128657491853388) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410282221763) (lf 828750302432985110) (lf 120410282221763) (lf 120410282221763)) (lf 25233924200)) (node (node (lf 117108525703317) (lf 1053947876390469660) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 136354475212896) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 891800694129475616) (lf 132506252353741) (lf 132506252353741)) (lf 3162431)) (node (node (lf 981886983952621714) (lf 1117021361992040492) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 5903633718300100444168) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195727) (lf 114361558171728) (lf 123710025195727) (lf 123710025195727)) (lf 128653062103064))) (node (node (node (lf 13221568645) (lf 131956026171504) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 1053952276852965440) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974501)) (node (node (lf 5435957261) (lf 8412634115505134338072) (lf 5435957261) (lf 5435957261)) (node (lf 837765199746654370) (lf 136353133035596) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388872717) (lf 792716003695263766) (lf 44535388872717) (lf 44535388872717)) (lf 3178761)) (node (node (lf 10256632915856673923078) (lf 123155772080156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 6863008549520194945170) (lf 136354877866086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794259) (lf 765702103586127908) (lf 1794259) (lf 1794259)) (lf 3490125)) (node (node (lf 87971467575436) (lf 8412634130898297126964) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405471) (lf 7010483398720960593928) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313184) (lf 936857581124190278) (lf 15101313184) (lf 15101313184)) (lf 102266124468235))) (node (node (node (lf 1122313) (lf 1080990363466727526) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 8265060189303468556360) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 855785093665898508) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317913600174)) (node (node (lf 14027202705) (lf 8855446045267516456984) (lf 14027202705) (lf 14027202705)) (node (lf 11879686285) (lf 126458065109076) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 6272631660065350516762) (lf 7449747535) (lf 7449747535)) (lf 3195163)) (node (node (lf 48929945346057) (lf 98967589650476) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 12349243412) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295793812) (lf 7674728331454972461094) (lf 14295793812) (lf 14295793812)) (lf 3539301)) (node (node (lf 12819095707) (lf 8855473082258443518004) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 7305676339897124077576) (lf 175926222913568) (lf 175926222913568)) (lf 1603338648727093284) (lf 119858848129076))) (node (node (node (lf 1155085) (lf 6641602569237720039448) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 8855464086054305038408) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 828750302298767380) (lf 57730333745161) (lf 57730333745161)) (lf 132507124760752)) (node (node (lf 29138736029715) (lf 6641602571436743295004) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 136355147104376) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 7674638256163890004000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3309867)) (node (node (lf 828750302635262088) (lf 8265096202707324796972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 13154189380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 891817192172601406) (lf 66526426865737) (lf 66526426865737)) (lf 3219847)) (node (node (lf 106113677910173) (lf 128655746875456) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 855758701897170952) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 136351925198968)))) (node (node (node (node (lf 1597587) (lf 1008922871206674443) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 1080989267377651812) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125907571875973) (lf 6272568601973985820684) (lf 125907571875973) (lf 125907571875973)) (lf 16040943787)) (node (node (lf 1433745) (lf 1053947876122034200) (lf 1433745) (lf 1433745)) (node (lf 10994466657705893576714) (lf 123158993305676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129206509461699) (lf 720658409657204758) (lf 129206509461699) (lf 129206509461699)) (lf 16712122552)) (node (node (lf 99516339626117) (lf 1053954473460334620) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 126459138850916) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 936836690403262496) (lf 132505178546321) (lf 132505178546321)) (lf 3506497)) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 7010438362724686807048) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967070927) (lf 130854232637544) (lf 14967070927) (lf 14967070927)) (lf 774704900767711243))) (node (node (node (lf 11074183301) (lf 1785867) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 128657491755072) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 720652913172807692) (lf 127007083520195) (lf 127007083520195)) (lf 1876141)) (node (node (lf 3288604689) (lf 8265096191712208519192) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 8486511196778003169364) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 891813891356016662) (lf 114912724082885) (lf 114912724082885)) (lf 3178765)) (node (node (lf 100615985504407) (lf 125354795368476) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347742228) (lf 136355548954736) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569875) (lf 792723701350400036) (lf 14698569875) (lf 14698569875)) (lf 3490133)) (node (node (lf 2214846487) (lf 8855392017465150701620) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 8781370829800298774536) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 1071971067906162768) (lf 15504023779) (lf 15504023779)) (lf 954857684640038923))) (node (node (node (lf 9740205143286557491204) (lf 136355146424440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 8265096218100487585864) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 101164465717260) (lf 57730333745223) (lf 57730333745223)) (lf 62129856913489)) (node (node (lf 1812127763) (lf 1053967667331629080) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 891797395594592282) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 88520954929301) (lf 128655344107564) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091763) (lf 111061009776666) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716423) (lf 792726999885283370) (lf 16577716423) (lf 16577716423)) (lf 3441009)) (node (node (lf 14966841503) (lf 1117021362528911412) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 7231916385199915925512) (lf 106115624272048) (lf 106115624272048)) (lf 15369543845) (lf 12080701492))) (node (node (node (lf 81000834017446539126980612) (lf 8264916047727113371672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 9150620998433449492552) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 738671709728833556) (lf 110514274869385) (lf 110514274869385)) (lf 1859795)) (node (node (lf 29138736029701) (lf 8264916049926136627228) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040583343) (lf 1053967672163467360) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 882806692772347936) (lf 62127843418185) (lf 62127843418185)) (lf 3522861)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107974297) (lf 5903588682303826657288) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 891820490707484740) (lf 53332287234073) (lf 53332287234073)) (lf 702645113813434392)) (node (node (lf 123708011454623) (lf 13423296584) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 882780299661443080) (lf 55530236715075) (lf 55530236715075)) (lf 1108016365720846502) (lf 128655745875979))))) (node (node (node (node (node (lf 548883) (lf 1026930675263766600) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 128657089052756) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 891787499989942280) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243941)) (node (node (lf 112711552835717) (lf 94568200896536) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589989) (lf 131954818023496) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 101165002719252) (lf 936859236700815496) (lf 936859236700815496)) (lf 2040055)) (node (node (lf 99516071190675) (lf 9150395794262824747036) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 9150621011627589025888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 101165808025632) (lf 123709085573325) (lf 123709085573325)) (lf 3391797)) (node (node (lf 120407194820755) (lf 123156845821996) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 630578720528236552) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 108863999901766) (lf 122610245001371) (lf 122610245001371)) (lf 102264783036440))) (node (node (node (lf 1409359877) (lf 1080980467862077524) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 15436562534) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 8781325796003048243212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407411765419)) (node (node (lf 1433759) (lf 8265042148516679974936) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 8855473095452583051340) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173398221003) (lf 6493992586751244533782) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 9150539909450900865052) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 131956697071716) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 7231871364596804927524) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3260743)) (node (node (lf 1279038238836817932) (lf 12483723316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155389082) (lf 693629115311538184) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287299617) (lf 891820484265033796) (lf 53332287299617) (lf 53332287299617)) (lf 1026906483658555403))) (node (node (node (lf 188423) (lf 128658162089995) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 1053967670015983680) (lf 12148056227) (lf 12148056227)) (node (lf 15503777987) (lf 738667310608580620) (lf 15503777987) (lf 15503777987)) (lf 132507192090855)) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458404) (lf 8486529211176512684116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 855766398478565398) (lf 14027432133) (lf 14027432133)) (lf 3211535)) (node (node (lf 6715326495144419672198) (lf 9150666010240467468316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 91268860657676) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681532436) (lf 90166933520420) (lf 186922681532436) (lf 186922681532436)) (lf 3440993)) (node (node (lf 6375596055) (lf 14631206964) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 738665111585325064) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007331) (lf 1080958476085461003))) (node (node (node (lf 13490069641) (lf 6346382606463792283672) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 128657491820616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 891789699013197836) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792662138928)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 128658163056740) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 738678305724858400) (lf 16040730831) (lf 16040730831)) (lf 3227941)) (node (node (lf 101715631349909) (lf 105564659515436) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 111061680865316) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830104726) (lf 101166881636400) (lf 135254830104726) (lf 135254830104726)) (lf 3408249)) (node (node (lf 53328528744465) (lf 8412580088802280210486) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 882806691161735176) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 1080963975187660854)))) (node (node (node (node (lf 1204357) (lf 1117002667811340360) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 15705260218) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289283) (lf 74773770731528) (lf 117111747289283) (lf 117111747289283)) (lf 62129454243913)) (node (node (lf 918828891648401540) (lf 8412526029114077249560) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 828759099600830600) (lf 1053958874728136780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 6051252714582900473878) (lf 1663051) (lf 1663051)) (lf 2023607)) (node (node (lf 117110136283283) (lf 1116994972639232028) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 15705309280) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 882793494874718240) (lf 123709085556937) (lf 123709085556937)) (lf 3522869)) (node (node (lf 981871590655615122) (lf 125355869110316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184565) (lf 828743704423596040) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 111063023157322) (lf 120410617757850) (lf 120410617757850)) (lf 1008889888475185176))) (node (node (node (lf 9463472261) (lf 123159932829707) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 1117024661466447984) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 693631314334793740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925349)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 15705145420) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 828753600967917590) (lf 44535388921925) (lf 44535388921925)) (lf 3482023)) (node (node (lf 7822230220957885309060) (lf 8412724189696705167388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 15705358438) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 7453250307880231714852) (lf 14698586323) (lf 14698586323)) (lf 3391821)) (node (node (lf 86322065875085) (lf 8265042163909842763828) (lf 86322065875085) (lf 86322065875085)) (node (lf 1432179319744348190) (lf 6272613635771236352008) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401054597152) (lf 936856481612562500) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 10470088732))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 15705047104) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7674638245168773726220) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799)) (node (node (lf 14026940553) (lf 8412724187497681911832) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 125358553464916) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 7453205266386399789082) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227927)) (node (node (lf 48929945346069) (lf 981883686356418604) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517749035156) (lf 111060070252556) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295908500) (lf 101166210547750) (lf 14295908500) (lf 14295908500)) (lf 3424613)) (node (node (lf 12819112095) (lf 8855464075059188760628) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 747672310840082440) (lf 175926223028272) (lf 175926223028272)) (lf 1876069) (lf 11543085067))) (node (node (node (lf 221195) (lf 8855139800492854706200) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 9150593976835685220424) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 675621313871790100) (lf 57730333810761) (lf 57730333810761)) (lf 16175194289)) (node (node (lf 14161240211) (lf 9150666008041444212760) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 1080990369036763238) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 747685504979615776) (lf 14966972615) (lf 14966972615)) (lf 3309863)) (node (node (lf 828750302635278484) (lf 109962706092076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 1507432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 936845485422542896) (lf 53332287332425) (lf 53332287332425)) (lf 3506553)) (node (node (lf 87046201075363972919820312) (lf 8855464076158700388406) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15235326147) (lf 101164197281800) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 125356808634379)))) (node (node (node (node (lf 1335431) (lf 1026932871938015243) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773784) (lf 15033909344) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713432342661) (lf 5903633720499123699724) (lf 112713432342661) (lf 112713432342661)) (lf 66527500738633)) (node (node (lf 81605370723245044590002182) (lf 128655343943704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 14631403596) (lf 101166882275464) (lf 101166882275464)) (node (lf 129206375243971) (lf 7010483406417541988374) (lf 129206375243971) (lf 129206375243971)) (lf 25233924184)) (node (node (lf 99516071190661) (lf 9150449837458353291292) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686289) (lf 1053968771943546980) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 7674755349754201849888) (lf 123709085556881) (lf 123709085556881)) (lf 3309887)) (node (node (lf 1286173) (lf 15704883244) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 6051207670890045292552) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 1071971072872398928) (lf 123710025195679) (lf 123710025195679)) (lf 1080947482513244184))) (node (node (node (lf 10000375941) (lf 131956025982987) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1053954475876253760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 7453205258689818394636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974477)) (node (node (lf 2214731785) (lf 8855355973274968883224) (lf 2214731785) (lf 2214731785)) (node (lf 1053937981860438178) (lf 128657491918932) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1495239061920104460) (lf 792716004769005590) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 8486529180390187106332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 1117024664687673456) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 7231916400593078714404) (lf 1728707) (lf 1728707)) (lf 3539277)) (node (node (lf 86321998758028) (lf 112162266251316) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372719) (lf 7674566185375712411656) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709957996704) (lf 108858631192646) (lf 123709957996704) (lf 123709957996704)) (lf 900814492534374444))) (node (node (node (lf 9739988966106397196292) (lf 1117019160485757030) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1053954476413124680) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852103) (lf 882806691430170636) (lf 48933703852103) (lf 48933703852103)) (lf 1080995317645164718)) (node (node (lf 7674638256168252833928) (lf 9150593950447406153752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611185293) (lf 1080992567657365588) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 7453250302382673575962) (lf 5302214727) (lf 5302214727)) (lf 3391773)) (node (node (lf 18143619751945) (lf 7084369473998944649260) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973036613654) (lf 114359142055956) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14967005383) (lf 936839988938145830) (lf 14967005383) (lf 14967005383)) (lf 3457383)) (node (node (lf 14966579355) (lf 9150620987438333214772) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 7674611221371986198536) (lf 106115691389089) (lf 106115691389089)) (lf 195719848296484) (lf 1026919680147488820))) (node (node (node (lf 42334217805837) (lf 7084324427007554584600) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 9150611991234194735176) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877828) (lf 720657310145576980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2023651)) (node (node (lf 46732801122323) (lf 7084324429206577840156) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 1917146) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 792721501253402656) (lf 1712209) (lf 1712209)) (lf 3440941)) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 13959364688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 104465953390654) (lf 48933972287513) (lf 48933972287513)) (lf 3416479)) (node (node (lf 123705863954589) (lf 12886425664) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 855758702970912776) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 1523847)))) (node (node (node (node (lf 1597603) (lf 1026937272333533268) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1117018064396681316) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 6493929530858903093260) (lf 125908377247941) (lf 125908377247941)) (lf 15772442827)) (node (node (lf 1695889) (lf 9150449835259330035736) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 8486529206778466173004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 720658410730946582) (lf 129207314800843) (lf 129207314800843)) (lf 16712122552)) (node (node (lf 117108525670533) (lf 112160655638556) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607889) (lf 1080992568731107428) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 8781587015776552484896) (lf 132506252353681) (lf 132506252353681)) (lf 3522881)) (node (node (lf 18143888187405) (lf 8412535051706494795828) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 7231799291609604079624) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 882809986475393086) (lf 14967070879) (lf 14967070879)) (lf 810733703893778460))) (node (node (node (lf 13221666949) (lf 1026943867054456843) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 8412724209487914467392) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 8781370831999322030092) (lf 13893181639) (lf 13893181639)) (lf 1679533)) (node (node (lf 5436088337) (lf 8412670144302153367576) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131685) (lf 1053965472334872660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 909828289865531414) (lf 14027432139) (lf 14027432139)) (lf 3195149)) (node (node (lf 10671562903) (lf 8855473069064303984668) (lf 10671562903) (lf 10671562903)) (node (lf 169328347742228) (lf 76974940848136) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 936849888569327652) (lf 1744981) (lf 1744981)) (lf 3539285)) (node (node (lf 4228128799) (lf 9150539922645040398388) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 6125057697579801018376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 1071971067906293840) (lf 15772459235) (lf 15772459235)) (lf 1008900880973791243))) (node (node (node (lf 9740205143287027277830) (lf 1916939) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 8412670170690432434248) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 101164465848332) (lf 48933166964745) (lf 48933166964745)) (lf 62129856913457)) (node (node (lf 10134659219) (lf 8855464059666025971736) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 6125057710773940551712) (lf 7449862223) (lf 7449862223)) (lf 3522845)) (node (node (lf 84122774184073) (lf 1116994973712973868) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 12349341728) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 101166478983210) (lf 14966907031) (lf 14966907031)) (lf 3457393)) (node (node (lf 1318945) (lf 15704948788) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 7674638242969750470664) (lf 106115624272032) (lf 106115624272032)) (lf 125909249589412) (lf 12080021515))) (node (node (node (lf 95118293082253) (lf 8412490000317058220056) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 126457259802696) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 855785094202769428) (lf 114912455614601) (lf 114912455614601)) (lf 1859763)) (node (node (lf 46732801155093) (lf 1053936881274028060) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 8855464099248444571744) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 891813892027105312) (lf 62128917192781) (lf 62128917192781)) (lf 3178801)) (node (node (lf 120407194837147) (lf 128657491591212) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 6493884492663606050824) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769369) (lf 909834889216999492) (lf 66526963769369) (lf 66526963769369)) (lf 702645106632753163)) (node (node (lf 88521223381137) (lf 119860459159628) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412128323) (lf 8191237149027105013768) (lf 46734412128323) (lf 46734412128323)) (lf 1071983720075411622) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p27070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7747454dfb83ba37ea760c127025e038c1a44ebf8a5a1c4a75ec0b30855393e012819b1c9d3aee2798eae9bf70bf46fd4e5b8b8618020f6ce5b03d93ae625a807a9d6f138c2914eb587d2109a759c01f08513ac623f856a8a07025c2814eaf85fa195a756c01b04b53aae085824700413aa6115825a9d4f13c4746c3e908950a8e35a86f1054538260ec877781be051a3bac1c301ba04ca3b9c2fd078d1dae00d80e90696096a3b1c3e908511d8606484c9011d1d6e1f4842a853b01e4361829c81670fbc1f68682809702cc01582c500951d5e06985228ea31a3c1bb43758d1e0dba1b6c36d0cf60dd2380ce59086904de06e8136809701b43804005809600122b2c5650acd1d3e0298e8c80fb01b403e429f85c60a7a3a5c4711c11016e022805a80af011402b405d808a017202cc04500b1098e0248262854301c4150417980de05e20bdc06f02f510d6025843480f301b403c4433809610ca21bc04b086d099e024826684d301241344137808e04da099c047026504d60238134892301cc248407b80da01ea151c07105451cbe3b5874e8e5b1ddc39746d78eee1b5a005c76300151b9e3b186e6812f1dcc04b47218ee61cb238fc7210e3d1c3e390870e8dfb1c8437e46df8e421b7a3a4c74b0e911cf63a5873c8e6b1d2c39a46dd8e961b723a0c7610ead1cce3b087328e571d8439547198ec21d42372c7190e811aa63ad86e48d4f1dd4353400b8d52002a353c6a70015393e05b80451c9d3a96343869e9bb7033c6ed4df181a637c213cc05104f1112e029844a828f013c0a3406b809a01aa73cc1611cf139d6342869a9b8701446e14e4f9cea015a0aec1cd009e05747274ea38b92008237cc7610df13a862d08e9f8a6a163a3a1c0d30a491c5e3a187169d3b1af4369c7730da53a6e03680b3058a00ac03c4e99803a10b274bc1d71d153a5607080209d2704e40784e91888615a26efc0351bbd3a3e17b865884cb01241324e8d81aa138c0564e8b81aa3a2627280ac9d0f0c3c0564e85862202b2741c7230d693a061c2836e9cff0bac0564e7d81a2085239cc05105da02b2362c0d10b7501f6012807c8a071ce428140978d8a025a73dc6b90e05017e022805e9cf3037c1b246c78d8e025a73bce6f07a939d672d81ea9ce71ae436046f585de0f1214ec07105391b0e37a87430d851bae06382d30dd539c610785ba9cdf1da438d4e6d9cda03e407f89229cdb230c080886c8d631ac439e4e6b8a5616aa3b4c76b0ed11b2e36580968e771ddc39d4e6984f60dba733c20907c139960ea83c89cc718246e84e6187ca39060628e409cbf0f240e783e49cbb13cc2d046ad81861ab21b2c04f03b20d940a346f18ee61bc2376c7630dd9396e37186b98ec61ae272bc15103d5391605483c89c670ce4702ce330d291bce0188e048d7f1dd435f46ef9c8a0c22375c03901150a7e03880490446395c14f86eb0eea1bca374c20907c91ab6017808a8d4b00bc01881b6800b1ba437786a50d5a1ad4394800500b5396637787430e51395e11182648e0301e418386bf0eea1c0272ac4e101591b3e3b186ce8e0b1ab43824005800a10d2720c1b11c811b363b986cc9c87015c04b8e430d69394e23d84289ca30be41b946d58eea1b52391c7730e451b861ec83c48d931b840f646ab812e1b2435586cf0265393e06f81469c9b02f47234e4b8d5a1bba15cc2f50571392607381949c8f0c1c722c0970dfe390e3b986c49c8300dc0454e3f81361d7e04e83c88d5f1abc3af43c384aa2aa21e0c3c3014e0f02389c4130a991ace35987129c7b08bc11886828d631ac43b74e3b80ca05ca71cc1e30b5538de0a083729c6b18443494e338ece1c1e3bb87069c630c8c1a54e2f845600823bcc52d0242153a388c7790e2138b62968e2b822a153a714c0690915389e192811b0695389610485ba9c470e941d38331056d388670f86828e131b6418fc76b0e110c4e18f83130159387e00d801d0b99020604082070369387611a82f7056d386e10280810369386617a82b49c2f0bcc15b452b8ed21dac3a345218a42027c2954e15801e007421342298452089c1d44e13874a0ea41138e1185ea0ada6f4c3f11bd112ae27483f109552aa61c58348954f0574550c0df02492a7e54f8aa10c0e184c5544aa1956218245534a9f95462a843068a9e9c1f383c60484591809383e7048c0b08ba300a706c09b013e168238ac7730e29382e04f80a9042938262378457180d381e029868b0895381602680cb02ca01aa701c325069138060e885a09bff0294010422b845208ac34145658d16159402984e9089537f6343869a9bf713cc0564df98cee19f42b34df78d0a1a820b1c0cb039a058c10a4df582ba37ce06f8126843b02640508218842f087404d82169be316c46f7c4e50a5137b605382189bd70bc432b4de989d2128a2b5c56b0cf215926f3c4e50a52026c2d04de58ace15943458de29bbb0fac6ee4de389c6014c23d83e90895376e2718dda9bc307442d884e50b41377e02680cf090201aa6eec4bd09c2128a6edc47f0a51376629b85390d020d246ebc259049600826eac57f0d2d374e11682b49ba31a546e7c5d31b9b1d9c3a6c7770e99372e3408679070a09d41b945098a12146c0564dc981de063a6e3c5310a6600826e2c3050cd5370e11682f304f12a6e27e85011535) (q (ReplayFast.packedGroup 6 0x36d282cc7670e76152282bc6b10d25415633e86770ad1414e026829299fb20a4301c68b207917fe30186770bfd32ee65d815119f9414623684551b11413e22a8d80a09b403434c504b8032003431b863508514126735869889230f9c24850478f921f6c11f884ca08b1d9c38383389df308fc2ec40099afa2fa2001c00900063be2819c04f009a40ca6bec45b08ce35f21c1c68907061a723c7c78f0a021e5a821c053009a122a820cf5b0ba540fe73d8308a07302940508053009e40e42d04cb199522f1c0a88ce6979f0144027804d179e32c40a88ceea07b014c027903b8a5a15a281cc5350ad140de5f78153173540ce63a9033171e013c026903582962e6a819c04f18ea01345d94c7598ea05440ab8c6c98eb31d40a68c94a06318dc291502f8d121a72816c00d002e18ec31f825a9d7306140d94d0d85fe0a4a3d1c3551a191e7e3cf87a29d3b0144027832306e50996027804d19822fb40a88d02838b16f43004005800a09920cec67d0d0208da0bcc32b074902d605a81c5033a3ae474e8178a057087c814c2e704c9409e01780c300d537fe6ff844aa04b13c422550238c9a170c2fd458587d6128a0bcc0db033a05e20e1c585032904de0e18136a043011c0e386caa03f14dc1fb8682a03b00fc2458428a037124c779501983d23c5c34c50178b663e4c28450159e2a16da809c37f07bd4046808901310d603fc490501381f2040445f5011911e240c07d89baa01f013c026820f02d91e8e3be878d02021e0a3cfd00f0f3e03fc3d1500f81f603e43e9500d9eaa1d9a805c52d20131a3c34150078a6210a239fc689070e1a7a2a2c5450e7e4016387833ca0071a3c2b3500186fa38c27ffc4030c2e17427fec4051ea93fee0da81b3006e023a7fcc7350ea53fde34785629feb0ca4087834e881b103420e80209d33003c74c4ff38076024a7adcf5b0ea93fc612683509fdf110c3004fed883212227f5c069053135a66b08c5f058235a27f4c0f30a85393e0dd8e4e9fcf08fc19e4fe5841e0f927f1c50f0b753f8620385d09fbf01a47eec44309113f6e2bc8fd981fe3f527ebc1011fab0cec3878fd38ee21a5a7e8c7450b553f3e38c870a9f9b03e419d4fcb872a0e2c0924e918d163a427e4c33b0e1e1cfa7e3c52f0b1d3f161cd86a29f871abc3324efb804a135c77d4fc182ba0f7a359c35b0d2e1acc3b84fbf85120f927decf290a853eee10083de9f731ac42a14dcf9b9e1a4a7dbc19d18753ed601d808e846708cc11a86829f671a0c11a83a89f63035429344d989b20f9c2f484369f5f087c1214fad822e0d427d5c0d11f53073c0564fa781a2074405642cf85d60b3c11382b49f4b00cc0354a7b8c2e184c53d4a758c1a18443048a749f4716044614fa18bd236da7cfc6130bb237366e686949f3b14dc2ae83f50d053e6e21d80209f27013c7c948159f36200420288149f37101c20088069f33199c7cbc6af0ed93e56315863109453e4e029856a994708846514f91804a3e3e258807a9f1b00f409545f78bee09e206ec1c301ba05e26f4c2f5015912ae25586311bd13e2e07681948d57011c3554f89808200827c3c5c50d1a1a0a7c2c09f013a19527c1c4dd0bc610d27afc4e91ebd3e0603b84bb0db6069a7bfc3c5073e3b1a16ac2d51efb031c0474f7b863e1c6a7bcc3b106560e8a044c08903713dde17783c89eeb3dd41f24deb89e637aa217c20f085d3dd676185ba9ee71d342e94f71862a0f927b7c3970d453db6089834a9ed709341a44f6982360e341a5412f81c20632094c12f001e04a27b3c52f0e253d9617a83c69ec716542524f618a5e15327afc3f1089510be2dd85b507ca3b0c1ef4425884a004c2174f5d8192023a7adc70f06713d66297854e9eaf12647734f558e9a17427a9c52f0aa53d461c683509e9f02247a6c185036d3d2e347856c9e931a3c1b84f478a5a15427a2c4190aa93d0e12a83509e8301a40ba4f3f8a3216ea79ec52d0a9d3cee347814106e13ce615583a89e6f08241ef4f3589321622799c3fb0a993cc634781410acd3cbe0c2858a9e5b14ac34b4f2b80d21232794c73d0ede1a5a793c31b07c93c963b386968e8b1d1439d85429e4707a42d74f21823e154a78fc4f70b5d3c7629785889e37061478cc5350b153c5e73783d09e2b081c0fb80ac9e2704841a74f1184aa0d22787c3ab07a13c3611382b69e1701cc0368f0a8db33c1436c4f0b89fe12da784c06f00da3c1e0f281a49e0b1da434b4f0389ca3c0628f80ac9ccb0bd41d08e648e6701bc039806d034212dc36dc7330db53bfe70d80ac9dfb00ec0464ec981a63b22627c0bb016202e46274efb87ce118477cc4351d073a0c02d4ef783a2034c7444ef5805e0232779c59d0a6a1622778c1d301ce0632777c5851b913bb604f809d1d5e170c32a4eeb81da0c940c64ee982c2051a773c5350b261622171c175028d0a7607081cb03560632111c2e304460a72751c0ab0a49396e32b8e5b0ca917ce2e58ea28bdb17b42f986829dcb00f414a4ee38b9a1a0a770c2ef06413b7e1fa83f30d053b76271844a9db714b42a64ed986460d2276bc04f03b202b276ac5b104353b4e02c8e7300f53b460b081249d9f076c0a346c98d9a1b22763cec707893b36058802500ad3b2e06886730a493b262d882189d8f0f1c19583a89d8b0ed40564ec385de) (ReplayFast.packedGroup 6 0x15bc2b88a76905b10147cf48258ece1a4a410c1e311351c26384833e8a8b04042a247a1980e1e82405cc0710150bce6038802845b08b417982ba903b04047e485488ffb072c10c47f985ee19523f9c56f0ae226c23f8c60720811fbe2bf901885c7076c17147df84a63aaa3b5c0df0ed51f1e834905e8f8b182453d47bf85de3eaa3dec1d71dd11ee60eb8c2e87330e6434f47ab8c0e174a2fbc2fb0bed1dce0ee87728f4f0744764473587163d0a03ec0b100f91bee19283a281df075c07746df8226400236ec3991d4918960eb8eee8b4b189470e41a585e6374a0d0c7370f4e023a039c07300da06945a781a50dbe18b40d0862f10961f7c3dc807300e218cc3e3823f0fe612b403785a519ae34bc01c8093030a20da2d2c1a50dbe18b40d0862f10961f7c03986330f8e08fc3f982b30b4a2d9a0d2c6df00da01c43118b490dbe188c31681a10c5e212c3ef80710c661f1c11f87f300de069441b858719aa08a42d2c03904b50696039806d0f7201c43e382cb0df61cd425b84f70fe61b7425685b30f7e06943bf8836834b01bc03680710f56024c0d280390b4a34ca3dac4a7094a14bc3d8c3eb0aa51ea614686748f4f004400982b7015612923d2c5e900051e760c2858c8eff06142c5868107511cde04e809f056e007c25246df83421f7c3dc807300da01c442d86df0c6a211c11f82cb0dee1bec18f8735097220cc1fd8407104a14bc84d47338e120cea36fc85b0c721f1236dc4ff0b5106863ef81a10f721b7c42f86330c5e01bc039806d0db6075c777879d09720fec3bf86fb0dba1ec442981a7080e03cc2a9882c8dbf217c36d883d030a1fe236dc06f00e601c45ae862316b506863ef81a10db61b7c3dc807300da1ccc78584b70f4e1efa399c7370dfa1cca36dc7b900e601b43d286db096e1e9e27b85b28db71b6c31786330f391e9636d862f0c661ee43df8f0b0f3b1cdc37e877e8db71ee43d487fd0f3a1efc78586db1e111e763dc806f00e601b42d985b509ee077c25b86db03491b7e78d883c83431f7c3dc81a10f7e3c2c39b86fd0dbd1cce39986330fe11cce3f8862f0e651b7e36f885f0c5e1dfe03680710f9e1ef4429473380da01c43f787bd0f691b7e319885e83431f7c3dc806f00e601b42d985b509ee077c06981fd0412083c25b87370dbe1ccc3d281a1034a1ea20d0c07300da1ee427b84b70e6e1bf436f84ad00de01c4319862f01221dfc07981a10f4e1e743dec23f05951dfe037807300da153c2aa8f591b9237746164733895a1f7c29f81290e6618cc04887bd01fe04043bf47bd80e601b40388c110c46304a399c7a91cda1cca3d2c7b900de01cc0368071104a18cc31787bd104208fc16586fb0dba1cd425b84f70b6e077c10481a50f491efe3dc807300da01c442086330c5e1efc41f823f05961bdc37d831f0e6a12e41fd8407103a20bc84dc55301e60cfa417c52f105d42663b48694903308242db4817830a42323dcc7b90c5e18ec40c47b98f72205c31888468f7342643dc86330c7e206284cc07100da08fc16586f7212f0c7c19c47b98f7218c43e2509586560dba849c5930b6542467fb815ca0db19fc3004f978cd63e5c34c505b8172000a7dbc68106e5383e19283a4800b0324048400380060012669c4f3163707742d04a7d807a04b250cc6130c1a28620ccc1991f6e334a307c6150c1e186458d4a7594ea383a3a5ca7518161d2c6074a75a0da416a539c6070c2a184c53e41c394ee29d453940ef81de070a77ac0c31de9423e01880df02be049a846c52f0b15422e0eb812ea1131a0c05990878b8e0082842c3a90791385e1168e169dd313ac2c385a086cb039c1b2436181be0d8477450838d1617ea329c22504f1194632880ab0ca54206304907fa01a1a52814c5e9205141f68398696a0f703cc79e50798c8e17fa617c587031d067e0518099072a0c820ccc19f033230ba82ec71920b93ebe0e3813284c70b1410f82dd009641e41e586c10dce1bb47d78263066e0d4c1ce5079858a01e2369c30507a9037636980dc83db06f405b81ec816b3cf43c6402d805a02d283bc05300a241d634586009027113440941ed82a207b402b50738d621502355c5911f25025e05c82dd012e1aac35a800100ad41be22e846917f1417e82f8da708ea36a282fc46b20bd41a622a846108be36c2603cc0720de41a27e7c23f067e3f3c2ec506fa0da117c2308455089a419c6d8506d88be118422d8dbaa0d3301c029905b180e113402990691b6e11b48338da6a0d3301c23a846b089a014c6d49067814a0264263906e8ff71fec1828826980f014c02690671c1e301c029804d1c1e303c029804d1c1e115c6055067889a029404c8053009a419c292906920da1174234904b17f141c636a80dca0a70144829506da0d241b42268099014a41be8258524a0db014c026906b980e11446005069813211340528525009a014c602844d181e412c2298bfca0cf014c02684c720ce41868308c04a0cf131c029804d20ce2fe42348c06a0cf0134228845d18013816028804d1a192f46702833a97870b041628bc096ff2dfc5e182c317a105e60c28178902720544098403103d419600c800d20c710ac31d8426a0c32ff42298c0ea0b3416434c505f88da36da23bc4770e571cac82ec76d0d25416e82d847108e636da82dcdb308ea))) (q (q (ReplayFast.packedGroup 6 0x19ec199858f09d213ac2528013226604ac2b481610d4117068878f1b168206142e086870dba14d42ce86830b1e0ccc895473780ba0c940c28e131c1e0ea417a8e031c221cdc78d8aed22020f1a39bc185076a0f5c7fd809f0e6e3a843ce405d8c760172465c57d14c5017631a805d138a2b8419283c3228e443c5798ab70ae22a5451e84ff1e0a1d1c12a85af1c0607a41c888caa28f0c948a38af4a29b301c406514b87223db28a4c38d1ed9451e1c98f10a28b09542ef514381363c928a0c5370d0544ae25280131fdf04ac899405d866e01747b78feea1e744cc864c03b036d3fbe5a08af7030a3c6c88081a11e4a26b633d869a834306145a0910f1e3618ec2e0832b0d124324708853d002206844d6913302ce1a721c4c3890d413d96792809b039e3fea792c3a91eca0e92333c3050ccd107620e85de9d8f0bac1d14b4180ba277a0d0d101036a3fec04e809f1c463b1c0d08ea080bb017459d4aed8a6a1a3c884483389d6129202ec05d030a170431d910f161e2b642b88fbd1fa603cc3879133036e00ec879405d80ba2712418c5bd22751a9e3458fee80bb017457a43ff8886122a11dc26f0c01040e1c28e3680bb18ec7928ae1225615c402e40f784fe122202ec44d12fe2a5441888331faa3f4c34b80ff01ee040c387876711960ce439d8239047615041fd83ff00d2177c35385bd0c6a1adc5768af300ba18345a050f3a1e60ce289fc5bd0bbd44f61c08f3aa277110c84151398d1a3fba89bc39502e944d60f483d49e4b3c9457a5133836606dc062808ea25b004400f84269e4b18ec8958ae10ae23c9439d912d0a8144c601a8292a25f2a742008a70a25b2a542008a66a257443c55b511ba23622b2894c5710aea15e445351278ae215d4538511b8ae615dc5375073958a15ec5324de5958a15fc46449b1a0e61a624d7c15d1bc9170633f85c11c2126b6095911a8fe71fcc4d889c90ade26fa3f9c9af0fe615ec4d649af935e15d44dc5125809a014414b48ad91ae22b42b788c6a247301c3c45121a2260e8a156c017046e0ab40564f2d9e5a16a288fc6010bf609cc32a511d887a17fa88dd111074a44660e781b2a22f444c1d2511583023842889c33106660082888c1b3036e031410d43cf860a0f3a887caf70a5e205c0c2858f09d61534886c41f22170fac25251098662170434151078afe15ec71688aaa20b04542aa50c3822a430a881c68d04ea16f42fe4fc38eda13f430c8fc2a203029c0ee8e22a1ff03cc7ea50fd84fe17fa164c6f70e360f3c1ea83ab03be0e8c0dc829b00ea0b22855c3b11ef21a3c85550fb880e2aba87cc101067543de30c8f96a1eb1ccc0d450f1820243c2879c2390bbd12de27f8077096d43c60f28305109543be03b8b44a15b3de41d890aca083107c2a644a987d612a27f3c1470ad91c263848af6965b07942d547099fce18dc4ef8817128a14bc2c581770c6a18e4297848f155e265c5918077047e1c24079855307f612e2384c709034d2c86590899515022cb411f860b208142263459088a1db196433a50eb850617fa874c68d0b8e1a0a873c037018e022a872ce1707453ba61958ee901c20ea2708c3a91c220e92871c6170af6373a423c1e5108d4386237846908ba369286fce6b0d2d4376195900a8e5f0c7c397833d136a175a86dc52f0a9a3d641f590d9807e10a286bc0f306753c1e03b8f06947328e403b8966a1ab1a2c34150d384de171c11b49b587f603cc2a94951936a01dc4a850d181e63d62867c68d2111433629790cb808200f42a950c986561a2434150c7878e0e8a862c6750bfe0a0c24550c3840206e252bc407080a295a860c56f080a1502253c4e1094d426e2038f548a2b09d484d44a78a2a129a7f3cfe715ed42fe15b83a29dd30cac1d48ee9031d42f607d88949fcf3f9c56c50018a3219d27f3cf1b128a18dc31a86391fcd1d4e80087529e1f077c78750bb8e321db434b50b986360f7285bc32b216b1a341b950b38a6a3fda858c0a7042542be11f9045a08a1a5a856ce17212942ae70b837f21293a1618e8e84a1531a2c2218562a14f14d42b14f5b847e3d6c2eb44b989723fe42eb50a58072024a851c20f0b69428611f8338a13f101c5a7833e8dcf20fc58142438dce090a7f3c9df02022c8c5578407169e3f9c4cb509d86560ec41d2509b8d1a4252848c0f31f7941a633c858aa00b40143aa505f8ae23ef280cc4e10b65400639e85489f930fdc2e64f43880e3d0a7d5c4e109493dee30486949e870404784c33b169f2d3c3864eef86563e1a274c3f109d21292774c32b077a0e8a764d0910ad53aae0f281e1119d1ec601081250f61208641089129d2b22a45358581119d22a62bd857f115139de05483c690db07944364e6f8a9a153c1f58e949c3b301c408480f980e203a6eec1d50789144e28980ac9ba714dc0104d339cee1a5a66bc1410ad507ce0f980ac99ab09d42ff45478a8e1cf43a94c2f8a720082536c5710aea29b2616c67d0cee158a609c6190d2530461b881d301ce063a5b3c0d30a512d76822869896b71d9c34a4b4f8e7a151a5a4c3bd06e129ee343868294eb040407f887291370084199885f8a721a0a3a5ca750e95216e29c81431e95212e19d8f7b07a9211e1ea8e6f0d2921062b885488a5714ac34c483f8ae23f5a41ec1cb015920de60387d0905f) (ReplayFast.packedGroup 6 0x3b748128674a30b20cc2c7518382fe162a8bfc4fb0975375e6eb8ecf22fd46063468a5d0d0545fe085834aa2fb0fa476742e385c605aa075c37301d61a0a8bdc09d01360f128bcc45908e62fa28bbc68f10bd45d60858020a23725ac2b889689d9f0c9c1948020919710444654a5d865a29724b6c05101463b3a3b0c03b0ec115be4b689850ade25ea561c09d013e196252ec32f0041229e27285229147229c451857f14b9229e2bc8571114d025e0248096919704848ba48ada23622b44658ac2a2eb3fd41a78327004145ce0908350a2e320ac43285711085449e3478539065e1a0a88acdc7004204342a75073a22a449c839475199a616840ed8750a2db1a3c71b516782820db28aec11306a144565448adf0ade2c5284bcd771ace0f346825089807e109c095832301653d2e0a28f4a9f47038c072868283e707fc0f94f65839e0f1277dc0e90ad13b1627d8ec49d9f013c05083c506d93b16200856f1b5935061d98ec493bb45741a44577919a15dc53449db801a00640268053085a122243cc9db0aea15e443c49db92d2160443d499590ba01724a9c9530aea15e445549539f46298242eca8115ed129e34585fc834310ec245408181020684253864100ba08242968f3f0b7616d42a6850d0a3e19cc42e904b1ec9129e04084a703410b1e11f90970dee0b1a253c05d041216ec2638eda83430684253808112a626524d6c5691d9e158a4a9c6810d220cac2a78115073a2db2253c08112a626b4040805d12a618dc7b189950d22068479e852d1c5a047c780854d073a3cfc68285bb07f610a425386731bbe3d7484083e91b1e359c6cc8bef18ba361c05e8efa93ab41747ff49ad80ba18dc79e852d0d1e047c844854c92a72654040895321fe3cf24d4c6090c2627524a9c995034201744ed89a912a6184c34983050ee23e5c38f84f707aa077c2dd47b7980e1eda4cac1a1010226b4340867b06620cac2a78115023e1a6c12d839d1a82265411f89dc938b06142c749ad810201744d686371e7a14b408f854d138a1a3c844cfb3016606ac79f8428938b068404089ad00ba3cf408f852d0a9a37f488a8f011e7e203c84489c49ec7017429781851c22007c7b149ad935a2cea780c1f703563c924d6c9ad1e0145560ae85689e031cfc02e864101023c0479e8edb0356441e26385ba9ec7205c7b1858ea203027404d83c69fd30be41474f0180ba3c9488081f722cd2cc61368372964314347804af5852e3e9414849c596422772262c60b166108d628c848a83431de4040c1a1010208d426289c515e9131602e86371fd108d60d0808100ba0824164408180ba06841048af5010208d43408641098a2712040c05d03422bd4192864101022b64579910714ce10148aa8f9ea20f08247f150138412222e1d8901285930e2c79341a195ea0684192910713890686164888b03422bda445c63711162bda0d0c6370341222e0c28e13074a222c1a44fd385de0f1a4e2cfd313890b268838af3220e2bd48b68ab7059225fa8b7c23f1b9d45b68838a3c8a2f45841a442c9860a1a5c3b387690a2e0b228b4c3fb2101459e26581b4a20f2a0402e44c3880e130a7f4c209030a3fec28f85ba8997132c2db44c5830a13142c74af580ba37f45408af49ecb02b41d983e09503164c78d4737933208fc4f041a180ba06147088011074a0ea417a80170e6e3c6c10181a10b75222e1bd8f6490bb05f488045178e763fa2283c38f07bd02060c283a507660ed402e81851c22020400b80ad092616543ce44c3880a2962156c5170a0e02b202ec05d16462c3c445833306621a046fe9169055a153c2a68115023e130c883857f08161e5488944c390ba23ac010857d08162a02156c88b22d2459c15684c31fa73f4c3878339047e25fa261c681030a3cbc2c784eb21fe130a8b4c2ad22d245ae2b88ad8a2d30ab48b390af132d459e445832513bd45960ef8e6aa2c70c4c1f244c38aa606dc26187b4a2a31a2c34190878b8a421a445c88b161d08ee2e3823a9c37103c2a9488b911608d611a8af698c30dfc85c488b91161a3c70d852d22c63eca4a7c18522ce3c6a445ce1b1116253c296854d07f63182445ce1b055a4594716888b129f205c0c291669117253c445857f22a1459e2cf8f24a2cb386c090834f1c26458e0c28af6a2c3091c1298020a2bf1a3413a85c5087a18028aece1303560d2a70dcaf7046a386a8aac2391551386e70d8af6a1230f1c17e82f90bfd386e15681851c262b642b88e1b132e455485789de9c3706141d282ad1e4a073c84881b2855b37f459d4235830a0ea47098e111c2e06141d48235003e0e941da8f1b0a6a16742c782ad1c3612928adc3951e4d456622184828c0b112430241038d1e040a8abc5371f0d45561bd8e02a2a719fc8415151a15e27128a7c06909113ee67dc8698a28f094c1a750e5863a147433a4a55880e101452a50958656439484a51158036445289ac0ff067544ae11f87f0a21f0e5c6fb4fef860a44d27e3c3fb0bad3ece7d98e108dfb1bf43aa44c5898a06d26d5c3210525144e20991048a0b14142894c619eb625fa5a0c1851f8d2bb62b3856909de168239bc01100363fba350c4011b5a36ac2588c608b8306cc0da8037025506867ae8ef70369017631d805d0c761cda02ec05d168206148878f1b220217040d08f250d02)) (q (ReplayFast.packedGroup 6 0x42409d81709ce7007429d80718b1e01c42c44493892616542c446fd859a1bf42eb407d9ce601f2921c0cb1f49273630488e4935326a44e6860d139d490621f8568a47f39ec1854267843e099a7fcc4bb1ff2176291ec185213948ee10485b489930aac7bc40c38912122c06184c91df948e613c828ea2b7083c8ad482f959a20bc5804a6b8aea48e252fca6b105e297a91cc57b157548de46d8abd8c1a237a460cabd0afe230291ac893047e2382493c5710af22342483c92701fe241a919c5710af22352569cacd15b6181c5695231840244da8e9c38523a548be3068613158d2b46565860915a148b61888271052d1ff63fe83a481870324061848aa457354466283551af539f60e58e7ca4530e2c85c52279f460082845c58f21161622912c23f1ba1488e15383a8a17742ec2ec4eb380223aca910c2391ba135b62338d6ca2ef45dc010521f89321e72628c1d718a12ede05c80bd01822eda90ec3a906860ccc095404b879a0b7c02549378c2624da90dc52d237b1a3c0a08568805f00bc8de521980723d7290bc52d1e61485679e803f0a99484e2798bc69db30dec76c50378d1608ec8f680208f4b13743d24cb586fe09d41484c7788061742639c5b301a616d260acc1518e6066c63b4bdb8eba19aa5e3c2fd0ca92e6681b815b02a2330a5cbcb9702b6054465a4b97978e2e6235ccb9702b61ae25e3c15317c12e5e5e38153172d2f565ec8bd508ba2f6a908c233056916162758584a41f131c339920d81aa1492001c5e700053b4606f8ed0886b0f9c26b8434a417026c0548524a2171384885520980ee2212902c18d1857003c902407183ae0632037c07100de30aa903c6370c623e12902c01d08510cd600f801d066a02ca888d111039a06ca550c0311541480e018812a948b032c10d4919a406291445081e31231480e901893503c22362901c1e903ca21ca900c3eb106547fe26f84d50b5147f61ca90b8a033165480c85889cff350437d8e7f07b940fe0a0817280b702e481f805aa3f708048ad51f9a3da29748b651f78082096a8fac6490bf947ce7678021020e0d2a8f8c5ff08fe0a5a8f7c06907fd47b62e284470c0147ae3098dcea3d3046c2a851e7824238c21fbc67d0b16163c1fb8832894713ac25151e58d0219ec2b351e1a3c221f42b8887aa3c725ec4c28573110947862bf857912e9477e2e185fca3bb371c2a6517183f20ee41f1516584aa3a2286fc4a10b11416e29c85689da70de47184e8986f23b6271ac04118dd35de16e905a854b0ac4152805c9953072c0c646e1839e1b823fcc0cf009a0774744443389ae0f9c21947af88d612cc76946278c4e1fe235cc151195108766a783551aed02d602980510bfd000634380010f5e087442186b910ca15fc2bd8571014a028400a800d0d163e4c2d08e35024a02d271ac04f009a0054006816d025a3d841fd88591c6a20423d7c8430d7221942bf91711c5a1e6a35cc6b90d561eba596c1df02d91ebe00087ff0d1e000442186970ede1d2433d8b2d014a0284029804f0f5e1fdc2b5894f0b411c0626e821f0e0140a684087908fcf15fc8ea47e38fce13fc3f14e6b9cd6218274ec3fb09ee1212735c4ff1035000635c868b10b2000470e80a501423e4c2d08f6107f638d620c908110a132162bd8e6b1c69000600087dc8dc7077c72c400190861ae43718f930b220f2c027804d002a003474e90df02e604ac3c690290ae2301c6428bef1986040400050df872a1e6a74ecf930b22013c0268015001a077c8148201025a3a740b850299cb21e3274ec1df0b2239641ca878c9cb315c486f46e390861ae47c98591009e013400a800d029215fc095869722ca2e8235cc68710c901661ca8172800302dc0de81eb0dc61ae43678059000204ca2f4c68f06f63a720a5c14d02962eea26cc051009e19fc33b837284c702c413142698bd2136472c82688e0317a43809028a3b700cc7175099806201aa3aed0990eb9476601f8426a3af0ca41a54f179e2e1a528eac0f91fa9474e034814102e129b65368a610af62afa8e8cc8517de053466151cf814e02a432a50618f8e41828e6c14320a9472e0a185692316159a8e4c14306e5471e1b8827d06ed471609c8372a387050479891c18d023d228dfc3110c9619d28bbca5d22ed46f6061808ea3770a041bb51b98cfe19dc1b851b7870a459a8dac5f50d0546ce10481b8a36307741e251af8b12163c77981d7015946b63468600a35704fc0b948cb8846232a8d4c1cb0329469e01f812aa34b0cbc0ca51a38042060488b51a18a6e0fe28cfc32b22d9450634791409baf09646eb4a8b8afe2a2a81ac581113135862c98f189abf350c62f82c31ac131d663a8bb3206a2e3a69cc1151eb1217e345885e9887310c69c82c11a5d356e6af8d670582317269dc19503691ef62d087bd18a307741d24c4b9896356c62882c31a75312e8cf82bf058a312a8cfcc47058234c28ceca5d2011466e089821aa01314d480442eb85d60ad28ccc3250695465e2d08ff681cf074c0738146a32b07540ca4c9d864a4522637c3eb00412e865d08c77172205446374ba1a32a2e840ab8c9ca32b052c0a68bb8a32740e47c951918cfe19dc82a8f6d0696158c0ed810b028d463e0d681af02e9463617e8658a31713bc2255189832a06ca1bac32306e9461e1919008a04b) (ReplayFast.packedGroup 6 0xc6410283e4929b03ec2a148a589de38a23d7c119083615422fdc5bd038a1ebc2fd487983d215cc2d547af85f61bb23b9cf751e6d1d76205854c8de33e6434a46ed89e61952364c4430d1614b42b146c181f63ee2121c2430d811b0e10185b68d7b139c69a466f89461532336c2fb052d199688f843789ce420a130cc051b6504d663985250b65011614f8dc30745001e058802500ae1ad4366872300da01140e384db1f5e390c003813504c210da32cc68b0ad117a68d7849f015a155e2cf91828a3f14bc79e85931ac23b9c90a80e11f260fac88585650b7205747788ec90656433c7af44a38b6626bc2da43c78ad2037c4d64369856608da1b0d0050f550a86147829f85f209e2133c1d5078d05862968f3d0a9a00fc214801d07de0fa42b1856903b605840a383612015098e1d8832b1e7502be105822080f308fc7b9407586260f82011c0af1bf60bf40ee81b50046190c03a83c9030a334c03c85bb09ee146c28f92130c5e2be4575910f04462bec3ae8664844718543098a8884430c641f2407583ba06d401181b901c20ec48ca80af1bf613cc34780751d763bb4804836906ba47b48ce80311dc901d617e91630c5a0d7432c8075201102be0da81b900a60144026801903ba0bf427980af1cba06141e4868f1cb619b431a8637203a121c70e40d78d16396a057c07905fa13cc70e805300a21a2c79f8e5a80470bf40ee81b50ee60f140c081b90d1e008c006804f00a640ec05785e9025502be17e81dd078a008c3b9868f009e0cac028838506e501e62798078804713cc01180799d7618b48c640239bf61dcc0ee82fd036a0f1434781b903020cac03a86830aae008a03ad0871dda00c4336866f01ad008e17e81dd036a1dcc1e2818503020e840dc8cd31bf60cac8ab9273240e128c05785a30d1e065c2ac852d0b761fe406a851b0a3e422490986331f1a0084011803d00ea0d8c63588a50f8e2f545c08079178901d62f0835306e61cfc111807504421b2460d894d053d08866198b7d186e3a0c61a4075844201d2111c26704c6088a133cc310d923072131c07504ce07b4675826319e5099e5d78bd916fe054c43c8884844734bc5e08d3119c234b40ad87ae844301e4110822316fe0b046218c4b19c62e5c3d78d3684432efc6938d291a56337c0a887ae80f30b0c11080790d860a8203ac07500f21b0435e86ed0de2099c1118ca30541099e652826719591b260de917d0d9204d28bec15102a62e1a7c6c277033a3e341b94f9b924a173470f8011024932ce8018ff702863e6a5e1c05322f901d603a894d194a0b146594b7f80ea2f0c5bf52858022006c09350b1813a42c2941c01f225a18ec2155281823a042c843527f807e3af27c6c3471f1949f606280909d071154741527b836a00dc0d94039807a00e40db4e839d0610ca93cc26d22d9374e0728dd29c77082c71d5277870a09c41db9166a4eb16642dc84e30ad549ce1c281410d1e09d42628dcb06e6459c2b4867f0772111c5769181041e01840b94e3788761a3c296841b08fa2974922916d1a0b38f40104c5381c2063a592c0e10396063a58cc0c5006e0232307c919042e3412262c68b04ea38dc8b38141233e1a0433f85670ad245ec27781dd088e02b48c082ef00c2314c14741c38386183c26286170c222c62262c60f098a2c92938c597230513162e7860f0989464e8c9861720b949be1c8915ca4db13fc332526b823a49925a4c13d06562d22934c4210aa510762de841ca3a33a2401e8ed286fb0c8c1be811706994696191837d1e7533562218cd49cd3171422385fa98a700f40198170989b0c8c1be916c94e7110c0e24927849a3b621bcc3231d120de473483dc924b00740098124920b249407d80ff1209249649280f91379230649388c0857f29cc6298c49057e3132641ccc1190605345f64c6d865646925c7d1d1171e31b40ac8b9a971f05540a78b8e916322c445985711171301645e8467180946d631c91b498d72e6463550418a5a4102933c4130aa9464e30b85d89f53048c86692649abb18c431f805c9a7b00048c94d3585fa3ea2539ca731aba0b0c69e4a73858a0b0469a47c585e219c419041c383861f145398a84a4cb0c941a751b58c7e149217bc2f70bfd3e0e2308f82826f09e41a981368bdf17c42fc8682857717bc8da423384660aea7c4c04d019a02b2372c0b31f11160e3728582a21712f48855129857e0a7a45ec8bd17fa116c6d648bd889e115460448ad915a228e45191290b0215ec45e51e380c612328f0c3491c6200f40934abb8af215fc55d4e578aae157471e4ca78ca60a62635cd051766055464a4c1f82aa05640ad8c6a983302dc72b494d929a0b0c15f8c1e929b30641608ca691f747848f148f594ea232243dca5d1e9105160a2900290eb21d443d88fb01fe23d243dc0f901f6253243ac87b10ce040443a52638c6a10b2930c0410859497e01f812ca3bf191c8ef50bd875207541d14cf183f616e253aca75217a24223d1cc9f0f4633c292ec0ed031942660679098a4b7167c508484b81f2212a92cc4651b65495e29690d4a4ab080c79f525384ea0a5a928c2392089305627f85ae8333066460a524f87f63b6a926c4191db5492e3168658897701dc25d4c7f829a31fa11ac235043141b633d906ca49309d4300867f06dd491e126915ca48b)))) (q (q (q (ReplayFast.packedGroup 6 0xefc42180071c3a028404c8053009e01342b59039121e16440ef821901e6044c3e9833b0e1a1d2424584f70b590efe0508099009e01344878173022a0862061c04d009e38740b9820300a6013c02680978ad61e9c24540078d462194651879b012e210c29f896d121e2054089804d009e05cc02980070ad60eac2c9806f1c1e1fda003cca31c3a014c028804f009a0efc65c8d751a922f94061848b18aa1e9c0038d78877f387405180a1077e380c029804d0032003424584890a1e071e2ee842c812f1b446518097038e077c81c804f00a2136445e83d2838f025c26c804f00a222f43688ca3038e0f4e8c38782812f1e1c04b81c78ae2014c027856b121e16440798fd0812f1e1c2b885a30ffe328c050809900a60144027804d0ef6086c3c28c9519fe33b45d9869706aa39643b884db038e1c7c04b83d28f0f15c43688ca303be40e43c186970ece1cec2a180f323321e1a81cc04f009a05ca368cca3009e013436880f302e21e6a40ac04f009a2052368c6a319460cdc29f804f009a3e4c661879902e61b4410181929987013c19b853f009a417c421879b102b20540b9421d843a330a651d00f0132052470e8053009a3e4c651848aa01f013c0268c6a9ff304847b4c5530d020d2a40ac2030da1204e40a8813100525b6028919f12d93cb627b8bda9d4f0144027922a9b9315c43558f2c9ae7181c2e84c338d023edc506c2b30751282e01f90c893f714bc6e449f994de185458840af872a02ba487c04d20790e6608d838d0732403c21743999ed21a0408d8551071a046c7f8811b1ea201041c68f690cf60ca43408d73073230cc7b483290d020e3471383eb082238b40388a0c8733046c7a8804107f6282c1c68e271ed219ec1cc823906521a046b989f912be1fd4753802113f6386c7168a03121e13ec03b8ff9145e18b451549f982363d44020838d1c4e3da4194867b0d0235cc81c8c3308163d644fc4c33804230cc81ec04f02e140e61fd82390af6464a505c38d1c4e046c7ac8a0a9e631a042a84ea78f5e47cc20590389ae70c9c7b4489ba212226a682c32f1a59198e16c86330459197632e86631ae5287e50f8a2f945e18544fd423188fa00d41f48f3120ae34146e1918b08963d7c75380ab015209e400d822f04624a0c602862b210a0e945164d05a0ae11f401a804d07d2418c2fc852d207a0424682505788fa00d41f4806b013e381c22585f104de3a0c81ecf3d20c53cc623e8035207a01ac01a847d04da0fa413a8dff0a72462c798503d87d211f401a804d013e297422582770be23322229c45324b136de6d88db7089e36ea636cc6d0746065281dc68f0ad241543408cc9a28245da65bcc9f19920f3465b50399b8e47a280ec6831f6f14f47db4c2f9d2214dc6174fff840606ca7dbc53b00413ebe6cd86611acd3e6606883d906413e362dd81d10b653dd64f1883f15b9348e0aa8d2299df05546774c7f98fe2f92078c18b0a7a03c2778c1d5073e4972294c09b015214a2776c5c90b9632b2772c7091e393b562ba857112d53a0e0268031244d061e0c3859f1e3139ce01a842c9cd314d42b34e5b83863662729d1991c620f02728c5c9094218aa6dec90510de0404448461f8cfa187c2c7465f9b7a197c6b74e49966a2cf43038b289c872b7c2b98b149c770f048898f24931b26444cc8607131938be0ec81469b6703542944da586f638c269bc6810a6214cc8b08f128ea7101c3a98fe098ef182c63b42a9855208da698c533024934ae296854d243634ac90b466b89fe19aa697c069207d34b60a083851e9134ae1f4918a9a5314b479e921b195a0fa42a6419181da06440ea8f3a9a4f297401085cb201524a649a857112512e2e30b9057218129d62cd814491eb054c5c548c794ea23d446389288da3003400a804d1a4d160e2c186d098e729746394d27825a05c267dc245049e0082639c68f1ca221ea483cc73042616d2463c0f91381224e449890701f603e44df4893918e21c4080889299eb19fc2534c7998f2052c64f4cf399e633d432f8d1e99e7198c32e8cfa8acb14d42b24a8b8af22a2a675ca9d123e20fc54945658aca1622671c28f1b860b62670c30d062e02b266fc0012079234e77e82d890db21b4520893103c2234a2b2c5351e323bc42b246e7959e1b9c49e4193800240e2076c0ed032511de30c8476995b042408c80208d7b034c35e4ca7872a38ea652c4951ce530660de8c189947074476a40818b9e0202621c68b1cd11f1606a87c4964b0e449234aa182be2a82370c2ef0dc1189e34591ec89db13b43134b19870245c20d8c1b1163101be0d58b2480db01b40374c378a5a48520e9c1d31c9130ce02691da8f7b13ac3de4c318a6a46ba075c32f01d51d46279875084d30b9c13449dd864a27723b5c00f0ed5307619690e89837329c14b4c058a5a38b42c4818e980700f47174bf9824a04a401f8f6097b311fc0b44bd583f20f8a5e2c013003a051c04d843b00d505a60b49098917b19e47db426184c222f422f845708a22fea130c261178a11ac2318c02978b36942388bf884c309846d34009801236125e0c11f021a421a5dfc3e91ca521b643681e303d22452436c86d113926d634c87670e9a3f544da85d0975f101c2b8904c9703046c79e452b8afe14ac71c4b7f8e9a3ffa40bc591102d2df60b08ea4935f) (ReplayFast.packedGroup 6 0x1c0298051009e013400a800d06360e5402c890f09ae0f64100812d00020db40c981c5180e45343f088090c1a48aa288c00700a201341c683be838f0954003831b0b46071c28885a38c12184c42a44db816a001c028804d06360a54406823904aa47ac40344d9871a0b5e10783de838f001c18d8255109102d605a800700a201341ca8296816b1b4434d81c70f320b5c4148cdf00a601343688051052608e4244879905ae20a420c884d002e1a6c8fb80a50146168c43086330cd2195405a42d780a6013424483fb0d3619c43ed41c78da21a6c2d6804d00a20a4c0e38cdf014a026481684d90a4d071e029804d091201441498019001a143c0e385a300a6013424483fb00a20a4c11c8015001a005c20c91f705ae1acc003805300a2082491d8e67004617fc26d8e6310a11b462d68051009a0a5c40782f320ce3b6a359c1251e791aae2bd857110051a6e0038051009a0e2c14b45ada08616b2338c0ff1e1119a642b87f10fb516b62d68f3d0cd2001c028804d0b76082414b8007002a00347e54669908644944078051009a0a4c0038395224615fc1c59251106d16b6407912505e7001c60382f3072a0e2c89187d10af2475440287a10fd62a0469e457382423cc4789453f8262072435941f18c5a01720f7c57901f61d4a04ac1f1012a07ba166c0770599135e003804f009a083c0b9414f983e23d40a744158d02153a11ac1210aa5067e5d88c9302aa33da0b3c3251e49025e1268f12800f001c04b805100a617fc05280a301ad025e0cf8858800f067c04b8007180e014c0268235102221643cd84890916168c05a81670ce2442c05080970132086c421819f180e1ffc0f484150afe15cc67e441580a601345e78bb91a26346467b84d71aed08d66038e751012168c11a419f9bfa067c432414f809e013460f8b95029e2e3211ac69b072600020cfcc07046a10540cf8806882b08d442882350a7e10543ff860d0d2a1db4357804d00a6122c27b8dc50b5a014c026848908321ffc30686950eda1abc24584f71b8a028c04c80510c7a0c843dd82930af208e412a90450f6516b604b87810c661e5229fc235180e14fc1cd8635100d14fe11a809700a6013429f91230f22122c2d1841909ee210c6e4878c8a7f025c3ff80a10132014c82585a31086086c2bf81e9179e344c2f38d20882b301c052809900a6013440688490912122c20a8527106a164c7c94235980e014c026823522d214fc244880c8a7f173c1cd853f210218dc409453f980e3d84402439b80a6013424442359ef61d9c3a68051009a1eac11c8d0d180e1e4c408419f8c5e202a04bcc07012e20420b3c05300a241e204bc235012e059c0cf8007073608e4029804d09120fec43288631f3e214226dc8551f3e21121e9c7db10c221343f88856846b0034003839102ce005c04b819f0c72096a0cfc82b0327014c0268fec82cf001c028804d046a059c0cf829282cf059c11a8193000e013c0268015001a0e441e9812d02d90f4e00383910736013c026816d01e60f4c26d87db109a0cec38587190ba220e4289c3fb1ec1136e34a87670e9a1c1c19d87d70ba20fec7b087d487a703cc0298051009a0a4c24582ff09ee218c029805107a60cec38586af0cd2190c2ff84db109a1446306884489b7184c303885687a71f6c30987d682cf08d40c9800703be059c1e98f590a9e3d142aa83fb0d02028400a818f000e0e6c26d88390ffe0144026851105260bfc1ea871b0ed2144c42a86131089144e3068f7b109114463ff8f170d2a0eac3b3874d0a2242041d287ec8a23174442244db8cfa19e402980510c010f4e0ef8235012e001c028804d104e0e6c41483d30c260a4c40f819f8c7a067a1e9c8290ffe1a543b8871f07aa136c3198822846b064c1e98007002a00341c8812d04690f4e0c98053009a122c11a851907a5064e0c99255000e0e4469e41938326381404b80a50132014c027804d0a221b4429f81150a2605b41018527091514fe3e988270a7e1a54309863d103d14fe3ff804f009a1d9c3b887070e3e0cec1ea80f316591446003819f20a5136e3fd87ba8327025c003839b105234e441c4097812e38140c940978a221a4404b853f24aa210c36885710d2e1dbc3a484db03be16bc27b90428a7f001c1c88d3d047216b40c982ff012e14fc3ff804f009a080c0b681130fb21dec3c345ad8ffe14440c982ff0a7e41142b888430ef6218c18287cc8a23025c3688511040634f2288c6d1000e013c026816d01e60e6c029804d09120fec3d344d980a6013400c800d0916122428892628327025c3ff8053009a064c0ef82030916210c27b83d50e3a1d2435585ac8327001c1c8819309b23cfc42184db80a6013c026816d091203cc1fd84db0f4f3c243ed41938326136443241938326025a3c9c60d00a601348408e9d17b5064e029804f009a15ac82a81930b26080c0b680f302261e4c34a907710b2183441a47938ece1c1c19d87dc83271644027804d1086064c72c81131659025e0038391012d1e1e18287b2812f14fc0068015025a0134027816d00a6025a3bdc05300a2013424582930a1e09444ed423581420264029804f009a08d40b646d18722001a2d1c5192085136e2b88f29108113661cd800687a7046c66f43bf84aa0a52061cedb0c0649341fd90290f25001e651879b0186)) (q (ReplayFast.packedGroup 6 0x375a3c2c0011a811e0e00091148f030004767477f8002232a156c00105591df60008b208ef7000452e4505800214123b4c00122c51d4e00091608e8f00048894739800239ba38ec0010f611036000840c8e3700047d346f1800237a2371c0010f7d10be000842e8da3000478a46b380023bfa355c0011e051a6e0008ef68ce300043ef4669800237ea301c0011d8517ce0008e968bbb0004745431380020c4a2d6c0011bb102b600080ac8a1300042844021800200822d1c0011b8d145e11c822289f30c941c88f6a89b718c44ca44d7800202a49059014898715e41df44b987160f6e18a824d1fe20a641e9c6f307c90efe84d882487370324292404d950618b402642e580ee08fc25c42c78c520ea214dc001030a2d04250911684cb04047dc42238722380a0a6cdcd1fc101360008a8314d227f40a6804d0a5e18c411185bf1eb2153401f8411222629ea111ca69009a14bc1118a71150e2a0c4fe8a5b09fe436c7ac854d1682163c07983fb123605dc7c0829a809b088c541863104ca013214dc63312dd09963178a82809b29e45328a71150e296c29084250099088e534859304c905360008a87150629a44fe8a89029a0a6c53890730afe14bc7ac854d115e03cc08d803f1dda26cc5e882230c1a29e453f84110d16226a14dc29b0b2629a214dc14d150629a413282c720e509965348a831eae3b9c24f8134829b2a245438a8305ca29c413289b3029a16441cd8a65053629a42978a89044626d21cdca6913fa3ef4079810112361b8c75c414d85ca29c45438a8314d20534532852f1e6a296c29082f389fe2dda0a6c26513662a245418a6913fa3ef4080814d123509961728a8704ca16445388a8915063c143a386db0c62296a172ca690b262a24534826513660b94532852f21fe153a172ca6913fa3ef4079810101fe246c45782d584063ae2132ca69150e2a0c1328a65058f14bc78e8f350c5e436a132c9fd15062a24132829b8c5e29e2132c22323d63ee411c80f324c9053e0008185029e3cbc08e8c32809b13fc02641c794c6130c53b419380023edc86f8020829f49941928185243e00e479c9132829b1e74311877e82572dac1618b4c818718c421440b587ee029600085f2814714ec2c440a1820e014a04cc3930d39014e000851680a3000412391610b924072027c11b1eb101362038b70803300043bf8f2f054e3eda00bd1a903710056207854c801b000408e9174800f3f0c609400381aa1ce2000c00700020e5c3518001814600042d180028003001c00680010146005400b812b0716014402683be802f001c05080b5062a026400680170032023c0dc4019802e029405084cd0371005e05280a3000e02d40298051009e006400683db07b20db400b873506a20d2c8cc842d20da18c43fa814d0fc9005e00380b500a20f6c052804d002e177414a4017800e02d41ed831500a201340068017032502961cd800281473b6c001800701860e2c0508cdf247602d418a84130636106432083fb05fe02940518053009e0064301859320aa195c3ee8f950536053c4289081058e1f020a7c0b5000e0c5418d904707a5030e0018413083202d4003831500a201340068017032602d40038315001a026404780a1063602940298051009e01340908ed306a20d2c0dc91b320da0f644218fb10186320c3f18e6b029b02d4028804f038e48aa061c0010f32136c75387848007001c05080030412030c05a80a51db6483c2dd40038142203c00380b5062a0004006884300060e2c1ed8c0722461edc41b857f215e3f5440380f30c760b540dc40039086203c05a80070636000417f80030f2e1e243c786190af63e5a001cc07016a0294003831b1b66210c05080c300a20134406800307b2099481984ff0242200481682948007210c407857f01860284027804d000632e45f28c7f029a04847ea88368007203c0278051016a001c18d880d014a36cc42182ff00a601340a78cbd195e2e6c66082e5017613e43d280030de1053e421804f00a20db43f080b5000e0c6c40680a51b6602841aa8d4d09fe20046ae87ea8187203c05080b5000e0c6c00080a500a6013c0268015001a0bcc0618db3029e31ac5c783d9035604ac707906504c21faa0a7c001018602d40528007063636cc029804d0f12419413040c38002448c050880f05e6001c104900e814300043cd8001002a003406180070716053c09380a100a6013476d90670e962042050c00701860e2c00080a10132014c027804d1f2631ac10a85b10915030e2d6800d002a00040928099016a001c18a808b01861e643d687db01f22d0c03b881b101e053c1ed8fe31086078c5a9414f809e01345c740c3829e000489180c3029e000489180b5000e0c543c1877d0b5a003400a81250132022c3c6879f20be2d0c661884300ee0f6c7f1878a829f003400a8001024a3cf405a8007001a00540008125009e01343cf8b8f09ae0f6c0a745ad801a00540008125016a001c18a87c90f02135c2bc8f3d0f751446309922489b7000405a800706361e5c1c58051009a184c14a82550f21135e003804f009a2e3c1ed8ba0800321940038053009a006400680010a220e341cc84d71086168c355842b20c2136a2d1c053009a122c24484c713b5144600080b5000e0144026800d002e0c541ca819384b60a52000c0b50a22) (ReplayFast.packedGroup 6 0x7a471c85af1a660f4426980c103920b7c37785030d8e01dc78386d50352036c0bd48bf977205e23a2c5c90fc51c6e3a2860f0c2207cc08189b50e3629e243cc8cf0ae222fa3a2c1f31441183e0f98103163907ce62b81030c1207cc5a488e7161215fc3a2887913b20dec8f3860e90f3040c30481f31692239c4da8b090afe20ac8ea89408e8b2c2452688e703d215fc56a8fd913b20dec8cc80f30e8a21e42c88b5f15e23c6c10b4b498c12040c51341f398c2040c4da81f30e370cac1c28069245a1a3c79d8b49171a38a421f83bd21ca18b456141f3936a0e146308069245a315c03483850d1e050438d91d3207e3d948d28d052382470c2b4869b087e3cac0f9925e98c3040c304861714fd315e4da8c5718b70ec46304c59801e023a62bcc3313693156296856c986718b45164c31a11a13ac6094c2f8a5a3b6c79e8de31d9105fe0fa817f1ff5155e29a8556985b07d41ef4c1f9ea648148464c138a5e422a608d1a724061232601c93d131e01dc5524b9b8a5e1a0a5c6c50b0a3a02b215dc2bb0ce90ef61dd83bd015929c629d853d094a32a42c64739a42a1ce2362c6ab015a1b1433a4a5d82462e3242dc85b0a9e153420787d090b714c42d187d1084215523d3c5c70cfa171409ec7d10a9d040e34689b504ea189c081837f0636297431c829124a600cc3bd83730f4e3aa2081c275136a04f4081885b0d1a477c4ef4103820629c242dc9b5020604f413a8627173618dc42d8bf9986e10a476d485b9fb62fe23d3c67d0ab646b23a8c041226104f64da827508863354601906d0c9604f43a880ad00ce26d428e848a8ea3166c2cf8750827b335432589db0cfa09d4601844310b63d2c3ca80ad0f7e018c28e82930082121a081c2750d1a05041c281030f4e459c09e90b719ea018432582951eca00f40b54a7184ea1a345384c078da23cfa601c649088217fa09ec37f0636494c65a803304ea1a345a9813d163201943d983b723ea02b2538c32306f629c25fcca6517cb185c5674b9b91c6185c4574a878a5e2a1a538ca7106de0dcc8bd81d90dea2bd209ec38504ea1a34740924906da33d4278813d0c9602b43df806524a526d65cd8bdb13691c6e296838500d2486c7169217248a1ebc81f843f08760084409871b04da0a5a5edc613166718245994bcf881600825cdcb9b179d13161c284c4979f26d45e0c61700991fd628487f501592ee67878eb897630cac1d88c1121392eae20d8f20974305041c28069207e083c10681fb174209c41b6919f0dea0a5a5d0c509015a10fc7144b9b88861a3c13a915f13b6335411d85c3239a30b401086ed00c60bc4244804105252e5e2c990b2971b043c0104b7787620f7a5b8c67d0bf92dae20587d096a70cbc8e24acb9fb62b2a249c5950b12124c40c849b093e3eaa13bc27723592cb6034811524612c860868020950f43347544a778f823cf228ac3b106fe14524dacb270c1a2c7430c804d136a2c8a538ce0304a6249c195868d04ea0dcc3b580530f663b7c8d64a5d86463b4c52e80df06e5298e1dc80ac86fb094c1be4a5d8ea63a224edc275227126d613a85c3227121961c59199064a2aa4123825310ca1edc4b687b10f5a170c0878107121d25b63db90d48f2314dc3d84189864a2aa41c58e1303121e4448dc2110441243e1928aa90716094c709919911eb038409348cb9f5e364a45ec2ff17b514fe29f8e4c91370e540e9487b872a3f92432c32507163daa431c395085d21862bc86c090b30cec4ef48578b86495a42ad0d71e792146192894e85c70ca4171484d863619d431b87569093073c422c75f042919be296866f1e79210e2c98e6885c7080c0dc86390c6e486401782e30b6d210613983c8907b3d5c28f483982022f423b9c5932475074e1048773247505be10181b303a605ba41bc64d0c9e02b20f6c631084900a601481ec906b331c5fa81511a1520ae31c81f08fdf0eac3f748299eb23d846158bf8904f14b43d848238b46153a40fc1e10da5206e04e8ea2862f0c5c0564815813a0bec0358292902702746f64213813e02a410948119eb2153c29980168d731ae44088ce702aa323a408c6b9175512ce052862a895f12cc40884b1095e315a408cd7f096a3162259cc5b1b1a12cc6c041b7861e399a00bc017036d03be0778818901f04848cc41e783ce391a04bc325012d20365cb8cf69017436c78e419d84de0672404c295100a0a42403c295052200d4402c0cd00d5200e0739110900304846d2466d85e219b23ffc2911f120a523fdc1d522311fde942834e8f330c643cc47f5842216ea3f8c21101591fb606380908003000441e47eb800240ea3f2c0011f6d1f8e0008cc88fc3000461747df8002226a3eec0011a511f6e0008d268fb3000460147d7800234da3eac00119f51f4e0008ce08fa3000465647cd800231ca3e4c0011c751f060008bc08bd300042f446bd80021af23b9c0010ee51efe0008e848f77000471b47b78002374a3d9c001210d1ec600091508f5b000494047ab800232ca262c00109891e9e00091f880eb000403a47a580023952372c0010dc91e860008e348f3f000469a479d800221ea3cdc00123011e660008e868f2f00048ee4795800240da3c9c00122411e460008e7e8f1f00048f9478d8002468a0f9c00103e51e2e0008c308f13000463747878002))) (q (q (ReplayFast.packedGroup 6 0x2ce23f0c20f226d105e18a887a82771a2c221914f0476102420b802102761f8269ccad70ae22c2a53cca7915ad34de0ba80df02e519e633c823b0b450676153819c8cab139c32a4d359a1a2ce43098b229a67102c76d4d298a9e1d743e84d278c12289a68cc60913a50fb61f689ac9a2711fc87e4d0d8c721102685c48b091a10f42164cfd95b2277c87c894499f731447924cf7827e31442b54ced98a6384a673cacf0af2238a363c6c715a93386584857f11cd337e581857f11c52b0e56190e499932b642b88b0e95772b542b88b088883110431a8b2f0c122c8a078c33301e121e655d8878998f01a41ca865386360a6414b865305f20f72661cef103aa32f6097834a997338b45c648118aaa3ed44084c8f82423fe41a58c078836102c3c04b8d8d16110c29683c71e792dc664a8253048e323a28ec5ff09d22dc2220c51d171a0b5428c91bf180e192422090c4996714dc4d64cafa4de328c1a7811d195b1edc1e34ca38d020ca44d64c9586920d4408e8780992700341a74c8f801a1e041a54c7f83ba07642b54c73863642e41f281cf0792192c13991f1237d2dc62c4867916e101d604e809b013e08141e48074971b1474595c05d1459147628e8b2b05aa036c5168325171a0e4462bc68b088608ec70880e70cb218942b54b8d864a380c8cc82671c2603843258273223a1d4a133c3251c0625441338e1292a30c947018f0d074521161778ec68a3b2cac16a80db05920e2c914831b039e2104123825312a2211462b85a3042a027428e806718fd211691482c9039e31cc487884492a30c6c03480af052e09cc5c689510159320e05382b719051fde19387f699070ed437d4c7f87920a5c19282ba98e70b2491481cf0a32456c8df890f079121061488e0310812cae31a8b2b13bd2f3e034868b0a5a110c92287af229e08ec5e74b2b96562c8c4cb823f21422bdc38587191f8e3d8262bc31b0a323cfc7c691bf0cea084462b4b2b95b22cac4ef4c6f872a3faa595c94521f2040431b8b4f21f62c8a539c68b14e51b5600286d4962f164c33742d5809a184430c82d5165618d4308861705aa2c5a636c635145131867fa882698af1924056424b8496168a608c177034d2f1e6098f5895573cf44928bf883130c94164838b155206248cc806f1c25062618d82c9071606244da81fd0efa2546324867485ab013455582d512a21f7e2de868b0a5a30dc76d84110fbd031e06383c91ccd2ee612a926e974316042bd88d4972f10441938a5c95572aac30c8a2896d7166c3374b49a2f22fb42308d8495831f4479e4aab8c6a2542546c52d0b12163c5cd859f24b929860578784949b3cf45fc8447078d25de0798f5915cd0b564bb863d05aa298416a8a4d0c322b5a4a1d12d24ca0c94935896c85ab013416a897704aa25dc2ba8a8c85ab013452686191286277c2ba8619149a3f647de80f315e628a447482d500b9250e4ef857512852a3689f83fb20f929fe0948b4294f3277c4a1cfd50202250a53ac6fb1c2607548484a4d8c6a25da171c3912296044c171926e93b70f244dac09d04e62bd24bbc04d12a3185c591492187820b248ad81f9079202ac325884c920f0e441928e032332091c12981070f6625b22fec7b30bf91da61c683b50f0a082c3b449038c9211242ff41c5813e0c8207bc0f7038922d67d1812690ff18bc4ef485391821834377481585320d8c14945db8bb6449a38dc01d0a720fba36cc2551db1183e77384e9172d036e30780db0c5e1b6438d88018c1a2cba38dc60f01b618bc59c46efa4662b042bf88c48db31a3c2de82752206276c0e286270892449c36c871b0c5e1bbc32a471b84ae092401046ef85e244fc3a888148db31a3c13a81c50892440c1c291670c5e2f1a09ec5a302791b162ef867d0a990dae04e80ab0a4d0d7e1af836b02e1183e31a80da8a0714b453a43ef8d1e472a109c52d0d0506a604f80a90431040e70f8fa281b7140c30781a90426036c4da8103186e3cf476d810d07de102c3ed8b2287df18dc2968a751db630dc347880102c210a41f485630b3218e431b8eb323ee2024138924b0d89084e28180db035226d462b8103042614b461b8f3d1db618dc6158429024a0fbc8c3460f936a036c0d486d90c2e18240818c371e7a3b6c0868a7f0a3216cc20585930fb62bda109c5191e7e3e3410987bf0c1d1b6628189b50206315c06d81a90c2e18242968a75120e16643df8a7f0c1f146479f86752162492a281c10301b606a45d08d2a835326d406d81030a06183c0d489b501b6140c28c8639174218dc36a86d906f61bbc38d8579159d1c6e6018c5c8ddf036c28181a91742238a36cd01102522d0c36c86ef1fb624844bb807715191bbe4a889028db321ac45a807710fd1b567f9802f091906a64da80db0a06040c0d4860fa4aa146431c86370b663e342c98599180e1efc31682710cea07cc8c68e8f18da183c608837b06e9183e87991e3226506a630786090a06040c56a81030c1226d406d86390c6e2e844a0899311ce2aac0f080fb0af201dc36c81a88d8f15e4473460f8c12315c0818a4c8a073184281861114f1140e0818c61163907ce70f912681b707cc06d8b0282f73d645b58f6081b7183c30881f318ae26d432d8a4910a6213c38d88e301b624f44158a2081b715fc34b87710e3e1dbc3a487670dae) (ReplayFast.packedGroup 6 0x493436047a38f46277a3fbc8890ae222323d1c0f317a11e4e15387928df7078c4b1424b888e26b20b3c1810ff61f2204bc9f302ce293c04b824b05aa1a4c3b8871f1672265c4a2881f11d9092e04b8dc90496062476d83fb0c7a1b0659790811645092e04b82d50d261d9c38389df067603cc79e8e6c812f293c0b3809704962174516424b85aa1a4c3b8871f04950f160408a2c84970174514895d112e3fbc50940978c7a025c16a8ad916460efc31f8aae812f0f140c4824b012d0f1629682d50d261d9c38389df067603cc2a983fb0c7a0b5434987670e9a174459141678c72293444e894d02ce18d451682d50d261d9c39d86d70c6e0f1437d82391ba22b2436088dc8df70c943fb92651c2203cc0bb8543034607844614167929a293437d8f3d162e140c629816714591bee51682d50d261dc438f889d0c72253443683d10756085c52686fb1c1e385c07387a2929b18d431c8a4d0ef2288c4a68a1b15022b9a4a6c0811299288e02e8a1b00ba253631b82d51446281a44ec2d50d261d9c39d889d1496245460f894d1475307e16a86930ece18d43a682d5148e493c2e84a4b949a292c51d863505aa291c1df8637146d292e0c48a4b049608d48b48a4696d7428450d4a4d8d220e7469e43c5878a24e2081c103024d288e1df8a00920b0b545708ae7175e2a5204bc235012e0fec50d9081144523166de8905118928fe33d8ca2922719ec651843b0f012086345852d14991506200854085db0bb413c42358fae08d226bc0a709ad092e12a824a8eff244c7558821147d1996340866481430c9405042e38dbe0b8a125c77f0495140e2818b6a96fb166c6784a5785de3e624fdc5311c3525d63438b7c92870c8c8f049218cfa46422f4c5350bd1210600892828adf21042b747878f0e32521fec3fd0ba1244e489886b03d224ba481cd831b12113c6ca4841a2363b542bd89748f5b00fc76043c585aa24741df8922861b09cc186828e831306241e284f914590f160c4863f0789195617f8f2c878b06241268a2d24ca0c941e2926b033b042c3d6896d033a1ec21e2c841031209341e287f7145a4994493865490830f140c4863d05aa295a252d0bd218d0f160c4824d145a4994091832518c104be60984a5015204bc618436f8da206ca17bc0a9183d095e34584430a5a26b20c4c2d5031216f412a91450c76095c1c88bb91c063fcc66a42578312095431d85bd228a28b4932803f04ae0bdc70a8943024d0bde0c48a2d064a16f492b425784ae062617b83c5059206241bd831b24a609d4191868d06e6240c1b783b701963b5a1e2c18906460dec13a82f722da0c8c346837b04ea0dbc1b981d91ba609d41e286f50c9646fc91689b51a260a421f6c391217231cc49041899a920bdc1f6838b06360b2485c81cf1082091c4ed832513ba384c48789fb16ea06246bccd0d0a992dd610a80cb01a60aec14b49dba1720c6c63989da87db35e417b86371bd20b541f68a57884a2b645918a5716e937ee2ba858111910fb62218519090618dc1f64ded8a5a3cf461b810f0f6137a66f482f697032e041ea4de98d1614b479e8b8d078e111c31b8bf89bb349fc8a38ebc9af328b402e8d7897032e0444c4dd7864a466408788269bab14d43d84dd39c063736191868d06f609d41b9814322ae1d4a5c0c1e112210bde6e68b8105ee374c5168953164602046e44dd38ef214b42a6851f15ed2e065c08dcd920e28b26e4c2d510c32b644a2886111d92e0616a8a2d10ca2e026e3c57b0b0223626c9c253007e0d426bfca5d0ea60d42659cd61141d32b600e84471965315e2238ca2970301745c04665864e2974934878085ef0bdc191868d06f609d41b9915f0cbf050c02942f785ee19941c58b71087a171400e868b0cbe420c29b911f239e13cc7f3466585ee28b41928443195a094c7098a750302385c3ca42f785ee2194516465f8d1619948f7440d88861a2c11d840c85ef197c62b832507220284701843d05ed315e1928c569af30b545c04d7784e60c8232fc65f1a9235da2b9c3910f0215ca6bbc2d5121a281c43088969a930e4469ec2d516dd14ce1c586810a6634d6298805285ef099c53a827305ed2e0610b886d16c5197e5c0865f1719343620d840b14ba208a66ac95d16a2243403b8a008cbf1a34191827506f60dbc66a92130d91197632e865e995f08248d980e1036906de91d8e250b36166428d85090f0a06da512ca250c122872656c4430d1608ec657465588861a2c32a40199d723d340ef80830b56164400c4b3384e629ce8e786ed1fcd20060d585b885ab0b5469a4655878e19f429b87b71d063522206cca307162aa41a58253195905fe04d817e84af103412a834f04ae16f4539826f12d90b5668682d50caa200469e4937872201a47958e2903422f0c2b9c78f0036014a12ccb33164d092e09085730aa60964125483183ba3dda32aca731062195449b440d8cfe0c9c194840d22890b4e1698f7c9aeb3d847b3852f20322f1c20584a4939b273446f4d49807e3f72050c391014246626a0c253022e3d4249dc3fb1e5524de2de868b0886456411d840d0a723bec341441d9276183449b425784ae107257fc5350b2642a21f6ce9907fe1a2c22183ed1ce524fe57f860916091ac62a486b11ba924ee49f8609127534e669c8a788cab0bec32a4d3d9a1a)) (q (ReplayFast.packedGroup 6 0x1c1422285728e0b15ac2ce862d0c7233b2185ceb7114e15aa05ac38b07ba0f940e78e0b06163a2476991d106461a3c1d8829d044a37d40a1852d20161f641fa80b5232d08963478373044a1fac3db8edf0bde4092185c38b07ba0f940e7895d06160f22235c15d23ae051a185c38b10ca194a16ec86b05ba0c2c3828af308d611c46c04af397da118c5cf8bff09a640821c6c38d15e611ac2388d6a95e72f7c2318bdc871b0e345f04ae793e610aa339c5bb0b6a03543398ab789ca149254cc57d0b0224ca0abcc7902ae054463849318e963ad4234ca9908ca11d4234846f17f51f1e83087c720de24c2160cab708c62f4c5ee82c117052b262e18abe94b314842128a58957f217c3c88020956f2f7c5c282c117ad2a5631883b3076a0ab454a4a9988ca2a64235846318152a6660084711b5d2a565208a8f8b2616da53cc62d21d92966232804c91d3490c47447fb82421fea527c2ed053111ce3bc842488cf308c8be8c3a88cb11cc527846508ce303a527cc0908da36ea526ca8514b213fc537414b82962e8a525c06f1c1d29061928e111906314a46ace5f07b922ce6c983eb116d13ee27d88d509fa22ca24dc49b01590aee16481fd063648a4123829f05f2276c192877d05760a7a51ec8ef0c2a238251dc6eb1cc128de004804c946b25741f1490d889e013245bc781121913ee27d8501116d28a63d6804c892f125c2b94a238f0a3864315879f07c9179e51185e50bce362a511cd4b0bc6354a509d051197511562368454940f149427387a50965115622a8d1519ba393c633486f8c621482435c86b179a11ac6aa486b88e2118c5e5486995362ac456d8ec5162120b6437886b10e220b44344a018e9601324fac26100990e3e1c783e491d31bcc1a8484d9a42303c0a88ccc88e736c46d6847317f91af601f842a871b35b46b74165871a0a240b28fe507ca0f74718919903f21af433a82fd07911af635e884d01560f22461cd0f19b2318c7278c00913b0d2419382a081730c6c32d83cb1139015e05c830b1cf6015a455c8eb11d222ac461882d11b927ce1f4874a92f30074009812692c73b041a8475f8ebe14924aec09d014e08524a6c4e31b65009e0138025168524e614b829f07b90a8615083dc90930f9442483dc92631f1c83547ad8f5a24c4239846517cd24c65f884671b05116e7d2806b02460d42227cb4908b50026004844f209e2fb23fdc40f0ff524ae299854d0a9e103c08786658cca014a491cb110afa23ba48ec41f0a41197632e8dc11ae219846dd445b97e2365422d8d88922b19fc1fc45c58cfe17142e3890d94ba0d2a482c4fb156122766cd8bef1ace353c62e82e7017248fc766486d9b662d9c1f2444f9afa113c5f3485d8156391242cc0d30a4d21561a4834b007a37ca0b2c1651f7d1eb66ca8bed08da3602342c7ad06a10266342809890031a3c0a088428a3f1dec80541159e7a3b6c7738d610b26147c885880081070454041481f931e2c9c40f88e28d8314bc36083eb0b1d145e7c387b30f35025e2ba8fd68033145c04b8019044628b2423c8ff020225e200cc2d50d2a1d9c383801910aa33f200cca2d012e00644ef82d517a203cc1018eb915ed006600c885d0a2e21b442c82d5108d21b64fa885990b2145c111809690bb216442e8516908f24344ae8a13108e0c14636485980320b5434a88590a2e27d43b686af12ba284c31a8a291b8a13fc31d8a0090b3006402e89050032145c4ef82d50d2a1d9c5e880f30e5a21b444e863b05aa1a543b3870713be1db43578859122a43e455f8847060a18d469c491585aa24c449185710c6a29e427f8dc4920b0b5434a876713be006428b8bd101e60174396886d113a2414570892b108e0c1431a8af2920b277c16a8897a1a22f42436c9651482245441f8a3b0c7628dc03b8a3d1ea63d141fd917f1469145e591809710da28b416a86950ece0b5428b8f7290db0b5434a87670e0e006404b89df17a203cc482886d123a0b545e880f30d2a1d9c383922511fe43e444b486d90da0b545e880f304063ae457382d5244a25fa482c01913be21b416a8bd101e61a543b3870700ba241448ec93921f23cf4564490585aa489444ec98311fe20fc44bcf3d12f121b616a86950ece1c1c5b5895c803318fc31e8aaf05aa1a543b38019012e21b43a684f9140e3f8450d485585aa1a543b3870710aa277a00cc63d0031216648e90f9151d006600c82d50d2a1d9c38389df067603cc67e82d50d2a1d9c3a68f591e8e0fec2e88ae6803318fc04b82d50d2a1d9c383885900323ffc44b8a01030a2a5244bc63d00320b5404b86950ece1c1c42c8fff1c5a0b5434a87670e9a225c7f08b22912f281c0c28ab6803318f444b8a99012e38b4547857105aa1a543b3870710b2006244bc0971c5a0b5434a87670e9a225c57e8fe1157d225e04b8e2d22d6025c16a86950ece1c1c42c889687ef06141fb485981e6044c42c401995320b5434a876f0e92241400c8a00912f0b5434a876f0e9228b457b8019161d20f67758cbc8f1b3afc41e8eda8447095411141678f1a059c010488d822a02243e8488987f63d4a436c11b07223fc2044c331054e0ea485e8c528107080c0dc8083011238ac803855490bb2ee404b47fb8cca0d2a360c52f230a423204bc8ed012e15e456c80970b022a0c76d83fb171a) (ReplayFast.packedGroup 6 0xc3c12a838c80db0074345824a80af009c1c5806d00ae0f741f2820503e221743cf90310ce902d608e8687071e1a0c0d582290f6d015e013838b016a0d2c08e812100da013416083e516ce37c4271805685832b9c23442bb8a6e407c34184cf0b92190205ac06d004e0e2c05a819b84020f9205ac3290cf61a041c589ad009a00b42e2846880db0c6c036819b016a009c1c5834b023a042c8a48b710f223a944568e5a816b01b40cd8345064a0ca433d802707160c3c18c82530d3a02d4100816b027e06e405682d3203646220cdc027071604847fc880f0696364c3fd842907d60c3c18c832905a61e2c00b406d863601b205cc403080a25c2036c38b004e380c64a830f063201b41f8878b142101b61c58027069219ec8b9915d1c060d4408580b506320c3c340806d03ea0574056856d0b3a2842036c5071c1215b40ee806c816b19ec340804d115a26b44a6802d08c9009e05a838b004e02e41ee83b11986045e6b08a10817302d434780b907b20de205cc0b5004e0e2c05c903f0d1e0c8c744885504f60dca05ccedb220e19ca05ac38b004e02e47f283e5042202d4160824704a6066c1a587b7022d066e1c5802701720b041f28211016a3f94340811785762bd205cc31b016b02d412680b5004e0e2c08b8fe507ca07f423580b906961a0433d8329064e15a41c58753088e24e205cc027022e02d401e838b1fca0f940fe846b048e1edc49c868b0171045e08b80270fc20e2c013834b12360c3c05a83290ea6066c1ec86a304aa466479e823908561bb431882ad03b231d4455442b8b6e166c7bb419b8cf61a0426c83df03fa02b423584450ad1045e05a803d004e0e2c12a82470be20f6408b819b084a10ac54a801d098e3ddc5be8126833702d42f883d9061e009c1c5891b048e00f40cd878f00b23b5c22287c70099066e1c58027016a17c41ec8117061e095401e83450dd608e435183cb10aa049c07085fb10ca0ed40e1804d089215bc461882d08aa2e245dd819b175117ee013838b016a17c41ec8117007a049c0708d610bf601343d686eda4163dda2f8c30f004e0e2c48d8255007a13641ef815d03fa02b42cc866f024e0074215804d0ad611263a787ac85b73b6c1f48bf8816b0e2c05a82c1869219ec340835107ca22740ae80b985b615a205ac027016a02e4013838b1c06330c6594117925619ca05cc3d90c6219ca05ac30f07160d441a48027123619ec34083df02ba07f42b480ad08920e32013c38b1d4a009a036c0b9071d009e0368027064647447698e8907161b6412380b5022e07cc4a191a502820ec41dc8cc30d1e1f8c3db8fc90b1e2bb208bc32323a23a2412387e30b9219f41f780a4816b009c347832323a23b4c805810f014a0de41d88a2c80db0b04013c0270c6e045c03680b48b8b138c43640b5871602d4112406d80da0e2c22385c506a20d2c19487528b8b01b408b838b05b70a6401e8345048e2afc2f88296822f01b4013838b129a045c1a8834b0dd60ca401684cf07e21d4a08bc02705b601b408b8f5f061e0c5487385c504aa094c3ad84cf0a521d3a08bc06d089236cc34582db004e18ec026811724fe11a208bc04d00da0e2c016846880db009c31b82db022e009c1c5870506960d241e1803d048e070c3ab85730dda0a5c60d8045053e02ac65283e31c0201b2376c38b0e0a0d241a5803d0786070c3ab8573048e3dac18783190dda1da4437890c8ed32544520901b0f091d5e4568d988e0b0c94194867b0d0226b46a085730ddb32942fdc631141d045e013863705b6009c1c58865022e091c12985fb069641b413d827311a917ee34583450f6e1ec408383c6822f18ec432868b07160d441a48681065245544d681170ae6158c6528de70bf60c3c4fa915303da1bb22fdc28f07c609cc0ee83c88b8b0e2c1a4832712720c3c1c6456f94262fc216dc027071624aa013c027071615bc191868f1dbe474474486d9124e091c1608dff231614e43b590028583373474440b99eee141a013c0270a4202e418782db0bf60b042e245fb8ade0e2c2fd824704a622dc1f480270a4228a22fdc2db01720c3c2e2c38b071915be1c580270a4224321c6c349052a0c9c13c42db804e14841c582db088e0e34160838b06a24764130438d8b8a495c19483271afd0b6e013852107160b6c1c682550d160d24340862f0bf6158a1c6c42513e90b762128a3685b70e2c2e292570d160e6465140b9804e02e4290822505830954212826188d20132112c38b053102e60138521071602e41a88247009a24e41a8825306961e0422383290cfe19ec12391990732310c13087a1151a0f746698e2f18a902e61cc838b01720c9c1a2828f044a0a7c51a8278844b02e409187810cf6043c2968399049502e6087812307160d2441380b5848e24e2013cf6f0636009a036c05706961a0433d856280af05742b5402d9b262f0a013c38b016a009c7448ed323a20c8c0a08224804f02d41cc8635084a0e2c05a870507ca0f74105885d0eae073c1e482fd009a0bd431c809105f20b6c66183990cb60f2c036814904c20e340b8855f005a009c02b402d85822e1c6048c0d17fa2e9c0168b9080db1d5c026820b0c720244036862d0292196c1e5815d04c20e342748ea101720b0462782dc85830b042b7470587ca0f740e783250ed24664701811702ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde20b2c38b0dd20c3c1048f3704a6246c013863102ca0b4c1e18785036a142424e83a10b6e008c11442c9805a0a84123837504a60954126838b1236009c09382c905120f741f281cf071a243c1d987850c62142474c83d8871b00b4150824706ea09541c5802705921a8c14483dd07ca094c093801d123621743cf838d085a12043188b3b11da28c432e857915b10e36016838b0542091c1ba86a304a6049c070838d1ac22bea1c6c2a1005a091c1ba838b05920a241f28027068a21541c685b11d610e361c682a104720954016824706ea0e2c164828907ba246c1f2885d0f3e094c09380e11ac228c41e9865d1ba2339a1c6c02d07160a84164828907ba0f9448d885d0f3e009c689915885930a8412a802d048e0dd41a2824d071a243c318802704a6049c07083a905620b242848e9909190f8e1e989cc87b310fc241438d8542094c016824706ea049c070811686eb009c68685330a990a86016802707162aa476c8e030d0219ec33f83271af2059445a8063044a009c554867f005a1a04193838b1c063b646bc867b02ca22d4031830f1db20e2c013840d0719059648d86e9062a02d679b86e904123ddc0ea81dd036a132c7fd402d871602d41a581651da6094c016415d80ce18b49298ac2816b02d40b2838b02ba0a841d8817907c609ec1ba438f9ca23aec0c94373814a1f8a150c16504a602d40ae810b068a0a840528a2c85434024508415d816a05941a2825304aa009c1c5868f071e250c42a801d06e60dc413d827f04ea0ee41f2821501a607cc2468631085902d61c580b521723c9c0e7815d03be0c6c013863702ca09341a2825304aa091c11c87b71bfa0a84006812103e210ec4ed862d0ad6164422083d8893715e446c444188920f6e6738e630d8d0f661ec8b3b088241221eccb15153a2b145818441077d0a8610a895d16ea019c60d429d8c460ea2114c5c90c5502d60b2824d048e0f6400682530f6e0a7402e80b50942271205ac3d9053a05941268229068a091c006805d0b9202d408583c3028e126c013843b024203cc12a838b07c615ac2c885a11c1a39743de84e50c6218ac8d083a11ff60fec0ef82a108922304840887885430fec15088cb16790a8615083d30d2641243b38f5516050a86150904916250a760b2824707b20034114838b14220f6c7b7829d16750f6e1ec810b1422155c0a38165049a091c00680270876048424d822904aa08e41c589210ad610ac14e82d50b2210ec34987670ede1d343a484cf23420fec20485d907b612da267c4950c810a762508e9f053a0f9225cc74d05aa174a25bc2d516162b5c5938baf1559126e0b283d90ce2042c0138345048e094c21e84878f6e1e543458ac908d72ccc62144558a0a28ec26743e394960f8a224ce4311e510ae43c8e6311810f661ec816504a608a41c7812701c20b241c58865048e009c49c8067042a0f921edcb030db62a92110c6930ece1cb43a683db0ba608821edc6930ece3dcc574438f82ca091c1c743d984520e2c424438f8716009c0878d331afd08a60b28289061e08a4338838f0786042c0a380270876122c2ee856a87a7184c3068ae4878705f4164437986f219021c7c165045219c418c830f1422155c24d878a86f31024282848685832fc46838151198908a6160816504521d4c0708319061e009c21f80ad0592496c0b282290ea6038418783190582009c21f80ad05920e2c072824d04aa1dac2b3906914210b261da8e0e85830594114838b04aa091c12988b70512009c244848b098e10b2150c9cd127e1ac456842698c1a184c58e424b8baa1524567422982ca0a241298027003a049c205843b0911088649e898f154a12dc58141658716009c110806302c908861c5822106360a62110c38b05320e2c744830f004e0d441a48329044232541c68319061e19ec340843d0452454a119c4e71f6108a6539883703ea08a42b6866907bd08a670483de84430e2c744830f071a0d2401383290cfe19ec340825708861a14841848714e619343188fb082cb0d24744802d9226009e01680270716246c0b183991fca083c1448283061e074c1a88349211e479493a859b0ffd058e7d2806b00620d42016c38b0059033616c8633046500ce6df8d571b7209a46da402d806600b401380cd04023efc8ae40cd96e2004c01388e9019900ce16480270de623a40b28350805b00cc01383c304aa1cd42d6867b0cfe058c0af8569005a177a0b1c6f300620336110806a80670f6c01940579b2a118c6c14033804e015c13f82890066091c066919906961a0433d867f06521e04313822900ca092c0b1802d088a3d7c5118ea503861ab46ed8f5f099e33520b1c3e502c615a2125c3e317aa058c2b48aed1ebe01c2114c027051223a41f240cd804e015c14483d280af3a9401383510de60f94701804d0692009c1a880310f020c9c33f867b0d021ab4066828305d601ac313839902be070c8f285691b3237ac6f7802d1ebe133c3158d9514da21a2013c05722ca015c8e883230d1e009c1c591e71d7a2dc48a08edf0b921f1c5414057804e0e2c0e984b9004e0e2c02b8787003e16b4114820100da092c12a82a08497009c1c58057040207d42358205061e0f0c056867b23ca13bc651422987160f94013838b00ae1e1c00985ad0c7608a4089915d05a606e2114c38b00da) (ReplayFast.packedGroup 6 0x141621d8cf689f7002448382c088b728845198a090996185c2029058862f0c5c22d8acc899f18c4516430d8b261592160c2c10c5e28b2160ca21145a0b04351830d0472133a26ccad115b5133e51983c31ba1132e519857514110c36004847f061a0d22160c02d058237dc20642c1801211fc50882c10696041c6ea42c18d020ca4160447f84a63eb2176c29905da0a52186c68106520c3222dc401080a2a8a18bc403080a2a42186ca11058301c42508572830f2a6c5264009805a002418b84cb030e0c9470191991ed6094c47a830d1c26314422d82c11c0646641298247064a0884564804506ea0a5a22dc3251ed6380c129919911ea18b470941878d4628cc3518187005a0d463198018830f116c1a88253048e00b4265840d142235842c9883d030e064a1bac56b08fe16ca1a8c31700120d244b1806306a219ec265837510862842265c02d042e24645af44b98496392225bc1e303c2290a255c60711dd11b630989cc87db373c7dc8ace878728846938a32862f0c5c129824700120f0c1a58a5d0b461d721e1c345180e3da21c5c8d703ca227a18bc00906920d440918912822f160451940098012045c4748163019e16ea186c3252332063647a8f24824f0fb451e4117822e0c948cc82211c06094c004802d031a049c4bc80e11e4a0e9462881cf08da16e20c6c1171c06091c1928f6b005a063431682670622051a0c6c1172332043c7018247064a002412985a30a9a29741f488b3002a00b4500920b1dce0a820a3c297136a011208bc0090786051c7b5824d1fe21a0433d832912f2045c8f2859b135a13bc8c5830d062e0a6208bc0e7022d051e0c6834b0cf61a7c016818d06a20d2c129878108aa051c5c78898828f0ca40168147014e0b041c58c1a88db47946fc856b00a6217c76e445b805a115631683d88873367c5fa846d1b4510567dc88c8831b1a8c0c6440d80322cea0c6c02d07b20f0c004862d005a4a145088d610b2603840c681930582094c14c43ed8c32185c46f43c3878610541a543d9803228ca1e1c10f07b215341e18b971e210f663408d348787043c76d83c3071a28421e1c40f0cc90e3e905852501560ad4503438da1b6304a1c5c67b18ad0de6456865d166d0dd601688550eee0d141608298801300b400482d380321a8c59d40b5813a09e2004c6331d4a0022036ca270c162882004c62d0012095405a8253048e22b40368e5a859f22b48cc8e5311320d2c33d8681233231d40b1828904fe027484b821d2422356c4ab406d80da1e04564406d915a14dc0368e5a816b18b405a42c991c222a446740b5805a00241238253116e17242d18255042e02d41928dd70d061a1c0e182c902c6409c0678631009a365427d82cf15323662167c4fb059e07845b142cf94722d42164c009048e094c2d188b710de01344f9854c8583029c04d83208543063c792422181ce38241d240b5916e02d41a5867b142217242508a8c816b22dc2e4801d0b46085c1a280b515921a0c343804d0386088444c82c102c6033c04e809f056a195c11484ab1166240a110c1470ac2026c294845b0e95002631682210d0a0d447608031002600b47018349064e19fc07180090136051c0168e03042e31ac44c40098c620a8429082c9059e02ac225800913f90b3e1909238859320dc2538d7705310a86053832105310886316834906a2038c701832714ba02d4110809d0136027c15a81470b4219fc33d8c5507e2111c32b862a84430d4422d8349064e29741a8812306920c9c1348447044109a651f83488443293c40441658c0e264205ac4a1182500b6016838b016a3f9426c830f004e01a4107817303b235042848936816b00b405a86dd02ca0b5459d4165805a1b7405a8b3b005a05941cc8223071602d46648e0304721a4c3b384b91645059651680b5805a350405a83250142007c2e4862d0fc602d40168165005a08841cc8f6f15f62b8c2b88ab884b32b742b88b12844302d4016822102cb0c9401380a1087633dc00f8865008a009c6a0801f003a01a41c5829702ca064a110c0b5005a0c9401380a1087633dc00e838b2332380c64e84f91a82063c1d483a505ea0884204849708a908867b78afb005a02d464e84f90142009c21d85c9071646644328399044603cc70182390442092e134825884430884349848f0ece46843a6873b07f6092a112c8370bfd02d6016838b016a38c40838ed9048e0c8c36f8d41004e01a4347903f028207e465487e30cfa187c57640b5805a02d4013806907160fb432940b5816a0e2c1a5867b0d023fc40168d410ae6007c0138f410876158c0fc820b02ca0f7470c885d0cd2394458d41659a82009c18785dd126d02d605a8345049a00b46a08573003a007c013838b0f2210ec3db863102ca0f741f28e1910ba0e3c7008ec882cb35042b98027059e24dc7d884e109ce08a205acaa9005a35042b9802700d20e2c112867b0d0210ec2b1856910623f02016c027071600b448d80b506363c9c85c8519039e19d417e8669202d02d61c58027016a3b4c1a8834b04a6244a05ac38b005a074c01380b505420d141c5802d12360b2442a816507720edc05685090b3216ca164c2a1048e0dd213dc15b1a0d05961ee827b06d902d61508255049a091c1c5802d1236009c1648f370dd20034187828902ca02d41e187850872)) (q (ReplayFast.packedGroup 6 0x686284848a82bf00b416981a1001202d470183251eda00b412a880f01461a8c02681c30c62057c0b191011af5057e7018325048e01141298297108a057a0d0c0b5064a0eac1d182b100124664701825316e2028c12380451eda00b40458f0104aa203c351804d038618c4212815f2132064c481415f9ed600b460d8321013e057a0c9cf9d0b7102d635181a10d46002405a834b0242042c1a4825304aa091c7b680a30116044c3188a330786282444c85790389044e2c98192816b00245b880130cf61a0404581130576457400480a316e2004c193891301690aee1a2824d054b0ca400b86312266023c04d8194816b0bb440480b502c5071634981c50ecd028e00480a3064a380c8cc8b7104a6042c3c840a38012028c1a48f6d0696091c129810b16e205be223848681471a2c04580090d02044c051800916e2002434586810652310c223862705f629cc318862f0026244c2238c430ef2109430d82ba82273b9c2c98b7107e2158a051c11302dd022e045832500123dac02e862d014508760c2853b0942163a051c0a30116466419280091eda088470182471ed62dc40168c4310a2011410e9101056a3b8458d8af5045310ec2b5421d81160c940048b711ed601742e4802d0452203c7018255014621441238c43008a46647b6822104720e941d1817d03560a942208c43043a0b0421d8e5a858315ac70685a10642139432e909713d10ad60558e76845314dc53d40a3811600241928f6b00ba18b4004808b064a3dac02e802d014602641928f6b16e201742e48e0304a6091c55f40a38c3a0e8a04cceaf05fa39da045c00916e230cc267808b087628b4160808b07ea0fa48a280091ff2028c00f8099045218cc15a82eb1b86027457a8fc50a0d0b06223808a85771a0448a408b811628b20d0c02d0819022e3518013013200742e4808b0c6608a40d2801f056a029c0168009013a023c160853b07f20fec1b582eb0c5e06846478291126e08e415d42c1832a0b020e2ca211412426c4ff4099801202640e28b710c6218dc16741c5801207145b843ed847203cc1f641c5838a18b4351802d07b107163518099038a0b3e2238650838b18bc04c8009005a0b3c59283f300d210f40e243f3801202641f48ff9009a111c2658e5a859f18cc04c843b001202641f48ff9003e17dc1f98013005a13c402688ad1012057c0178bc511d2396c16783450bd9028e1f88b708133028c31b80a3081218c404c8650881300b4051831d8c620f62160c1b52336005a051cea5014509a604e809f0cad028e01684550012028c5928bb9034201a418e41a18a4211cc0d040a3814628fc7b54233891608cc14c40a3986600243bc8409063a018c05183fb04d208e412a827f085a0aee15d862705810aee31383c30575114617883208147028c241431d805a0024244848b038a1d8427387c50a4e0c7414c80d30bea2dc405983450371102600487790a4227f416e874b084a058c3178f84858310ac51942bb944242ec51940a389ce028a0e2c66d0cae071460d41a189060b7402640a38a4e019c244408b89422842004c2c1064a0024050808b1dbe0fcc0d080a3003a13e4016863104ce029c150855d0b11088e52f8a6b105d022e0d082c10012028400e8325005a088c045420d80ca08340b942239dce33dc150408b8342028c16080090142007c8cc847f005a1edc04586a308120fe42e4840c81170b04004847f0142028c11184f9005a022c34381fb8c6210320d0c0a305820024050801d09f20c9423f802d092e125413380a70541022e8cc801f0f6e0c9405985630d061724133809d011618dc6f782ba814700240d080a30d4607ec160431d8bfe0c2e3e2829683f7028400e8325005a14141508ee709421032051c1a100120b04050801d04460c9401680a307e23b7c7138431064a1a2c2b08ee7054207ec5be817309ee015402686a306162bec2ba8ab886171a8c212830b062e2dca185c30b0c22185c58e430b8e5611e20afc931241a0a5a051c0090582088c713842501424664192802d0146057c00e90550ad6468462887b91e49028e16080090142007c19284f9014606841858045063a143414b8ecb23561efa185c02d06150c7616080090142007400f84f9064a00b418e82a10a76406431687bf04ce0a5c8df8044863b314467840a380120b041118e27084a0134050801d064a00b43e3806505ba482c29282a109c2139405142dd88a643842288daf08ae36a20d0cea500120b0405082dd0876068416e800900d20b04050801f09f20c94016848b0a160c2c02282970a0a1efa185ce03064a116431685ff1c2e29d216ec02d00120b041118e27034213e423f80931c0608e4050801f064a241c02282dd1ebe3b7c2b08445063a0c2c026846320e610943508b73225e2ad48718aa488c741cc5bd8be515bd0c7614b8173063a1b8c3fe42dd858200241118e27084a0b74185804d20e6114a185c2c1233200240af80650615114e2298db685bb0b0400480a1003e0c940d08907008a088c713802d09f20a5c188831d04ce172421291a1093a148c16e44598c8e192c13341a19d4a0682229c4531b5a11646d3445188c611446da41a185820024050801f064a13ec02284f9005a06841b5852100d20a5c06a832083430b0400480a109f6389c111850700d20682283d0731cb5) (ReplayFast.packedGroup 6 0xd1c1c98017072200b401d8281006600dc3198631012500ce6e181c30c660afc02680330c623acc02289608067370c318804b0e9600cc1d1896080973b6c4bc9285089602ac13c403b80120d1c1498343072200b4319804d00760b3c01f8ff50c623acc21483e90e96045c06a838e807718c43e3846909c6483200bc02b00120e441c9802d002e0a2c142803b081a409c02581b9069e07dc103883719e9012e37981690b7500ee0048017051600b41c98391081a00ec04540439e7a02d201dc031068605a4035803b1bda07b201dc04d013e37b42e18979116a381c16e401780120e4402180170c7e2084212401780961de402180170d16376200bc02b0096010c0b7819d0012063c21283910d0219ec19480170f022f0c2358626802f00ec00b84c11dcd06760f6804282df010c025800907220d0c090811d02161af4420816e808700241c9802d008609340ce92650c660f620cec02d0012010c3198019072628cc004804b0086093408e8343033907ee2e1826f0551063e016832524ca091c1298e1302ce06043c8411781aa3b84763832080870024016811700960024026818f08d2010c042c24704a60d045644043869e010c33d84e32045010e02186311eba1d0c0dc4043808602141cd418f8012012c1308343068e170c016868b0d0614dc0c7826f0019063e14987c5094d058e3e982928097012c79e8009068637b2076c26f052503961378368809700241c9804b1466012c004839316760394192802d00120e44015897902c603b40c7863f0066482c7d583a51dce314a0c7d2851c22038432084bf1dce0a8405381d5217d03b60168163064a170c345885f01da1a0a0b1c00907220b3c130404b80963cf4025802d00320134072800907260e4405a40e5864a499412382531591012e016801900120d0c42b804a80df01bc14940cd8b8609bc0d285f50f1218aa037c7c50bfd012e0048343068e03cc0168019072601340158391059e03941d5845b074a0e8c11080cd05560a0447a8037059e03cc3e385f9108601bc0258dfb199a303c6908151082903960048391005a013416780e5078237ec21c40e5805a00640048391059e01341a180cd0032013416784690f8e17bc07280ed8a6a0a84318920a8097049c30c86170b02012c4c540cd86860d1c0168293019a0bc43e384690e9e1f1415590bc819b170c253408b9e7a49940b1404b88ce32c4162880c8067440415a8524805700241c88393005a012c0e180cd204e0a3414582850066065c19b8779115a351c6348d711ab200ac74d82c5043e090a019c033146601340e19035031d00ce076832524ca3fd40188169044201ac04d82a104d244040e18f6107f607ec86d842907d200cc10d808b0549086e10d804c806700cc6d08d5706aa332a152cdc11ab23e8459a421b83861a543b3874d031e16045d0857b059235cc468418f842e2464690415788ae0132076c163064a4994018806b11ea450a066c009072600b406680ed1e79051e1c5887081db048c07681fb0a420c4421483e90e962a22076c019009a18c4290874b0ec60c42066c02d00120e441c982ef0819012e0048391072600b4076828d05160a140ab804b1e2608d483680351785012e0c7804d204e22b4025834f0d0219ec67a906d1bb6051c21282eb00320c743278d471ae231a406682c512c1051e0dc8631239e2912025c8ad032e01341e0902700621bcc0b4806b04361094175831d028e351c6908d71009631a210dc63100323e141bc4157805a00241c9839101da0a341458285031e0134813821b069e1a0433d8cf51466006418e864f019a055c4b0421b831e058c7fa80310686209a0c7c32524ca00c40b4806b01363c9407087b3031e35740908425115a0134175801906d22b220c7c0e1013637540c740ed80120e4c016839105ee0b8c07682350fae0f64345812110060134318885718560d0431990f3054a155c10d831d143d086e4b08899029606b410d809d01a2055e90882be8297055c0a58b92863b186430b8a1c854b0a9401d80168333002408bc393081903b6016800907220e4c17182f707b2085c02685c30c6214841888eb318561d2c1f4802124ae297401d8f5901da066408b88988333066448842e3864a0bdc0048393005a0b8a188c52104c10bde0048393005a0e444568a59063a00241c9802d064a0bdc12382531592103217dc01d05410bde0048393005a0e444568a591aba0c949328979059e088402687c708ca253429484e305263c9470385ef01c2063c3128e6885df22b43188a5885d721a418b8dac85c7215c20642d38f2210b2036c06d1412288420282c0859f25e435e42c19466226451085d10b02417215dc03500d50a5e942896c84cf048c3cb41a19f620a620b1c04d016b244450480b508b5057e079845a828f22b46d140b581f62262051c4a924020bdc3da408b949a2a6c49140678d16170c34185351421002601680090116019c31680a30c72099c4ee8f3f064a380c188809d048e0b8c0b18146814700b4351845500cf02d470182550012203c045815f0d4600b4051832523323db41108f011ed62dc44a7843b0ad649d46288f25035e103462886a30342019c14480ad05620a5c479888707c635a214bc4b9038b3664683815319890686351823918d6068415883a305de23cc44383db1ab5))) (q (q (ReplayFast.packedGroup 6 0x1c2072c4190d89033618b81c6810b182c5834063a14a1fb4356809101260a4c04e801104f100b620d8f52802f00b400b892706a1014e01087b701be159a00bc0170db2005c016802b8c5e006200bc02b002e18b40c4401780a61a3c04c80852332380c19180631c260384123802b002e1b9476d80cc802f1a3c84a83bb0646380c123801713ba01743be85b70b321efc53c40cd80c6014c04280990d1e466470183231c260384129824700423b7c3db80a1a37a23d2042ca2d00c718b40154053805600b4036402b801a026401583230d1e38c476c8247021e048c01080b304cd00ae0068323013200ac34682750312170c075915700a500ae015800d0646026404280630d1e033470191991c2642540f9805304a6040c0be83bb01663b7c02e80a112a503360428a2c80c700341be832301321a3c626814100c609b43f58edf00410286284848280c70c8c0838063069902160068323013202147019199048e094c05087e30b922dc43108ee88143028404c802b010a380c8cc825304720394066842a81cb08745b840cd91ea3582050c099001a0c8c0428e03048e094c3a280a0810b28440908253001a1a3c0428da50216044a042c00d005602141918121048e094c3f185c90cfa08e421585930f560c32042c085001a1b7c04c80f0810b0394006406382722d4c13f817080570034191802b00c606242e1900a80c7003404c802b23ce0c8c0668e032332091c129810f010a045c0314085813203348cc802b1c06091c07982391c4e00348f380db064600b409a80851c2104d60158099019a4664701824714ba094c2d180f30472389c016800d23ce036c250858f010b05dc34987670dae373c49e88e3010a2922037c1e900dd048676c800c822f0294805411386460142015c00d01b602640158e0307da4662015c00d01b600aa078c37d064631340c8826d0fc6029433e81071d2500ae516802b0d31039601691a5189a09c48d88ddd1e31033604c8b6f1432289205ac57f1609026e1fd907e81330dec006408b8c620062042c1e1034501be0f088fc80db18b400c40678c8e00c201dc4b7007607a449940639c22005c6294045814a2e6a01dc89f096e245a00bc0a7056e42f2006c009072600b4206862d005a0664317802d00120e4c20680090726005c5198633002e28c401680090722003400b803b144e183434a87710e3e25844fb8a2121020c141fd8235170100ee0048393002e28cc0048393002e003425c869500571d9c3a68a0914423f843188a04802f005c1928633005600ec11a8f130816106c1238782807700b4319802b008a00241c9803b15f5012e20385471fc10116192818519f6053a01dc00d00120e4c01d9265047212e46e88aea80770034004839101e62bac01d86950ece1d34318804b1571010e45d88c9175e236201dc3d315de1824574402b805a00241c8832500c6005c015803b005a00241c8832500c6010c9328f5301e2102c3a940439f520c94004802d068e043c0528edb00860da4159826b094900ee01d926504a6091c411403b864a043c1508c51217a0acc1148a5c805700b40048391064a018c00683930056499411c828b008a019c57d84b90d2a1dc438f8dd10075019e9328253048e00b40048391064a018c0788112808b085c02288f30972052a031c0e71e4a07641d2404580ce1dc438f876709723dcc01d402b864a003400b8009072200b41a3822100da00ac03188f51e4a31441ba402ba50a0114149811700560e9447a803f091901b6006800907220e4c0168217097224645b140678d2e214c34a404b9f723f842bc88ba807724f440f8a48801b00b40068198806b00d40ad8153173900d65da8155192d0036004808500120e440064033a4e202b2018c5c322750036006834f002e19ec2218ca2801b00241a383430062047400681fb15910036318803100120d0c1a385c3002e00cc0068285006a2f6483a40358216047409082d322b10036085811d0242342c01a826f001a122421680cd0165003621e800c806b00b4149806f01aa10f401a800c806700c408e800906860d1c2e1803b12d900c600483430b86495c0048031002e018c01940358b8609bc11b82af1b5500c601880090686019a018c00906860d1c00b8031007600d4021c40b14b900ee2e180e4806b00c401f800900670d0c2e18391052d00c67ee8016805744047704017805a00241c9840d005600c40048393002e0e44019902705160a1401d804d03724994103806b006a08d4036403b868604843798169009a01b408e810b014a04840f6804d06d200340c982dc806700c4019877903d900ce0188235005600cc01680090726005c02683910076091c12983410086059c036404388d21f1c2718f9d0c6204d201dc04d24ca01b2019c031024201340f68633006204840048393002e0e44036810b023a04840048343068e0e4401680a508d2045c1498dc3008a0e8c90e801f01320ad40c28f94806300241c9802d081a00241c9839100620134019828b007500ce01880331e7a07b201dd265008500ce0268017005600b42348033064a18c490587c71ebe3b7477382fa80671f1c7af8ee7142100c60048393002e070c0158391005a0d1c1a1803300621bcc0b4806b0136013401d83fb059e3fd42dc859305420b0201dcedb031a057a019c0090686) (ReplayFast.packedGroup 6 0x170c34582a90c3207f402642a99596237a152d237054a18347ed8ac6854b2b2c91b42a19352273c3458619009a270c2218593214d094e1348617009a094c1ca820f025a04860348f4102423f7a129c06301ca09a430b804d0c260b5409488c504a60a842e1868b03fb00c4221864f0c022d5414283ff0a1207f42cd85b48543184c3488a9f083a11b426c84070af22072129c613118a04a41298b5884d309a479e80f3162e2f4414bc009138d0856034821484ff1a5480683fb1ec2271a134c0e504ca105c1348279159e20e449e4279a44a2f444be8101120109a600489d3138205344db426590c20024072826504cf40445e889bb111e15e47dc426584ca18cc11442658012098644a89c1098626da114d225045109563198b3884a726f42bc8890843718cc4ef412d8012083c034812c842b033c292412d8fc234dc096801105d9084691289c681f70074009871c80c7018c038c62d05a9018e31c915b00c601c4324864b063603ec09f8f3f04221e7a07dc0e5001203ea09fc13f07c103ee41080fa80c718e403140fb81ca04a446380fb084a31f46448229047e08844db41e3870a34ba00ac5310029072e3dd921a822f002475441138d9230ba085c5711715018e07281cb0216018c663811300c6331c10d91fc80c7002403181e3022e337a0f1c90112aa261c3f38886822f094c5ad410b82160c6c3168063022e3a3c15f89968397039410a8395198e078c34987670e9a072a10ac0e503c6018c34987670e0e002410a825384a62d4210ac88712023f344aa418b8e9a062403c818a831326dc4ec8c770099042e072818900e2042c66382150226086e34890731eb2436c7798a61071908560858cc70d261d9c3a6810b072a03940f181cb8396062a0f1c62d1645072e34987670012094c0318c5e8217042c0e5418b9326062c4b7410b83120c6c08590e50cea18b428587851459042e038800901ca1a4408588291159042e038800901ca1a4c3b3874d0e0e086c316804d02161644772812e8217042c10a8c77153a247c45d81e31909086e0048129118e322a0c5cc7712e501c60e5831b10f601c2048c21b159d01c60c4807103aa3582038c31b2002039403885931016040a038c18900e20f5c6cc40718312002403883b30efa2a3a038c62d01ca01c41e482b9013a02440c541898312072a129c079043d0856471893d1f9a274a0e5c62d15ed06260c480a706360f840e582150c5a388a10ac1cb03a202a43168a710b15062618d818923fa094c10a83e084a718b4516862d0012164c3848ee683130c6c1f080d30ce904762ba82648067124c01940718a5e35d408e80710311093620389c0848f48944b94243a44a08d20dcc0310c9e48ec2cd81b8846b261c4b98baf12f908a64438973098625f207dcacf11c624f46018ce70d2603ec3b342218806013210fc90900ee26da10dc93d04ca274a0c9c1910f0a064a0f6c5191c4905a628c909281cb18f407281ed02d2053e2de814f227d05a607281ed0d1a18d42de81690c5e086c89f8275220618047c2847d08a20a4a10dc62f01ca07b431a816904ea44fc88186271f0a109c2288750840f15d420089b083ef1a3c0a1853915d907b631e81f703da18bc59541f78c5e28b40f68a810c5e2bda0f6c1ed249a07b407280091a5605da0a7c423029d07b63178009001a07dc0f641fb870a36620fbc62f01ca183c57b41ed9992277c56c82651289071e1958d2c8373142471241a787020804697419d8252357c0ce41a387020b5a0cec875190d0636712818d247504be5e38f591ec20fac0974199882215320c9d19502cf31640b3419184123fea0c7d0a31ce2063606a8ab6831704a46b28d4718d2322c1618874831304747a9417d8a5a1a3c0a08aec82ef3cf461b852d124a0fbc092416f86fe0a3a0b4c0e50c5e28b431e90aa82cf08246578d3a82bf0e047f2414f8822147a09fc1fd0fe1039631e80e50c5e04fc595414b85661e0a09fc62f15ee039431787730031031e297817f0aa646cc7da809d018d04e600489a6826b15c454e41238aea26ca090cd3724bd0476492812e81cb18f4072862f0056002400689df17a22dbc1ca8e6c81cb18d4004811d01ca0034015862f024604843d18f5882472bdc2978f5920323d8490a910d0d82304c0c5886302490486570857b14cd04763178b39023a18bc5578009001a1a644a2876715ee1cb438389df132e2c3c19d84ff01e6222425d411d8c5e2c5c57b4059827e0162089c1130099045e27384f30b6501f603e8ecc822715ec571410f8ae2126a085c8e7128214ac58441039bf629942bc88ae81f703ec36b81a702ee358457540f1971a2082051ca9100ee25ea04cc0b300a308ac771401799d232ac0a88bc8801b18bc16a400980120034191837b04ea42d48ab865e8013026435180510132028c7018253048e0c945b8801700121f8c2e48b3a814728b4028809900120c8c6d28ed9023a042c1238372814310940268521115a0baa028c09901460c9470191991ed6091c12a825301e21f94004868f0fc6014470985cd1dbe0284051809900121a3c1928e03048e095402881f30dca3b6a028c0a3064a02640048e0304a6091c3f1868f01e201440c583a90c523a7a078c09900121a3c34e801715f503ae13f836c81470264004902f002e28ca038c0a31856)) (q (ReplayFast.packedGroup 6 0x1c47a18add10c604b2116c0f10c2609a416a421f8aa600f40d8cead024905ee75991f682d303c430982d5025718b44a440f1a44202be00180e5015e2a92001c009015e039400180f105aa04ac4bb8bd08257277c078c00301e205a4319812b015e039449e898f00ee2c0c0f290f501e63d6457540f180063cf4079816901e2036c5e840f19e7a03cc05780e50d222f443168a2109722bac42b80f11dce436c198817a82d3039405789d28007000c07280af02d2274c581883f159d05a607280af1279000e07280af000606c449e89d302d22b3c7eb810121f215d45a7804d07f61a447ef84b882d32b3c7eb8575009a05a457541b1927a274c41c8ace800702bc07280030d22404409481b101b60e745aa41b181ca02bc133412b81ca02bc0018a48815f00240958aaf025602bc06d8633048e26da095c009015e036c095827f036202ba0a6d07f07f62f440798f53244a2602095c0af01b604ac06d8bd120fe03cc0a641b181b606c210ac5c30f35053611091d3118d04ae126907e81f3036c0a640af815e03e40958613156506c65e880f3036104ae004812b01f3002407c8613000600640f781fd0c660aba0f7c61313c62b747a1894881f341fc00483fb080e000c1a880f88257000c00c907f07f607bc9128bd10256040431988f883df00244db41cb8c6625c20d8c09b0aa904ae31980f981f22f44079855504f103e613f89c0815f000c03640938af62752046c39516d9018e05786ee8097002431689de8007002400180e50d22012c04680631606274c49e87e711c60e5403884b9164e18645e7804c80c7000c072808d00962c0c49e80f90afe15ec471804d072a0854034852d248a1ebc0d88063131e024c09541b180d2110c3d98233210504ae0728aa51606085459384ff117a01a41ca828f02562c640e582a48257370c0958b6481f3039400489d323aa08d4471408d811a0b5430980f90c5a2aca07cc08d05aa184c13480f9009618b415740f9811a03a631982d4815f14b4748825701d2215a046c1ef0096000c14a808d015e2a742bf857b1176296c63786c923de13947d840af811a012c057831501f231bc65a8b8c81f302bc00181ef01f2094a057c00303de08d405740f98af60132057c0091b8e03e42bf82a91129023600181ef0096002404689b7153a15fc2bd88bb14b6018c123408d85220e54116821e80c701a41ca852d0f5e018c18a839519c602bc046406383c6474c0d88062843f087c0f782ab0af60a44025804d056614b43d78093056a225c4c042b5847e43ba159c901047e2da2157c94913362be411f80771ec23fcc5a2421f83de0aac2bd8291009600244d9852d0f5e087c004821a843f2554049821f16a10aae001804b0012272c1298935130e08fc03b8b451fe63d845714291800607bc025800901f215fc473908107f63d8446640f9926a272c46c80f917a108b618a863305320a441ee8ef505b2370c1d8822c854b3d840be42958c72000c0f782ab052a0c6c54e857f0af622ec1528feb14b50aae00181ef052a0c6c150857f0af60a941548feb00990aa644388af10e608fc03b86d518910a961ca9225110d0a869128986852b0c6c00489cb0afe15ec44a8c6f1365085618d8c6e83df07bc16a86130c2e09a40388949009a08548ea831518de23c2134c0090c5a278a132c633155d07be0f7804b0d2640341fd8f610c662bda129c633161d07be0f78dcf047e24048ea8887046b0e545b741ef809600244e386930a264032025c00301ca012c373815d8012274a031c315051e0b6433183dd07424272025c00300c605741ca81ef0096184c30b804d00d20a6418a82590447184c10ad0af1335012e0018215046a07bc494804b026b04d4549404b84460404025423584f207ba10ac1ef0006085467583bf044718cc56c42159b9e08fc11a41ef80c600240f781fd8c26278a0f7c0090006063e4e5809193822ebc4db406380060394348815d072a0c6c7f58063044601c4004809080c7000c0ae839506363fac3489073000601c40318dcf047e18e411a4063801203944e9800300121a440ae839506363fac3f9800900c61a4a0aec003001203940c7815d04ca07f4309887903dd07f637788c51fa905760c7800901ca05744f1861313a5063e038818e83df40447ea418f831e00244638bd0831f01c40ae415f8c1227620aec00901ca09844e94123847e01dc6204063a01a270420389b68007000c0318123041e078c0c7815e8247048c001837f1d1205740cec68f1db6140c61b8f3d0816049400d80df00a61f342cc87f482bb048c0018e8901ca2aaa091c00306fe3a24090c129118e2d52031d15b00c502e64e089b702460efa031c0031d120c6c1bf80e500c61a3c61b8f3d0a5a2aac79f8aa7124a159c800815d0cd21e72031c00306fe036c74480e50252018c8088c8680c7000c31c837f01b63a2403180b90d1e18e418d837f1d121b543168291033a42b411640b981ca109409488c7020631ec6408fb9047e02e44b440638006036c74489c1136e24240f7889480070024031812103fa0e5473890a309ca085414a82990a06000a0fec06301ca09a4090812d8d2203c425c412180c60394134869104a607f41ca820f025a0484593412d872a04b40e141218c32048402641fd84a6018c072826905aa04a480882a1054a) (ReplayFast.packedGroup 6 0x3cf407980850eaa1c3c004833b1391021600a852d242a07b40108009139215341fd904116023afc31f89851df227e4042868b04de2c3432385fc83db00244e4852d0a9a0fec79e90411602485475f801b0212043407188d712663f34385871903ee08fc0f6898483ef2c3456480850ba907b679e80e101c62c3479c8a1483cf110c34583c683af0e7c7c541cd88e2013201ac0351069054665b83cd02a22f8a0e0c32f1c4106e691a88848367006c007825a833333cc68e8d250cc233e20c6d21b08761f420c0c7d505b103ee34780fa82cf04f42d18198829b082437489af031a2ddc1878799029a16640b382ad103105f635687ed214a0a62098c1e3030207e4098817c834f18ec07241a5927a274c0808ace833b28cc91e8afa833714b460e87dc82cb05944cc40fb865e4722053c6330152029c32b83b900120f7c0e691c106da46e413681a51f2a03ec3154193823e282c2a94191906e18120c5c00903163cf461b818702490536374818d029a1e620c6c3b9185900b608f802c8317074c0ce8176830f0cbc06f81348307278430389d6830301a40049277034e474c0f181f9041604c40fb80ad24be10fc66b869b090905fe55a840715bd05a60c38b11120a2a12042c08514dd053629a8492826b09d485a403d807a096a098c68f028249dc7348ca70b3a167c056410f865a49e2082c537004103a675f8d2a81931c4c6989266817b168c69440b5801e060c0829132806320dc018407d8046022a031cbf100fa317a011c009004501260878de48047012431c812b00c6008c30b804d05aa06e45ed40498256008c30b806300920824026923b1c4a139428d819103ae02f42c98192814b48540524063804603a401182d50c5a008c16a86090c2e184c2e7804d0262032403180b5139904c60118613025638b412c80c98046184c11189e28093008c31882d4808f060408281b28047008c31f812b0046011c02484c71c49012676d8048817b1e641f04049804618fc02480478256011c59540758fee15e42bf89b88093008c31f802302560124712850f009a15d44e0922512f9012609583c5008f18c401140438d222a2c4584033872a066a011c0230066011c0248043026901260958049165a2e3476d83fb21023382024c04d1c5a371a021c69120e61a543b380c9008615fc2618ac4808f00cc132807500461a643b787490eca1c443b686af0ece1cb401982bd0796095412986db182a19ac785926d09be070417080bd060e391c37f804700921fa438a83ad06ad032609682391ee500ce03a8023079604ac01983ab02d2032434a876d0eca1dbc35787110e9208cc716814d02fe48941ac87cb13361f3c4b9888706b649b427f866b0afe04c48ff82e703ce16ba0bfc9b7112a278c27f857f02fe205c2d44033825600cc716803300ea008c09583cb02d21a543b6876f0d5e1d24064814d00ba031c0bf92250f96266c3e78973110e49b427f866b0afe0b848ff85a90a7e16ba0bfc21112a905360a689a681930a844e540c7830a0a6c08f8a0b1ea500ce1198023806604ac0db802300ff18cc51640338256008c18a8417041201d406380c902fe01fc0da82d1006501fe09583151cce105c1d080339c4a04ac73383b3009a0824374803309ca1fe43c2807f1db60b641fd82391f3e23c42c0884c82ff19bc06340c980ea04ac733885d031607741e4809d0a4a3892063c04d0046105c08186990ece18cc7fe8ad8806739e41b281b2804701d42e78641025600cc0db812b00ea0634019812b041221ec73381ed018e03bc2dd80c9236632bc0da811f074202940bf80231db61614315417fa47604aa077cf59030a08745a0811f0e8e0a72063c033025621ec73381ed07660ed403a8785032206041d08e2509ce1e94503862b0022047c33e85c3053e1d442a940338256031c1148319061e0644019816703ae48ea019c19102fe00cc28480ee8453031c09582091cce217411485b51c4a077428d81930de2064440886690306161c08f84b2845321ec0f640c7825601d40638319061e17a40b3859b09ad059e0c881670329031e095807510f6399c42e818b03ba0f240f6809d05ea0bf40c881930b0e031c72881830c56047c2e5802083db08a4130418b90ba206426b875e80eb04ac03a882b186505a60b489a080eb18e4095831b1cce01d41da83b324761aac7124075831604ac18d8e6700ea21740c881d5162e064a0c5c6390c5a062c0f68235031d07b60f6812a831708cc316812b23f60c6c7338103010201d442e819103aa064c05682fd05f2062c2c9851c8467090c0c7418b8316040c412422d93f614bc7a99269018507f6480883f12a904ae00481fd0c2e03c4116812b1d7e0132095c1fd05aa184c078812b0c6e3dd4589422d83fa0b5430980f1045a18dc57c422d9eae03c20fec00901e218fc11981fd045a48945e880f320fe22244bf4235a44a265a119c0f103fa4894318884717a108b631880f083fb03c40f7c63113bd05a6912895a825b0c5463740f18b9e002409680f10c2601c4559412d815e04b40fe81690472374430981ef06721c2c38c85d707f63d8457c41fd825a0f2c078806d03f905a61e5806c825b03c409682d50c2618b4528412d845a03c430b861305aa02bc11c812d00e20134125904500c60e545e78258825b03c43098169045a)))) (q (q (q (ReplayFast.packedGroup 6 0x14b41e340b7816e3242064cbbd1a463282037c06f10ce21dc0f2887c80df01bc37d88f68083010408b405983f2016201bcef5006e04a40649026837b00241ce41bba49e41fa0dac0db0d2904be2978713025d06b62ba904c834740140f6419d8a5e2d047978185033a0fac419863321e506767a7804a832f171c13b410f870a043a0cac38104c506460ea81d6831715d42a040f781ee44fa0aac3811b31047608e8ac48007055400141898806185c83f4173866a43620b5c001004505462008544829b22e490488708267167478d4131912629fa090c63b0119044e2df90dc81e302bc0aa80f081bb010c4ef40d78e2e0eba05dc03701c206bc092401f9fb62b3a009c01f0026096a014c9a9005102de6778bac816336646ca8cc51a0e169c0de8583026502a6237804c812b025455e88e0812b1824255408f846638ca046c25101c901ee12290d2809718c402e402f84d608bc2524017805e005c004804b1bfa00a60c189d0802f00244ec80290d2a1d9c3a6802f13a6005c1c2807d025626dc8408fe107f644144e040178012276412e869100f600bc4e9827d00521a543b687410bd6190c3b8871f0ece1d344d58281050a0e7444a836306ce005c046808f13c618dc8008188811f002404789aa811b190c01486950ee21c7c3b78749135602344f1808f8da6086c4aa408d912a272c2bf8f1f0ce900a60068d18802f077c0a881e903c2005c65b802917ed01ee1bf808d004600bc03d408d872e00244f2407b86fe0e5c00489d100ab008c4e9402f801221fa012c31b061e0e5403d8283011e009427980d7016d0096187802506360c641ca844d00aa01ec0478113062a025405480b103a60b74046802f21863854212862f00ba02ea046c39500f61a8c18d8025089a023c875808d0c76070a046c02506360e5422680551b2a0e54012808f1b12115c04640bb8f160652058c20105ba3fec26681b4812b0e5404a408f872a02ea03dc0b1072a0c6c012844d089e015627286031e6e36ca012c201072a0c64187831b004a17cc27286031e6e37bc2938069011e1aca012c07b004a08041ca8055176501ee012839500f601540588be8817713bc04acfbb03ba1e6203dc07b004a0e5418c83e70176025421880dd05060a242f38d431aa21c046ce40dd97e6178c5f8409586320e5403d80bb004a05240cb83cb086a1c9c39486a91c96025406e85a700aa2fba06ecbed1b2e0a0c1448d4d205634fa05dc6691f7502de75d8fba816308041ca84ef0f32023e0ed817280f70094089839517d60156034804c804b044c10083950292065c1e5813100be1aec354807b012a00946c685a71b1d00960a48395040204c402f86bb0d520f2c0cb807b012a07ac0dd86b70d7e1ad4391802508660e542af8d8500aa065c7c885a718ca463c66d407b872a08040898d01029a01ec04784f30f31023e10083951a1101ee1ca8201029a04c403d8cff09de1e6203dc14900be1ad43918201072a0f9c7c18d06804b053402a811304020e540cb816b004a02dc05880bb0242345c61c81af0f32334427784f31a22347c1f3807b20e21c9203dcf831a390096100839500aa05ac0a681130292065c18c805f0d6a1adc39186bf0316009403d81af0f3219a40c884ef1a02023c7c88d02811f30d41f38f83187901ee012814900be1adc35f86b5022608040cb807b011e068c06e819c834733447c88c28811f08041ca8d0080f700940a4805f0d6a1b34100814d02261e6426884ef00f6333c3ba8c9880f70c541ca8055040205ac0888319011e052402f86b50e4233fc2568490804b052402f86bb0d520e540cb83cb03d630640dd8c8d0292017c35d86a9032e0f2c60c818b0d6e1afc35a872304020e5402a816b029a044c18c81af0f3219a42778cbf004a309c61083e71f063092012c02500f612c4660419d99363e4460b41919a3630fc0128f8f1a3d062e1ca8fba829b0e540ee8fba826302dc05d8d02824302dc05d8c9a822708042758799072a07741ef40a780020172052c0210ef62cc203ac07500020c642f48a1080eb010c098831506361a3c00080750a5a48440538799087e15a47fb81431bd613ac052862a814f14b41bf8001014e167c0a2407586fe010c098807480870dfc004800102260edc1dc819d0d46048418d8319062a1b843cc814d0b3206440c581290c5e231c02185090b71064634785c304ea0642090c37f033a0024374818b024106761bf842e8227068c1bf8f37031601d600481208087070c643400187620dfc12380011e6e1a3c7738bb0800318c41bf83b107be092c1c1819d04960dfc1008009247a0e0c62d84c901b600046f08521022618bc03a8d988003036c1bf8d950656092c10084c91ef20e0c1d88c5b0a2a0dfc123909d035606b4158820500023d2406d824d0b4a402c021407580ea21e491288fa849b18bc12684f5087e156c72d854f114509362ac854f008709340218d9884970dfc1d8824b07b909366c884b118bd092e195909d0762222c89e8e7c848f188c7bc424383c2212a119c239034d08a61ae839c82073b6c08142278cee19fc8dd91b880930124224407180e2026e316822314ee026c2968553023e1e6c7778a2c82ab08e40aa4223804600620aac0db1ba1054e0a981551775084601c82270012096a0fbc3951ee107b611f85d6810b) (ReplayFast.packedGroup 6 0x101c83f861304b241f205bc22300e2420420380b38c6625f2058c09d012202c42038ad481632b5455d907c813b04ac038802f1db632e41fd908113250246111807d00e218cc4b9407180e201f406d9225001207ba038c0f1013a01c4048882b144d00b6016821d030a052c3a383a8812301c42e78691097202c434a4071812201c4058869501b6185c65c804c816300243b387070162184c85089e281631db4357800901620af491289b713c619ac4d3830500ba05ac4d540b1813a024458480711626184c91281d6813b02449279080813306747a940918132036c9128009139607bc0484099813202740048bc10d2241cc8b789cb00fa024204cc09900fa184c9128009031d0276111806700fa02c47318009013a2aec82240b180fa08fc004809d9396057c04840998012278c11f82592089025631880ae81130edc5314085807e030a03ac3e921b101ae22f804c805f18cc0178b3b002e18f400c8023164500be76d8e2d1e7a005c2968687078e0fa4086877900d6064c02d802f0c7e18f40b9406b80d63cf4086811f002e18cc03a87b324ae28b408f868b1c5a32b43a340759db63cf408f8e2d002e039c02d80750c7a0134402808507d218fc21440858ad61d2c06a84e5236901d679e80750c6618e40d58e2d002e016c31e80e7038607141f2801911e501d631986391e7a06ac086811f1c5a005c073805b037a0c5431e8075022a389473381912132209c0e180fb11ba008c47540759c5a005c0de8f3d035e016c18a8639021a01d431f818105b214841458edb07d2280203ace2d002e06f479e8315035639941f0406b8c7e016c31e897480b7002476d841b0036005c6fe805900d6008c02d8f3d024a038c07080751e7228ca03ac0171bfa016403580231675016e6fe801700b201ac0118afb0a5a153c02c8633062a016a035c6331db61064591405b821a01640048edb0816006c75f80170d8202ec0d583e11cca060202ccdfd006f005c319840c80373b6c319801b081614b43d780370f2638b40978a0e806f102c560402f80421d1c911401b9c5a3afc00b801b18fe00dc017885d00b100be00d80371e7a046c63f840b0a5a1ebc7168ebf002e1f443a382a7011200bc55381f722023f4c469402fa0aa15ac11b859d14c200ba01bcf3d081604243ea401b803609142968d288037005c75f8e2d087e00dc02c852d0f5e02f421f8ebf0a5a1ebc205874708fa13a400d82a70752301472b816280b338fc7bb8efd0de20b6201bcebf08fa13a42058017039e07740ec8f1d02da223402c83c0802f016c31980370c7a005c76d868f0a5a08ac04c8e9102861b9202dc0170c7a14b4865868f006e08ac319806b01321e5a00bc05b1db6005c79e810f0319005e00b805b0c7a3acc3ee401780b605042968ebf1db6153c210801680b7016c0288edb081614b45d58f3d021a0084136852d00b63b6c03a8ff7028a10fc23e816280eb016c0288633145a18cc75f8edb240201d2028cf3d0a5a153490a805080ff0c540b7405b80b63cf203acb4115ed016e31e80370c661a3c296900b00b638f403a85cd01663b6a03ac27500b7016c035c63f0c7a14b401b8f8717f1016e319863d006e402c347863f00123e6c08f81611011005e01b868f0a5a15a480183e9231614b480585170f82005a028c0090077005c0924037865601fa01ac28b01d5005e0a180e1002e358401b80d1001204a4209924d1bfa14e400d8e91006a47dc0578afa806b1a3c0048129249a14e431981c0802f00dc068800902521064347832f028614e401b8e91002e002400d801d23ee18cc02840178012005c01b81430d1e416c23e847b001e006c08285391d22159c22680d10252104c20c80af006a1cfc01d4035815e0dfc7b781df02860cbc06c8f49173202c40ee88150626025200bc03702861a3c82d847d08f6003c29c8e910ace0344070801d07f6002409484130832005c0e0837f0f9a01d414c40178286003c347801b020a14e47488217002e0774057873f102a2cd417f87d30f7e3aec01a836300b603ec05b85e50191016e470814d03721bf4442403599ca31ac0dc4017a24e1a3c0a185391d22006c226832f06ee3d24113873f04e202bc10b8b29015e2cd447980350d7203ec0cf82df002e181c5db823f04820c2402d8703174a2e543678136807700ec0a34037806e01ac0a1832f0d1e471a035c009006e0344094806b0c6a006c8fb863f185501ae007801d0a721a3c38d82150036014c909806b001e007438d9103085101ae00d841f0c7e47da01bc0d10a72050c197800f00361a3c004812920b605dc42b8187070e0dfc0a78c2b0bda041c6ef828d006e01ac06587a90c7e027409482b70b76021409382bf00de06644414085809a0214625806f16c102162be85810109041e1978009025205dc0a1868f20b614e400e818706fe003c00d805309de09d41bb81dd10ae038414987d31f66041a093c1270099041e0ee86f481f721340a9815a81a303442ed801b01a200743e8810723ee18fc93040d1870a0cbc0a18f4901f6007400787cd00361a3c82d805309de08c40ee8d37015a034414c4105887e416c082856883cb1a2c656415b9746056c64f41e1847e0d820edc60b0099075e00489ca83ab0254004802901fe41ec26c922f15a5025604a88e511b6074e3098b34822f)) (q (ReplayFast.packedGroup 6 0x18401a832b00fa031406580d30c6607cc15e868f01b605241c280b70faa1b9480f84af00c500d6033801d102601fc7b280130156002402780b71a0a1a3c0a0838506e229f401a835e80ff007403388131eca46dc0554061821e02aa00ec0ab021e02ac0098067003a0654127831500c202bc03f80870cc5007610580ab0702050434780a5003a14e43ce808924821c6a052c0ab004214dc0fc820b24ee02b422291bc8027002405580130172029206bc6e713a5029625681df00ce02ac02780a5009a06d43b7874901b605241c291d300d203cc72080d9159e035c5e889ca81b3036c038806281af15c42d540a581b600cc82489cb023a036403888fc8027013c05581410d1e019c05783850366004c53e80a500c205c2027c0ab02821a3c0338017242e14b40e88aed009e066c54380e9015d02ae055820f00ce04ac02a40ab80ce02ac00dc02500363afc057823902561a4406b8337011a27c402f8e33198e12e206bc12b01d604ac02f839913a502ae033812b0012274c033812b0dcd0276095805f13cd019e1008067003218c4055820100ce0094101809d003238b40ff862d0a4e18cc0638acf164e2a942b882f281570804033801903fe02ac2f4800680cf080c71681ff01ea035c2b88a091c5a00cc026807d0d1e019c00340f581ea03f4099800681fb07fc03e80f58406285a06bc0db03be412405cc59102821a3c734800680e7035c03940b38ee6001a049d27b0041023e75c8006810b2a040034083847e068a03ec3bd038d012e012862f004a0036004800d011e277a012c0090106012c042807d084a009402686170032040c34c87670126270491280b281271c1c84d88bb226a26da042c0250096013404280f3009601f4041804d0c2e1a543b38707067602e2042c351012204ac101807d0312185c34a8767000e3ae44d1807912e5020e025804d0c2e06ea025c025009627c402f80191442024c003405580be27c2025c025009a006402586970ece1cec567818b0c622a92025c575159d009e00f815c804b015401280270046007e00f88e2804f008c5758023004a015458b8e951faa009c01280fd01e63d4c041804b21e606140118a20810703cc011822d1645012e29780af02f6087a012c023004a03d479e8edb081e021459140258096013401280830065009602a8027004600940d28fd48097008c575402581ea03f4011804d23f62c9c30c80250096288207ac023009a03d471691fb154a2b3c5938619040d03d601380fd015e004c11c8055004601345fc80f481fb008c3198b2281eb24f45678aa50aea054202ac02700a900961ca86e9004a195436140c9821e216a045c4050099017e1a9812b149203241a9812b0d2224f40458aa5015e08e4082898f214a01dc00489d31c660ce4308870b0df20b341658b4d06020c0c0de827d051605245a38b3f04be0a8c02f408b86a6022a064c3530256006406480f5127a03f4082898f0c5a2c9c30c8305001201344e982430276238a082c35306a103f61a980190c6602bc11c8353025624f45528019131e03f437b831f0672057207ec2cd060a18b459340fb969a0a1c5a540f586a604ac58e40c981ea0d4c00c80c91c6503d61a980090256274a075c009133d039e30381d281c7139445240d99396047449740c984720252061c0c313bd00e601c825a81830cc450640338aea0322012c025006501ce06084d300e503464ef8235164503262bd8ac4817f06fc26a80bf075e1c5c03940c7960601c44c34041986e00ec76d403d8456010401e85508187036c719408d8d163f7c221823b23ed01ce03986ca80df01bc038877e8107164c85140678a6a10fc2ce8562800f032414b800715d608cc005c00d1c65001e0038981244a0b543098082800f001c575863b000e02345754007800e29a4348806700b62ae2003c0070016030a04dc38516dd020e3168af8801700244e3808324a2020c0d38aeb0c2e489434c89810ece2dfc06340078012271c6fe8afb119a020c34b87670e0e001c7e6892c800f37f457d80090106271c0038aeb0c6a069c57c82390c322d72003c0730012271c46680d901ea03f46fe8afb01061a5c3b3874d01a220ec30b80e3152e374463b840307fa08f4578800b01361d6457c84fd000e43dc23b82e109ba1912071c6970ece00244e380790c7e260206ccdfd15f600240418fd5138d03466fe8afb001223344e38fdb1571020e04188cd0b0203266fe8afa8107020c061cfc515f5020e0418aeb0aea2ae40d38c370492059a041c44d0b9e020c46685770b0215f455c8afb15c639d43438f3d0a5a3b6c4ba873f022e128c207918a810700244e380c31f8a020a061c0c901862bea064c575157202ee08787dc8107113405d8ab90b9e2bec30b8091025648940418980817737f4033c0c915f6034454b8407017642045348af100ce2bda068c637019300246fe8afb15f2184c4e39225130241fc20380c78c7e2a5a03ac47b097a442c317807481871a241c440b78c7e02ba049c185043a14bc06381930aae1f22039c00900e502463488023016e00dc0488071013a024c0c4896a8127024c04840b780fa02dc562809d14aa013405dc617035902de04e804d021601f411180710396024e05b8617012502de04e804c816318cc111409d8446024404e80b70162019c11180710166) (ReplayFast.packedGroup 6 0x754041805b010101d66fe805300d718bc0054053810e076c000404d9bbe01ac351808f00ea2fbc0268d8709c60fa47468e071e7a30dc29680b918d6157c06f80530fb238f440340759bbe01ac351808f016202dc5f484e307d23a347038f3d0a5a02e4635855f00e902e62968c371e7a16c43378c1d00a501ae351808f0172377c5f88d9900d609ec0ac8d890b62321c2a5807580ea008a05ccd9501722fc40e68d9881733654351808f0576032c6cc85b9038a055c2af8d8880331a3c00c404d88c2013205bc45d009902d6280804c816311d402640af8c2a0132003c58b000d02b62c680068157163c00340a78932001a052c49f000d028e2ca80068143165c003409d8b3e001a04dc593000d02660c28006812f14ec00340958a7a001a01fc535000d00ee01f803a812718b4005400180022ca2048c0011319023e00088f281130004098408780022cd2042c00101450206000816480ff00040c1407d800205fa03cc0010e6d01ce00080a080e300040b4406f80020332036c001145d01a60008ab080cf00044a3405f8002269202bc001137d0156000899880a300044ce404f8002294a025c001167900d60008ab480670004519402f80022c52016c00115bd00ae0008a02804f00044af40258002252a00fc00115b500360008a2a8017000459d400393ca0006001800d0016000405780c9005d000e0068001015e002c01a802e8003000c31a8033000201b4001c003003e013c0058113000618ec001801f001a009200fc0010055000e0168001000618c40138a47005a18c4001801f163d009e01680030c62009c4c4401f801600b40178003109e007a016c00d015e00b4019c1b50ece1c1c11c800900060ce44e9402d801a02bc01390a50002000c02f809d121627bc4ac89eb060a01dc07d4025815e08e4037401d8a5e001a00dc4a1000d003600680690c5e006a006c01b000e002c006804b150200ca00dc057034e002411c800d0186012a00cc32b0d050036005805b009e002c006801381de001a006c00100163afc00c800d06563d8c003400d801a0072000c001001b18bc00640018002002c01280130003013c004801b01b60004068401b800600b4575800b005e02bc86680091eb2006c0d8402d809e014402581b70016013c028804b00ba00b40034051a026029a027c003145a18bc510403580a2002a013c00b0026009602d804a8027005c005c00b0242004c00180268027002c31e80250026019c01a8fbd01e6000c027808f1441013e012801300ce00d47de80f3036a1dc438f80030402001c52488bf144100d62ba8034804b009402a8018804b0094005804f025a08e4719805505a9019e00580090006019c20b80d680cf004c02f804f000624f44f88097006b00d4026405780062c8a02ac6330015004e005863d00062b3a005c0130c76002a00fc35301b606d43b687710d5e1c7c3338dc50da60f3c17480be8017004c07282390016013a009c003159e01540098067004a01a40db801300aa01a4033804f0006006402b801e80cf019c034c0031441019e02780550026019c07f80f3036a1dc438f901300d2080c45088bf000d01a602a806701e6023a033c0db17a2013a009c0130006417c5814013809e03fc033800301e6015400980691d722882034c00315d5019e00188e280ab002400180d700ce01547de4067809e040402a806701e601a406d81fa80d3000c485802500be01a43f0405580ce013c00185750ae20134034805501e6040403991d30fc2017c485405580ce15d402680690ae2013c001800900e202bc11c81b3067e29f438780730ee21f840da805480e3000c004807101ad01ce03480030026474c0ba89ed072a017a038c575009a019c027850f12763c22033c00319ce000c00490111f79013e00489df000618bc0ae40458422324a017cebf0095007650d800380060074017812b00ce000e00180b10039000e0278003008a03e45574003808a2a4c02280031412013c195800707ee4022001c045000501be00480c280cf005c00e40659eae001a030caff000d013e319801c808b18fc00e40238b12001a00ec045003a008c2e7800901b60342022c01d02d6258400e8009004606d406d876700f20374038401d80c2013c00e80450a2228c2031d08d000d018600e8960809f00746194045803a04e2019c32b0132043408f868f0089007602780330122036c038801d1ba208e4003809502f2221c4c387ef12cd013e0198091036a1dc438f876f0e92036c1a985cf00e2007402e806f11fe22044b287c313060f441ea857f0a563c8c16f81c900e500ce04280070256036c00e803301e23d5c43040338f1a14bc2e780af219a00240d8854e803b007409580db013500762e7801d05aa006436f80d0803b38b400e805700e225f200ec0090066013c00e812a809f173c03881fd018d00ce26d804f0406173c0308019010215d40268f3f0065018602780578406011e0238007030a08740608092809f173c02e8631000e061405a821d01820084033927a806b004c0f1403381b6004c34881e300660b6c90d4033828249d41c284c503c6083472d804d0a4a109402b4013802602ac00ec801000d004e055814101b6019c0278013070a372c09a82751d220cac8b3804d039e1b84019925300ca055410c40138156019c009801d0352))) (q (q (ReplayFast.packedGroup 5 0x35148948d6280370084031805d0062170c00d885f007e1ec200dc063004201743a38099003500c6010806300ba18b40048001010a007e043804b2256000a007c0211aba003a00ec0211ab9003e010800f00c6007402e400f8012000c031801f001e011c0008085013244cc0798082803f018c01081f0801f0024022808f0042018c02e8001010a01cc00781f5040a00c4043801f008e000c07f8082801f0114007809900121702023c07d00010116010806300ba08040234037864a026400d80c1008a0ea2010c0750122018c32d864100c6026400d80c100f60e941d4801d05ea188c10880370156324c051809506de1b4401081110b8101ee04c80c1003618b40318681064a0ccc00380ab0072028c3118021074e49ec352820904061b4452b807a8123018c26d401d813200740c98099003603045909132810b018c028407f8cfa19fc16380aa8037025c00d80aa80f708a47f4404387520e9c0ee8f7e806f026405640059ede002c3188043006e3dbc03d80b3000a01fc0428089806a01dc028408580123dbc059809b0cde022201bc09b006e010c337403780f602cc7b7809b00fe16dc93e8009006e04a40448003010a0cec5a78035096a2d5a040c00300a200d41108fce80af015c001407f9ede009203dcf6f00c718cc005405780a2078402540379ede00dc0598009009b000c0808024806f41ec016401f80ae44ac00f4029986e018c01485bd082200dc346877b042500de031841f012600a420c881b2416104403d80d5019e020409e80370fbe0f2201bc0370832013406a841f0126206c03f4081849203b2026c037037a013203fc09f027d01ee0498063083e106401485bd0a4a138c21b4063806e024c014807f07d612f48858429177e020428d801d012241b42ff82250142018c39c84ed00f5024600e827304de142439c80a100c5020603f84bd091e00041fd80810012000c01a802505ca0142040c07f07d612f4040842880ff01fc0008075015e11ec0148081012202f43d3826f0d4d024633c854f0012049407080aa810311ec2058037090200a43c18e2d032e09bc2ff80b3037a0c2a03fc00100ea016c05740758126012a01bc093006e01fc00080af009500de014841b081611ec296868b0cb23cf406f87b3004238f4353402980ea00dc1fd808100fe0004004802901623d6c04840b180b6014a040c0750012000c1fd863500023d6c31c805080ff106448e40759bc61cfc7e28f3d0d0e045a01bc4f707f601d428c84191bfa0004004807f01623d6c01b808081630024000807f01ce3afc54f80b11136105c2968067012201e43978731097502c6004800100fe) (ReplayFast.packedGroup 4 0x566fe8013002e003c296801d242a005402980010c6e002c42b874700d9007600980171bfa003c029868b02c1003e004801d001e13dc0108dfd003e003c009804b016a00ba010ce71000900766fe80170002004c0058059003a3cf40798065010100766fe801f001e004c3188070801f00246fe800f0039007e6fe8092803b37f400b801316f20074290863900023cf40798080803b003404d866e803708fc0284019802e004c5fc40178c5e37f40054013802618d46fe805b001201440018dfd0a5a41ec0008f330105004e02d8dfd1e7a03cc92680010026021c004805680270184009868b0886005c20c80f6802f3cf4006852d0026079c08d8cb91d222a8408c8ed10d92016c75f91ef011a038c0d04013a49a00246fe805b0002021c79e80f300ad003639f806b00121cfc006800f8c62002a006c0131e7a047c086800f002e3b6c205800c802f004c79e811f0a5a005c02987c104ea189c3cd4017802e003c0008f3d01e600ac110805f1f9e009a009cf3d0082003c79e81091db6486c1f48119001b1f6c006400f9e7a003c76d80bb00750046317800f80c6008402e862d0036004400e800f0002021404c801300fe00dc01f803924f6282c055801f0032001c05286230c36178404e885900860e9c89d8fd304e601c40378d551ad6)) (q (ReplayFast.packedGroup 3 0xc19b8005001a0094007802f00121ccc005803f0136008c053800701123042007c025009e43c40164005801e000c00280870016196c19b80570c5e0002002c00b000a003c001800d00a200b43178001047e0cf43868b4f0e7a0fec04585431fbe0122007c003001a0cdc004c04d0059000e0048002800b026c8518004801b14b47998dfd001618c4004852d002e00740098dfd001e014c345803d002a0004057800d02fa00644f1806900f20154033812300ee00a462280a9188d006600b80131bfa003c029864718860062006c017002637f40078053001a38b40f28018803b37f400b8013001e000405786390095) (ReplayFast.packedGroup 1 0x37f40318033000200444ca4001800a000c00680070c6a000401a802d00360cdc004909e800f18dc002c04b00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27070 : (runProg 6 (evenMask 217) (s27070,get4 s27070 0) p27070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s27070 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R (R Z5538 u29 29) u53 53),Z796,Z796⟩,⟨Z1723,(R Z6861 u116 116),Z1723,Z1723⟩,(R Z2663 u116 116)⟩,⟨⟨Z288,(R Z4780 u53 53),Z288,Z288⟩,⟨(R u84 Z1001 84),(R Z5703 u53 53),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1857,(R Z7129 u28 28),Z1857,Z1857⟩,(R u121 Z2963 121)⟩,⟨⟨Z459,(R (R Z4936 u63 63) u127 127),Z459,Z459⟩,⟨Z1184,Z5841,Z1184,Z1184⟩,⟨Z2047,(R Z7447 u28 28),Z2047,Z2047⟩,Z3546⟩,⟨⟨Z631,(R (R (R Z5291 u45 45) u63 63) u127 127),Z631,Z631⟩,⟨Z1426,(R Z6721 u28 28),Z1426,Z1426⟩,⟨Z2262,(R Z7743 u28 28),Z2262,Z2262⟩,Z3982⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4567,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z6910,Z1756,Z1756⟩,(R u118 Z2752 118)⟩,⟨⟨(R u71 Z327 71),(R (R Z4837 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1048 u29 29) u53 53),Z5740,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1914,Z7201,Z1914,Z1914⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z485,Z5015,Z485,Z485⟩,⟨Z1232,(R Z5858 u53 53),Z1232,Z1232⟩,⟨Z2077,(R (R Z7484 u108 108) u116 116),Z2077,Z2077⟩,Z3620⟩,⟨⟨(R Z674 u46 46),(R (R Z5326 u63 63) u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1487,(R Z6760 u108 108),Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z7789 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4659 u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R Z5634 u53 53),Z884,Z884⟩,⟨Z1797,Z6951,Z1797,Z1797⟩,(R u118 Z2821 118)⟩,⟨⟨(R u7 Z344 7),Z4863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1079,Z5771,Z1079,Z1079⟩,⟨(R u118 Z1956 118),(R Z7252 u28 28),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3375⟩,⟨⟨(R u107 Z529 107),(R (R Z5050 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1316,(R (R u61 Z6023 61) u116 116),Z1316,Z1316⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z7527 u28 28) u108 108),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3732⟩,⟨⟨(R u7 Z714 7),(R (R Z5381 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u127 127),Z6794,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z7851 u108 108) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4722,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z935,(R Z5668 u53 53),Z935,Z935⟩,⟨Z1828,(R Z7012 u108 108),Z1828,Z1828⟩,Z2888⟩,⟨⟨(R u65 Z418 65),Z4892,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R Z5819 u45 45) u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z7399,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨Z575,(R (R (R Z5234 u29 29) u63 63) u127 127),Z575,Z575⟩,⟨Z1370,(R (R u61 Z6335 61) u108 108),Z1370,Z1370⟩,⟨(R u107 Z2235 107),(R (R Z7650 u28 28) u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3830⟩,⟨⟨Z770,Z5415,Z770,Z770⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6835 u108 108),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2613,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4494,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,(R (R (R Z5550 u29 29) u63 63) u127 127),Z800,Z800⟩,⟨Z1739,(R Z6874 u108 108),Z1739,Z1739⟩,Z2668⟩,⟨⟨Z293,Z4789,Z293,Z293⟩,⟨(R u84 Z1008 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7150 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z3048 121)⟩,⟨⟨Z470,(R (R Z4951 u63 63) u127 127),Z470,Z470⟩,⟨(R Z1205 u20 20),(R (R Z5846 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2061,(R Z7452 u28 28),Z2061,Z2061⟩,Z3566⟩,⟨⟨Z641,(R Z5299 u53 53),Z641,Z641⟩,⟨Z1430,(R Z6729 u116 116),Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7752 u28 28) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R Z5581 u29 29) u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z6917,Z1761,Z1761⟩,Z2764⟩,⟨⟨(R u71 Z331 71),Z4843,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1056,Z5745,Z1056,Z1056⟩,⟨(R Z1922 u69 69),(R Z7211 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3321⟩,⟨⟨Z489,(R (R Z5020 u63 63) u127 127),Z489,Z489⟩,⟨(R u121 Z1271 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,Z7495,Z2081,Z2081⟩,Z3649⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5348 u53 53),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6777 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7801 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4682,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5642 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1808 107),(R Z6957 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2857⟩,⟨⟨(R u71 Z364 71),(R (R Z4867 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5775 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R Z7263 u116 116),Z1963,Z1963⟩,Z3385⟩,⟨⟨Z546,(R (R Z5055 u63 63) u127 127),Z546,Z546⟩,⟨(R (R Z1336 u94 94) u122 122),(R u61 Z6055 61),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7588 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3762⟩,⟨⟨(R u7 Z725 7),Z5401,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R Z6804 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2550 121),Z4246⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4741,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z942 u20 20),(R (R (R Z5686 u45 45) u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1832,(R (R Z7032 u108 108) u116 116),Z1832,Z1832⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4898 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z5825 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z7409 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨Z586,Z5248,Z586,Z586⟩,⟨Z1378,(R (R u61 Z6395 61) u116 116),Z1378,Z1378⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7695 u28 28) u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3860⟩,⟨⟨Z777,Z5440,Z777,Z777⟩,⟨(R u65 Z1689 65),(R Z6841 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,(R (R Z4365 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4510 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z804,Z804⟩,⟨Z1746,Z6889,Z1746,Z1746⟩,Z2674⟩,⟨⟨(R Z297 u69 69),Z4796,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5715,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1893 u45 45),Z7189,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3071⟩,⟨⟨Z477,(R (R (R Z4978 u29 29) u63 63) u127 127),Z477,Z477⟩,⟨(R u84 Z1215 84),Z5850,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2068,Z7469,Z2068,Z2068⟩,Z3572⟩,⟨⟨(R Z649 u69 69),Z5305,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1434 84),(R Z6744 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,(R (R Z7757 u28 28) u116 116),Z2401,Z2401⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4633 u45 45) u53 53),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z6934,Z1765,Z1765⟩,(R u126 (R u118 Z2806 118) 126)⟩,⟨⟨(R u7 Z335 7),Z4849,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1064,Z5750,Z1064,Z1064⟩,⟨Z1928,(R Z7223 u108 108),Z1928,Z1928⟩,Z3337⟩,⟨⟨Z499,(R Z5038 u53 53),Z499,Z499⟩,⟨(R u121 Z1279 121),Z5866,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z7508 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3674⟩,⟨⟨Z689,Z5361,Z689,Z689⟩,⟨Z1580,Z6782,Z1580,Z1580⟩,⟨Z2489,(R (R Z7813 u108 108) u116 116),Z2489,Z2489⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4690 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5651 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,(R Z6988 u108 108),Z1820,Z1820⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z368 71),Z4884,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u118 Z1112 118),Z5780,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z1977,Z7302,Z1977,Z1977⟩,Z3430⟩,⟨⟨Z551,Z5202,Z551,Z551⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R u61 Z6095 61) u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7595 u28 28) u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3780⟩,⟨⟨(R u71 Z740 71),Z5406,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5692 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,(R Z7051 u116 116),Z1836,Z1836⟩,Z2914⟩,⟨⟨Z436,(R (R Z4902 u63 63) u127 127),Z436,Z436⟩,⟨(R u71 Z1165 71),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z7421 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3517⟩,⟨⟨(R Z596 u108 108),Z5258,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,(R u61 Z6611 61),Z1390,Z1390⟩,⟨Z2254,(R (R Z7728 u108 108) u116 116),Z2254,Z2254⟩,Z3864⟩,⟨⟨Z784,(R (R Z5498 u63 63) u127 127),Z784,Z784⟩,⟨(R u65 Z1698 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,(R (R Z4407 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4539 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R Z5572 u29 29),Z808,Z808⟩,⟨Z1752,Z6903,Z1752,Z1752⟩,Z2683⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5734 u53 53),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1905,Z7196,Z1905,Z1905⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z481,(R (R Z4990 u63 63) u127 127),Z481,Z481⟩,⟨(R u84 Z1225 84),Z5854,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2073,(R Z7475 u108 108),Z2073,Z2073⟩,Z3613⟩,⟨⟨Z653,Z5310,Z653,Z653⟩,⟨Z1439,Z6753,Z1439,Z1439⟩,⟨(R u107 Z2432 107),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4642 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5607 u63 63) u127 127),Z864,Z864⟩,⟨Z1792,Z6941,Z1792,Z1792⟩,(R u126 (R u118 Z2813 118) 126)⟩,⟨⟨(R u7 Z340 7),Z4857,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1073 u69 69),(R (R (R Z5767 u45 45) u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7248 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3353⟩,⟨⟨Z522,(R Z5043 u53 53),Z522,Z522⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5870 u53 53) u63 63) u127 127),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7516,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3689⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5375,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1585,(R Z6789 u108 108),Z1585,Z1585⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7835 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z4211⟩⟩,⟨⟨⟨Z163,(R (R Z4706 u63 63) u127 127),Z163,Z163⟩,⟨Z910,Z5661,Z910,Z910⟩,⟨Z1824,(R Z6995 u28 28),Z1824,Z1824⟩,(R Z2877 u127 127)⟩,⟨⟨Z387,(R (R Z4888 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1123 u94 94),(R (R (R Z5785 u53 53) u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z7375 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨Z561,Z5216,Z561,Z561⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R u61 Z6155 61) u108 108),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2228 107),(R (R Z7628 u108 108) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3821⟩,⟨⟨(R u71 Z748 71),(R (R Z5411 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z6825 u108 108),Z1640,Z1640⟩,(R (R Z2586 u54 54) u58 58),Z4302⟩⟩,⟨⟨⟨Z268,Z4772,Z268,Z268⟩,⟨Z969,(R (R Z5697 u63 63) u127 127),Z969,Z969⟩,⟨Z1843,(R Z7080 u116 116),Z1843,Z1843⟩,(R u121 Z2956 121)⟩,⟨⟨Z452,Z4926,Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,(R Z7442 u116 116),Z2038,Z2038⟩,Z3531⟩,⟨⟨(R Z621 u45 45),(R Z5273 u53 53),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1421,(R (R u61 Z6683 61) u116 116),Z1421,Z1421⟩,⟨Z2258,(R Z7738 u28 28),Z2258,Z2258⟩,Z3881⟩,⟨⟨Z790,(R (R Z5524 u29 29) u45 45),Z790,Z790⟩,⟨Z1706,Z6856,Z1706,Z1706⟩,Z2659,(R (R (R Z4419 u29 29) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4474,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,(R Z5540 u29 29),Z797,Z797⟩,⟨Z1724,Z6864,Z1724,Z1724⟩,(R Z2664 u116 116)⟩,⟨⟨Z290,Z4781,Z290,Z290⟩,⟨(R u84 Z1002 84),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7132 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z460,Z4946,Z460,Z460⟩,⟨Z1196,(R (R Z5842 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2053,(R Z7448 u28 28),Z2053,Z2053⟩,Z3547⟩,⟨⟨Z632,(R Z5294 u53 53),Z632,Z632⟩,⟨Z1427,Z6723,Z1427,Z1427⟩,⟨(R Z2267 u43 43),(R (R Z7746 u28 28) u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3986⟩⟩,⟨⟨⟨Z35,(R Z4574 u53 53),Z35,Z35⟩,⟨(R u1 Z823 1),(R (R Z5577 u29 29) u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z6913 u108 108),Z1758,Z1758⟩,(R u118 Z2755 118)⟩,⟨⟨(R u71 Z328 71),Z4839,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5741,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1919 u69 69),Z7202,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z486,(R Z5017 u53 53),Z486,Z486⟩,⟨(R u121 Z1265 121),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2078,(R Z7485 u108 108),Z2078,Z2078⟩,Z3642⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5329 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6762 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,(R (R Z7792 u108 108) u116 116),Z2454,Z2454⟩,Z4082⟩⟩,⟨⟨⟨Z87,(R (R Z4670 u63 63) u127 127),Z87,Z87⟩,⟨(R Z885 u20 20),Z5636,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1799 107),Z6953,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2825⟩,⟨⟨(R u71 Z361 71),(R Z4864 u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,Z5772,Z1082,Z1082⟩,⟨Z1957,(R (R Z7253 u28 28) u108 108),Z1957,Z1957⟩,Z3378⟩,⟨⟨(R u107 Z535 107),(R Z5051 u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1317,(R u61 Z6031 61),Z1317,Z1317⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z7529 u28 28) u116 116),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5391 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),Z6795,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2544 121),(R Z4237 u53 53)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4726 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z938 u20 20),Z5670,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R Z7014 u116 116),Z1829,Z1829⟩,Z2897⟩,⟨⟨(R u65 Z421 65),(R (R Z4893 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z7400,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3471⟩,⟨⟨Z577,Z5240,Z577,Z577⟩,⟨Z1372,(R (R u61 Z6343 61) u116 116),Z1372,Z1372⟩,⟨(R (R u107 Z2236 107) u108 108),Z7662,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3854⟩,⟨⟨Z771,(R (R Z5416 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1657 u128 128),(R Z6837 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2619,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4498 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z801,(R (R Z5559 u29 29) u45 45),Z801,Z801⟩,⟨Z1740,(R Z6876 u116 116),Z1740,Z1740⟩,Z2669⟩,⟨⟨(R Z294 u69 69),(R Z4791 u45 45),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1010 84),Z5710,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7168 u108 108) u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z472,Z4960,Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5847 u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2062,(R Z7457 u108 108),Z2062,Z2062⟩,Z3568⟩,⟨⟨Z644,Z5300,Z644,Z644⟩,⟨(R u84 Z1431 84),Z6731,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7753 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4586 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z5582 u29 29) u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z6920,Z1762,Z1762⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z332 71),(R Z4845 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,(R (R Z5746 u63 63) u127 127),Z1058,Z1058⟩,⟨(R Z1923 u69 69),(R Z7213 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3322⟩,⟨⟨Z490,(R (R Z5032 u45 45) u53 53),Z490,Z490⟩,⟨(R u121 Z1274 121),(R Z5863 u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2082,(R Z7497 u108 108),Z2082,Z2082⟩,Z3656⟩,⟨⟨Z679,(R (R Z5351 u63 63) u127 127),Z679,Z679⟩,⟨Z1553,Z6779,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7804 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4683,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z5643 u53 53),Z899,Z899⟩,⟨Z1814,(R Z6978 u108 108),Z1814,Z1814⟩,Z2858⟩,⟨⟨(R u71 Z365 71),(R (R Z4879 u45 45) u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5776,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u118 Z1966 118),(R Z7285 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3388⟩,⟨⟨Z547,(R (R Z5056 u63 63) u127 127),Z547,Z547⟩,⟨(R (R Z1337 u94 94) u122 122),(R u61 Z6059 61),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2171,(R Z7590 u28 28),Z2171,Z2171⟩,Z3763⟩,⟨⟨(R u71 Z733 71),(R (R Z5402 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z6810,Z1606,Z1606⟩,(R u121 Z2551 121),(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,Z4745,Z189,Z189⟩,⟨(R u84 Z944 84),Z5687,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1833,Z7038,Z1833,Z1833⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4899 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z7411,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3500⟩,⟨⟨Z593,Z5251,Z593,Z593⟩,⟨Z1381,(R u61 (R Z6455 u28 28) 61),Z1381,Z1381⟩,⟨(R (R u107 Z2240 107) u108 108),Z7707,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3861⟩,⟨⟨Z779,Z5458,Z779,Z779⟩,⟨(R u65 Z1692 65),(R Z6842 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2635 u49 49) u59 59),(R Z4374 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,(R (R Z5568 u29 29) u53 53),Z805,Z805⟩,⟨Z1749,Z6895,Z1749,Z1749⟩,Z2677⟩,⟨⟨(R Z298 u69 69),Z4797,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5716 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1899,Z7191,Z1899,Z1899⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨Z478,Z4985,Z478,Z478⟩,⟨Z1217,(R (R Z5851 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2069,(R Z7470 u108 108),Z2069,Z2069⟩,Z3579⟩,⟨⟨(R Z650 u69 69),(R (R Z5306 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1435 84),(R Z6746 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2428 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4635 u45 45) u53 53),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z6938,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 (R u118 Z2807 118) 126)⟩,⟨⟨(R u7 Z337 7),Z4852,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1067,(R (R Z5751 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1931,Z7227,Z1931,Z1931⟩,Z3339⟩,⟨⟨(R Z515 u43 43),Z5040,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1280 121),(R (R Z5867 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z7509,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3675⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5362 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1581,(R Z6783 u28 28),Z1581,Z1581⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7823 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z4190⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4691 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5652 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,(R Z6990 u116 116),Z1821,Z1821⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z4885 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5781,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z7303 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3441⟩,⟨⟨Z553,(R Z5204 u53 53),Z553,Z553⟩,⟨Z1341,(R u61 Z6111 61),Z1341,Z1341⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7596 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3782⟩,⟨⟨(R u71 Z742 71),(R (R Z5407 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6821,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5693,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,(R Z7064 u108 108),Z1837,Z1837⟩,(R u118 Z2920 118)⟩,⟨⟨Z440,(R (R Z4903 u63 63) u127 127),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5832 u45 45) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z7423,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3519⟩,⟨⟨(R Z597 u108 108),(R (R Z5267 u63 63) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,(R (R u61 Z6615 61) u108 108),Z1391,Z1391⟩,⟨Z2255,(R Z7729 u108 108),Z2255,Z2255⟩,Z3866⟩,⟨⟨Z785,(R (R (R Z5505 u53 53) u63 63) u127 127),Z785,Z785⟩,⟨(R u65 Z1700 65),(R Z6847 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,(R Z4411 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,(R (R Z5573 u29 29) u53 53),Z809,Z809⟩,⟨Z1753,Z6904,Z1753,Z1753⟩,(R u118 Z2748 118)⟩,⟨⟨(R u71 Z320 71),Z4832,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,Z5736,Z1023,Z1023⟩,⟨Z1908,Z7197,Z1908,Z1908⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z482,(R (R Z5001 u63 63) u127 127),Z482,Z482⟩,⟨(R u84 Z1226 84),Z5855,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2074,Z7478,Z2074,Z2074⟩,Z3616⟩,⟨⟨Z654,(R (R Z5311 u63 63) u127 127),Z654,Z654⟩,⟨(R u84 Z1440 84),(R Z6754 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2434 107),(R (R Z7765 u28 28) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,(R Z5613 u53 53),Z869,Z869⟩,⟨(R u107 Z1793 107),(R Z6942 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u126 (R u118 Z2815 118) 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4858 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1075 u69 69),Z5768,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7249 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3355⟩,⟨⟨(R u107 Z523 107),Z5044,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5871 u53 53) u63 63) u127 127),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z7518 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3708⟩,⟨⟨(R u7 Z707 7),Z5376,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R Z6791 u116 116),Z1590,Z1590⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7844 u108 108) u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z4214⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4711 u53 53),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R (R Z5662 u63 63) u127 127),Z915,Z915⟩,⟨Z1825,(R Z6996 u28 28),Z1825,Z1825⟩,Z2878⟩,⟨⟨(R u1 Z392 1),Z4889,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z5786,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z7379 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3455⟩,⟨⟨Z564,(R (R Z5221 u63 63) u127 127),Z564,Z564⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 Z6247 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2230 107),(R Z7639 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5412 u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z6827 u116 116),Z1649,Z1649⟩,Z2596,Z4306⟩⟩,⟨⟨⟨Z269,Z4774,Z269,Z269⟩,⟨(R u84 Z997 84),Z5699,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1845,(R Z7085 u28 28),Z1845,Z1845⟩,(R u121 Z2957 121)⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z7443,Z2041,Z2041⟩,Z3533⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z5275,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1422 84),(R (R (R u61 Z6695 61) u108 108) u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2259,(R (R Z7739 u28 28) u116 116),Z2259,Z2259⟩,Z3895⟩,⟨⟨Z791,(R Z5530 u29 29),Z791,Z791⟩,⟨Z1712,Z6858,Z1712,Z1712⟩,(R Z2660 u116 116),Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4482 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R (R (R Z5541 u29 29) u63 63) u127 127),Z798,Z798⟩,⟨Z1726,(R Z6865 u108 108),Z1726,Z1726⟩,Z2665⟩,⟨⟨Z291,Z4782,Z291,Z291⟩,⟨(R u84 Z1004 84),Z5705,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1866 u108 108),(R (R Z7133 u28 28) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z3046 121)⟩,⟨⟨Z467,Z4949,Z467,Z467⟩,⟨Z1197,Z5844,Z1197,Z1197⟩,⟨Z2057,(R (R Z7449 u28 28) u108 108),Z2057,Z2057⟩,Z3550⟩,⟨⟨Z635,Z5296,Z635,Z635⟩,⟨(R u84 Z1428 84),Z6726,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,(R Z7749 u28 28),Z2334,Z2334⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4575 u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5578 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z6915 u116 116),Z1759,Z1759⟩,Z2758⟩,⟨⟨(R u71 Z329 71),(R Z4841 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,(R (R Z5742 u63 63) u127 127),Z1051,Z1051⟩,⟨(R Z1920 u69 69),Z7203,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3318⟩,⟨⟨Z487,Z5018,Z487,Z487⟩,⟨(R u121 Z1268 121),Z5860,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,(R Z7488 u116 116),Z2079,Z2079⟩,Z3644⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5338 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6764,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2463,Z7798,Z2463,Z2463⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4674,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5637 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1802 107),Z6954,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u71 Z362 71),Z4865,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R (R Z5773 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u118 Z1960 118),(R (R Z7255 u28 28) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3382⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1322,(R u61 Z6047 61),Z1322,Z1322⟩,⟨(R (R Z2160 u41 41) u58 58),Z7541,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3759⟩,⟨⟨(R u7 Z720 7),(R (R Z5393 u45 45) u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),(R Z6796 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2547 121),(R Z4239 u53 53)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4730 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),(R (R Z5671 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,(R Z7018 u108 108),Z1830,Z1830⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4895,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5823 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z7401 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3472⟩,⟨⟨Z583,(R Z5243 u53 53),Z583,Z583⟩,⟨Z1373,(R u61 (R Z6363 u28 28) 61),Z1373,Z1373⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z7683 u108 108) u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3858⟩,⟨⟨Z774,(R (R Z5417 u63 63) u127 127),Z774,Z774⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6839 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2620,(R Z4354 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4502,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z802,(R (R Z5560 u29 29) u45 45),Z802,Z802⟩,⟨Z1741,(R Z6878 u108 108),Z1741,Z1741⟩,Z2671⟩,⟨⟨(R Z295 u69 69),Z4792,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1013 84),Z5711,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7178 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R (R Z4975 u29 29) u53 53),Z473,Z473⟩,⟨(R u84 Z1209 84),(R Z5848 u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2064,(R Z7459 u116 116),Z2064,Z2064⟩,Z3569⟩,⟨⟨(R Z646 u69 69),Z5301,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1432,Z6733,Z1432,Z1432⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7754 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4587 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z6926,Z1763,Z1763⟩,(R u126 (R u118 Z2800 118) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4847,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1060,(R Z5747 u53 53),Z1060,Z1060⟩,⟨Z1924,Z7215,Z1924,Z1924⟩,Z3326⟩,⟨⟨Z491,(R (R (R Z5035 u45 45) u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5864 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7504,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3661⟩,⟨⟨Z680,Z5353,Z680,Z680⟩,⟨(R (R Z1577 u29 29) u63 63),Z6780,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7808 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4686,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5646 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,(R Z6980 u116 116),Z1818,Z1818⟩,Z2863⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5777,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u118 Z1969 118),(R (R Z7288 u108 108) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3422⟩,⟨⟨Z548,Z5198,Z548,Z548⟩,⟨(R Z1338 u122 122),(R u61 (R Z6063 u28 28) 61),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7592 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3776⟩,⟨⟨(R u71 Z736 71),Z5403,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z6813,Z1614,Z1614⟩,Z2556,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4747 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5689 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1834,(R Z7043 u28 28),Z1834,Z1834⟩,(R u118 Z2907 118)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R (R Z5828 u45 45) u53 53),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z7413 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501⟩,⟨⟨(R Z594 u108 108),Z5256,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1388,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R Z7708 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3862⟩,⟨⟨Z780,Z5488,Z780,Z780⟩,⟨(R u65 Z1694 65),(R Z6843 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,(R Z4398 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R Z5570 u29 29),Z806,Z806⟩,⟨Z1750,(R Z6897 u108 108),Z1750,Z1750⟩,Z2678⟩,⟨⟨(R u7 Z304 7),(R (R Z4798 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5728 u45 45) u53 53),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1902,(R Z7192 u28 28),Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z479,(R Z4987 u53 53),Z479,Z479⟩,⟨(R u84 Z1219 84),(R (R Z5852 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2070,(R Z7472 u116 116),Z2070,Z2070⟩,Z3606⟩,⟨⟨(R Z651 u69 69),(R Z5308 u53 53),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1437 84),Z6749,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2429,(R (R Z7761 u28 28) u116 116),Z2429,Z2429⟩,(R Z4034 u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4638 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5594 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,(R u126 (R u118 Z2809 118) 126)⟩,⟨⟨(R u7 Z338 7),Z4853,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1070 u69 69),(R (R Z5752 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1937,(R Z7244 u108 108),Z1937,Z1937⟩,Z3351⟩,⟨⟨(R Z518 u43 43),(R (R Z5041 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1282,(R (R Z5868 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7510 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3677⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5367,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1582,Z6784,Z1582,Z1582⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7825 u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨Z141,Z4698,Z141,Z141⟩,⟨(R u84 Z905 84),Z5656,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R Z6992 u28 28),Z1822,Z1822⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z370 71),Z4886,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u118 Z1118 118),(R (R Z5782 u63 63) u127 127),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u7 Z1987 7),Z7308,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3443⟩,⟨⟨Z555,(R (R Z5207 u63 63) u127 127),Z555,Z555⟩,⟨Z1358,(R u61 (R Z6131 u28 28) 61),Z1358,Z1358⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7607,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3783⟩,⟨⟨(R u71 Z745 71),Z5409,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2584 u49 49) u58 58),(R Z4282 u45 45)⟩⟩,⟨⟨⟨Z247,Z4768,Z247,Z247⟩,⟨(R u84 Z952 84),Z5695,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1838,(R Z7072 u28 28),Z1838,Z1838⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z443,Z4921,Z443,Z443⟩,⟨(R u71 Z1169 71),(R (R Z5833 u45 45) u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z7439,Z2024,Z2024⟩,Z3524⟩,⟨⟨(R Z598 u108 108),Z5270,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1392,(R (R u61 Z6623 61) u116 116),Z1392,Z1392⟩,⟨Z2256,(R Z7734 u28 28),Z2256,Z2256⟩,Z3868⟩,⟨⟨Z787,(R (R Z5517 u29 29) u53 53),Z787,Z787⟩,⟨(R u65 Z1701 65),(R Z6852 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,(R Z4414 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R Z5574 u29 29),Z810,Z810⟩,⟨Z1754,Z6905,Z1754,Z1754⟩,(R u118 Z2749 118)⟩,⟨⟨(R u71 Z321 71),(R Z4834 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1044 u29 29),(R (R Z5737 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1909,(R Z7198 u108 108),Z1909,Z1909⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z483,(R Z5008 u53 53),Z483,Z483⟩,⟨(R u84 Z1227 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2075,(R Z7481 u116 116),Z2075,Z2075⟩,Z3618⟩,⟨⟨Z657,(R (R Z5312 u63 63) u127 127),Z657,Z657⟩,⟨Z1443,Z6755,Z1443,Z1443⟩,⟨(R u107 Z2438 107),(R (R Z7768 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R (R Z5628 u45 45) u53 53),Z873,Z873⟩,⟨Z1794,(R Z6944 u116 116),Z1794,Z1794⟩,(R u126 (R u118 Z2816 118) 126)⟩,⟨⟨(R u7 Z342 7),Z4861,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1076,Z5769,Z1076,Z1076⟩,⟨Z1951,(R Z7250 u28 28),Z1951,Z1951⟩,Z3372⟩,⟨⟨Z525,(R (R Z5046 u63 63) u127 127),Z525,Z525⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5872 u63 63) u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u121 Z2128 121),(R Z7520 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3713⟩,⟨⟨(R u7 Z710 7),Z5379,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z6792,Z1591,Z1591⟩,⟨(R u121 Z2535 121),(R Z7845 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4215⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4714 u53 53),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z917,Z5665,Z917,Z917⟩,⟨Z1826,(R (R Z6997 u28 28) u108 108),Z1826,Z1826⟩,Z2884⟩,⟨⟨(R u1 Z398 1),(R Z4890 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z7381 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨Z573,(R (R Z5231 u29 29) u53 53),Z573,Z573⟩,⟨Z1368,(R u61 Z6271 61),Z1368,Z1368⟩,⟨(R u107 Z2232 107),(R Z7641 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3828⟩,⟨⟨(R u71 Z751 71),(R Z5413 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6831,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u118 Z2605 118),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z4777,Z270,Z270⟩,⟨(R u84 Z998 84),Z5700,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1848,(R Z7093 u116 116),Z1848,Z1848⟩,(R u121 Z2961 121)⟩,⟨⟨Z454,Z4930,Z454,Z454⟩,⟨(R u71 Z1175 71),(R Z5839 u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,(R Z7445 u28 28),Z2042,Z2042⟩,Z3534⟩,⟨⟨Z628,(R (R Z5276 u63 63) u127 127),Z628,Z628⟩,⟨Z1423,Z6716,Z1423,Z1423⟩,⟨Z2260,(R Z7741 u28 28),Z2260,Z2260⟩,Z3974⟩,⟨⟨Z794,(R (R (R Z5531 u29 29) u63 63) u127 127),Z794,Z794⟩,⟨Z1715,(R Z6859 u108 108),Z1715,Z1715⟩,(R Z2661 u116 116),(R Z4455 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4490,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,(R (R Z5547 u29 29) u53 53),Z799,Z799⟩,⟨Z1729,(R Z6867 u116 116),Z1729,Z1729⟩,Z2667⟩,⟨⟨Z292,(R (R Z4783 u63 63) u127 127),Z292,Z292⟩,⟨(R u84 Z1007 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1867 u116 116),(R (R Z7135 u28 28) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z469,Z4950,Z469,Z469⟩,⟨(R Z1203 u20 20),Z5845,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R (R Z7451 u28 28) u116 116),Z2058,Z2058⟩,Z3564⟩,⟨⟨Z638,(R (R Z5297 u63 63) u127 127),Z638,Z638⟩,⟨(R u84 Z1429 84),(R Z6727 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,(R (R Z7750 u28 28) u108 108),Z2336,Z2336⟩,(R Z3994 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z6916,Z1760,Z1760⟩,Z2761⟩,⟨⟨(R u71 Z330 71),Z4842,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,Z5744,Z1054,Z1054⟩,⟨(R Z1921 u69 69),Z7204,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3319⟩,⟨⟨Z488,Z5019,Z488,Z488⟩,⟨(R u121 Z1270 121),(R (R Z5861 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,Z7493,Z2080,Z2080⟩,Z3647⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5339 u29 29) u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6775 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2472,(R Z7799 u108 108),Z2472,Z2472⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4679 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),(R Z5639 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z1805 107),(R Z6955 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2852⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5774,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u118 Z1962 118),(R Z7261 u108 108),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3384⟩,⟨⟨Z540,Z5054,Z540,Z540⟩,⟨Z1328,(R u61 Z6051 61),Z1328,Z1328⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z7562 u108 108) u116 116),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3760⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),(R Z6802 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2548 121),Z4243⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4734,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z941 u20 20),(R (R Z5683 u45 45) u53 53),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R Z7020 u116 116),Z1831,Z1831⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4897 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z7407 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3491⟩,⟨⟨Z584,(R (R Z5246 u63 63) u127 127),Z584,Z584⟩,⟨Z1375,(R u61 Z6379 61),Z1375,Z1375⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7693 u28 28) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3859⟩,⟨⟨Z776,Z5437,Z776,Z776⟩,⟨(R u1 Z1672 1),(R Z6840 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,(R (R (R Z5562 u29 29) u45 45) u53 53),Z803,Z803⟩,⟨Z1743,(R (R Z6879 u108 108) u116 116),Z1743,Z1743⟩,Z2672⟩,⟨⟨(R Z296 u69 69),Z4793,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1017 84),(R Z5713 u53 53),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z7188,Z1871,Z1871⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z476,(R Z4977 u29 29),Z476,Z476⟩,⟨(R u84 Z1213 84),(R (R (R Z5849 u53 53) u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2067,(R Z7466 u116 116),Z2067,Z2067⟩,Z3570⟩,⟨⟨(R Z647 u69 69),(R (R Z5302 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1433,(R Z6738 u28 28),Z1433,Z1433⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7755 u28 28) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4623 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5584 u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z6928 u108 108),Z1764,Z1764⟩,(R u126 (R u118 Z2803 118) 126)⟩,⟨⟨Z334,(R (R Z4848 u63 63) u127 127),Z334,Z334⟩,⟨Z1062,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1062,Z1062⟩,⟨Z1925,(R Z7217 u28 28),Z1925,Z1925⟩,Z3335⟩,⟨⟨Z492,Z5036,Z492,Z492⟩,⟨(R u121 Z1277 121),(R (R (R Z5865 u53 53) u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z7506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3672⟩,⟨⟨Z683,Z5356,Z683,Z683⟩,⟨(R (R Z1579 u29 29) u63 63),Z6781,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7810 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4689 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6987,Z1819,Z1819⟩,Z2864⟩,⟨⟨(R u71 Z367 71),Z4883,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,(R (R Z5778 u63 63) u127 127),Z1103,Z1103⟩,⟨(R Z1972 u110 110),Z7301,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3425⟩,⟨⟨Z550,(R Z5200 u45 45),Z550,Z550⟩,⟨(R (R Z1339 u94 94) u122 122),(R u61 Z6079 61),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z7593 u28 28) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3778⟩,⟨⟨(R u71 Z739 71),Z5405,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6814 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2560,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4748,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5691,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1835,(R Z7049 u108 108),Z1835,Z1835⟩,(R u118 Z2908 118)⟩,⟨⟨(R u65 Z431 65),Z4901,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z5829 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z7419 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505⟩,⟨⟨(R Z595 u108 108),(R (R Z5257 u63 63) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1389,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1389,Z1389⟩,⟨Z2253,(R Z7723 u108 108),Z2253,Z2253⟩,Z3863⟩,⟨⟨Z781,Z5496,Z781,Z781⟩,⟨(R u65 Z1695 65),(R (R Z6844 u28 28) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,(R Z4399 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,(R (R (R Z5571 u29 29) u63 63) u127 127),Z807,Z807⟩,⟨Z1751,Z6902,Z1751,Z1751⟩,Z2680⟩,⟨⟨(R u7 Z317 7),(R (R Z4822 u29 29) u53 53),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5731 u45 45) u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1903,Z7193,Z1903,Z1903⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z480,Z4989,Z480,Z480⟩,⟨(R u84 Z1220 84),(R Z5853 u53 53),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2071,Z7474,Z2071,Z2071⟩,Z3611⟩,⟨⟨Z652,(R (R (R Z5309 u53 53) u63 63) u127 127),Z652,Z652⟩,⟨(R u84 Z1438 84),Z6750,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2431,(R Z7762 u28 28),Z2431,Z2431⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4639 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5604 u53 53),Z859,Z859⟩,⟨(R Z1791 u43 43),Z6940,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u118 Z2812 118) 126)⟩,⟨⟨(R u7 Z339 7),Z4856,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1072 u69 69),(R (R Z5764 u45 45) u53 53),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7246 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3352⟩,⟨⟨(R Z519 u43 43),Z5042,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1288,(R Z5869 u53 53),Z1288,Z1288⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7514,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3679⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5372 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1584,Z6788,Z1584,Z1584⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7828 u108 108) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4206⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4702,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z5659 u53 53),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1823,(R Z6993 u28 28),Z1823,Z1823⟩,(R Z2876 u127 127)⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨(R u118 Z1121 118),(R Z5783 u53 53),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u7 Z1990 7),Z7337,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3452⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨(R (R Z1362 u25 25) u28 28),(R u61 Z6151 61),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u107 Z2226 107),(R Z7625 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3789⟩,⟨⟨(R u71 Z746 71),Z5410,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z6824,Z1638,Z1638⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4290⟩⟩,⟨⟨⟨Z267,Z4771,Z267,Z267⟩,⟨Z958,Z5696,Z958,Z958⟩,⟨Z1839,(R Z7078 u108 108),Z1839,Z1839⟩,(R u121 Z2955 121)⟩,⟨⟨Z450,Z4924,Z450,Z450⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z7440 u108 108),Z2030,Z2030⟩,Z3530⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨Z1393,(R (R u61 Z6675 61) u108 108),Z1393,Z1393⟩,⟨Z2257,(R (R Z7737 u28 28) u108 108),Z2257,Z2257⟩,Z3875⟩,⟨⟨Z788,(R (R (R Z5520 u29 29) u63 63) u127 127),Z788,Z788⟩,⟨(R u65 Z1704 65),(R Z6854 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,(R (R (R Z4418 u29 29) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5575 u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z6906,Z1755,Z1755⟩,(R u118 Z2751 118)⟩,⟨⟨(R u71 Z322 71),Z4836,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1046 u53 53),Z5738,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1911,(R Z7200 u116 116),Z1911,Z1911⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z484,(R (R Z5011 u63 63) u127 127),Z484,Z484⟩,⟨Z1228,(R Z5857 u53 53),Z1228,Z1228⟩,⟨Z2076,Z7482,Z2076,Z2076⟩,Z3619⟩,⟨⟨Z663,Z5321,Z663,Z663⟩,⟨Z1485,Z6756,Z1485,Z1485⟩,⟨(R u107 Z2440 107),(R Z7772 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z5632,Z882,Z882⟩,⟨(R u107 Z1796 107),Z6945,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 (R u118 Z2818 118) 126)⟩,⟨⟨(R u7 Z343 7),Z4862,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1077,(R Z5770 u53 53),Z1077,Z1077⟩,⟨(R u118 Z1953 118),(R Z7251 u28 28),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3373⟩,⟨⟨(R u107 Z526 107),Z5048,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u61 Z5955 61),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z7526 u28 28),Z2136,Z2136⟩,Z3715⟩,⟨⟨(R u7 Z713 7),Z5380,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z6793,Z1600,Z1600⟩,⟨(R u121 Z2538 121),(R Z7848 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4227⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4719 u53 53) u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z932,Z5666,Z932,Z932⟩,⟨Z1827,(R (R Z6999 u28 28) u116 116),Z1827,Z1827⟩,Z2885⟩,⟨⟨(R u65 Z415 65),Z4891,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z7398,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458⟩,⟨⟨Z574,(R Z5233 u29 29),Z574,Z574⟩,⟨Z1369,(R u61 (R Z6311 u28 28) 61),Z1369,Z1369⟩,⟨(R u107 Z2233 107),(R (R Z7648 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3829⟩,⟨⟨Z758,(R (R (R Z5414 u53 53) u63 63) u127 127),Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z6834,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,Z4778,Z287,Z287⟩,⟨(R u84 Z999 84),(R (R Z5701 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1851,(R Z7128 u28 28),Z1851,Z1851⟩,(R u121 Z2962 121)⟩,⟨⟨Z456,(R Z4933 u53 53),Z456,Z456⟩,⟨Z1182,Z5840,Z1182,Z1182⟩,⟨Z2044,(R Z7446 u28 28),Z2044,Z2044⟩,Z3545⟩,⟨⟨Z629,(R (R Z5288 u45 45) u53 53),Z629,Z629⟩,⟨(R u84 Z1425 84),Z6720,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2261,(R Z7742 u28 28),Z2261,Z2261⟩,Z3975⟩,⟨⟨Z795,(R (R Z5534 u29 29) u45 45),Z795,Z795⟩,⟨Z1717,Z6860,Z1717,Z1717⟩,(R Z2662 u116 116),(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27070 ok27070)
