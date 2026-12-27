import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1026904284635758616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 1144014369366736950) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 8781650052977196253192) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 614411) (lf 9060483083) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 8855256896282189807644) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1080973869248675912) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 828753600967917590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 100062001020935) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 8855256905078282829868) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 1035953265466703968) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 7674737337554715590692) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307280507029) (lf 131950455947360) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526455) (lf 1035926877187506228) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 666607515802435592) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 972891874627551294) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 1026904284635856920) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 105559559405632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 12349177868) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11611119757) (lf 83571944194072) (lf 11611119757) (lf 11611119757)) (node (lf 101166882275464) (lf 9371846795140289593372) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 119853210615892) (lf 5436465227) (lf 5436465227)) (node (lf 9372022478413690945710) (lf 7969885235038023893014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86321931657363) (lf 981894678989979720) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 1026915279752036396) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511405016791359471638) (lf 1103464381204840456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 7969885243834116915238) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 702645110390882328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405433594008) (lf 1144013269855109172) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034775) (lf 720650711330979848) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 114362497499206) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 6641602571436743295004) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 1026926274868412480) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071985919098699946) (lf 6125039689778361270292) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 85771235786780) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 981870487116922908) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1117018059967332436) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731607728) (lf 7969741125347505913888) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447000599) (lf 9060483156) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 9371927868729675431980) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1103473178237517846) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 999900284157935664) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1946329101) (lf 8633850929201975492632) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 8043681236124437119030) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530088606) (lf 7305676339897124077576) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 810733700471226396) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013001) (lf 1053952271081701448) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574823) (lf 7969885233938512265236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 98965106884660) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 9371999917527620468764) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 1117010363385905238) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 1035945571099918422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 7896071253637961613364) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287234073) (lf 1103490773510832196) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 972886383511928902) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 864774697781821464) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 1144014369366638646) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 7674728314962298044424) (lf 7181492323) (lf 7181492323)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 1116976278525345816) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369543875) (lf 9371981917422762115126) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820014244) (lf 82472767504396) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1663115) (lf 702645114081869848) (lf 1663115) (lf 1663115)) (node (lf 11208532105) (lf 7896071240443822080028) (lf 11208532105) (lf 11208532105)) (node (lf 14027415693) (lf 8634103157169387765832) (lf 14027415693) (lf 14027415693)) (node (lf 140203907735727) (lf 7969786155846221561878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678124) (lf 8043645201829859950636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973385237) (lf 1144039658134208608) (lf 5973385237) (lf 5973385237)) (node (lf 17114783975) (lf 118758262374436) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094446217) (lf 1080989263955099748) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 1144013269855010868) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 81372987424776) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244301) (lf 15972810814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1116976278525444120) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 1080969471202066496) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630363545429098570) (lf 7674728317161321299980) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 1035911486239457304) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 1026906483659014172) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1080983764853276756) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 7969930271034297679894) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339658901) (lf 1026930675263766600) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 1116987273641623596) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 1103489669972656136) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 8191291208715307974694) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603027) (lf 8486204919017992585240) (lf 120407060603027) (lf 120407060603027)) (node (lf 1392794) (lf 8855473082258443518004) (lf 1392794) (lf 1392794)) (node (lf 69825498701903) (lf 8191075019440519381000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 130855172161606) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 774704903452196892) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1116998268757999680) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 8191075026037589147668) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581133446) (lf 85771235885084) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 1035913683048071196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 1117019159478976596) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 96767761055776) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 125353654517844) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 1080958476085887020) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769431) (lf 1103490770423824406) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061708850118878) (lf 7674728336952530599984) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 88521223348365) (lf 810731501447970840) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 8633977046484216512566) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338129) (lf 96766150443016) (lf 6510338129) (lf 6510338129)) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 8486313007608072929308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819656) (lf 963880277863219272) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438324327) (lf 7969930269934786052116) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 98965106982964) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8043591158634331406380) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8634112172065223917654) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 118757993938976) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 1117010364661170262) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 9371810779537410097204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441666201) (lf 5903588682303826657288) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 972891881070067792) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 8855301930079440338968) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 7674737322161552801800) (lf 15369789603) (lf 15369789603)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 8412679151501408124952) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543813) (lf 8043681241621995257920) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219142) (lf 90169349013516) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887652990688889487364) (lf 819738704125280280) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589989) (lf 8633941003393546321948) (lf 12416589989) (lf 12416589989)) (node (lf 14027366541) (lf 981902372551442516) (lf 14027366541) (lf 14027366541)) (node (lf 140203773485263) (lf 972878684648833046) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004465171) (lf 105562176651328) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 8412616112101741101100) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1080992560946430048) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428072601) (lf 1080992562489983082) (lf 119309428072601) (lf 119309428072601)) (node (lf 136902151184565) (lf 981883681256456244) (lf 136902151184565) (lf 136902151184565)) (node (lf 999919527894007962) (lf 7305586267904576503816) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 108864805060676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 8855464059666025971736) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8412679173491640680512) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307900137643) (lf 108861046964236) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 1143997877296545816) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 1116978477548601372) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 126450683084884) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 122055857782806) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 702645114753925252) (lf 1080973870792310856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557187603) (lf 8412679162496524402732) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571270) (lf 134702523580428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105581) (lf 122056931524646) (lf 2105581) (lf 2105581))) (node (node (lf 14698111123) (lf 9371648634557661675544) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211743) (lf 7896071254737473241142) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612375) (lf 90169080578056) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 122059750096976) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 8412490002516081475612) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 8855464081656258527296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 8191102047635353419796) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 810742494416699399) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1144000075715575836) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1117024657037197396) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 999900283084193824) (lf 2023669) (lf 2023669))) (node (node (lf 100615985504407) (lf 128652189450324) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 7379517383576880857140) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 134700912328736) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204243271902) (lf 108863462883376) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 87971467526284) (lf 8855247886883911794712) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115221553312) (lf 963870381587464246) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510288977) (lf 972878683709308936) (lf 6510288977) (lf 6510288977)) (lf 3178801))) (node (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 56628540203047) (lf 7084369465202851627036) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 8412697192288196706376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826438324271) (lf 122055723565076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 1144013270459334708) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 9371756731943835041836) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1026940568519573594) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 96768029491236) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 119853210615819) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675685277846) (lf 8486403092794760036404) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311374549144) (lf 7305541231908302716936) (lf 119311374549144) (lf 119311374549144)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732825) (lf 7896107267041817853976) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 8634058111277509328950) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 111059801817096) (lf 15772442819) (lf 15772442819)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 864779649745649808) (lf 9150548914451132366872) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56629748359235) (lf 8855337980866691924032) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846534) (lf 96766418878476) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10537279629) (lf 83572212531224) (lf 10537279629) (lf 10537279629)) (node (lf 828759099600830600) (lf 900805693824106524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362766885004) (lf 1053959967663112276) (lf 114362766885004) (lf 114362766885004)) (node (lf 9372026984762366017710) (lf 972859988790198294) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801155093) (lf 1035933476472012864) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 9371846803936382615596) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 1144050653250650208) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 999890383050096678) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7969822186296669536392) (lf 6641530511643681980440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 1035926877187604532) (lf 12953526425) (lf 12953526425)) (node (lf 794709) (lf 7305604282303086018568) (lf 794709) (lf 794709)) (node (lf 3227925) (lf 130855037943876) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 9371981900930087698456) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 9150548936441364922432) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986469458690250) (lf 828744804740546580) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 900805696441352220) (lf 1433739) (lf 1433739)) (node (lf 15771984035) (lf 8412679153700431380508) (lf 15771984035) (lf 15771984035)) (node (lf 14966989007) (lf 139646433230932) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731837136) (lf 118757591285786) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 810733705035423876) (lf 117656804573268) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170915) (lf 9371909854331165917228) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 134700107022356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826438225983) (lf 108863060230186) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946378261) (lf 7895981166252251250712) (lf 1946378261) (lf 1946378261)) (node (lf 11732417495893667069982) (lf 8486367065097252634678) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699579599) (lf 7674593206973476683784) (lf 140202699579599) (lf 140202699579599)) (lf 3211559))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 9371720694350722990108) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 981894675970031688) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929895) (lf 972878684514615316) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 94567060471852) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 9371972895929856196636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948559) (lf 1026938369496318038) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 7674728328156437577760) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 139647037456468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 8412535051706494795828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 134703463465030) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018097) (lf 122058139484222) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080595991) (lf 9150404799263056248856) (lf 2080595991) (lf 2080595991)) (node (lf 1153027619828400288) (lf 1035927976699134006) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1859683) (lf 972852292208803848) (lf 1859683) (lf 1859683)) (lf 3375413))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 819740900531290140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772246211) (lf 9371927884122838220872) (lf 15772246211) (lf 15772246211)) (node (lf 110621361574202983892762670) (lf 7969714098252183502870) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5570207763) (lf 100064618512438) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 7896026213243641315372) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1117012562409160794) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 12349374500) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454856) (lf 125353654517856) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115288719541) (lf 963869282075836468) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354006106264) (lf 76974940848136) (lf 136354006106264) (lf 136354006106264)) (node (lf 3383707) (lf 936857579513495614) (lf 3383707) (lf 3383707))) (node (node (lf 35736342700049) (lf 9150485864056349065240) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1035927976699232310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 8191327221019652587528) (lf 195719848542276) (lf 195719848542276)) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1035911484024717336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868501719538221060) (lf 8486529194683838267446) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260004) (lf 130851011411976) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155211) (lf 126452897726475) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 9371765730346996776988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1117002666804510792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735783) (lf 7969741119849947774998) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 100064618610742) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 9371765739143089799212) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933445) (lf 1053967664244621408) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 7969885242734605287460) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 136348502524000) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 1053941275965423668) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 7305577260705321746440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 999917870841004094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1035911484024815640) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1026926274868314176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1071957875780075532) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 83569326358539) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882259080) (lf 963856087936303132) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 1026940568519524436) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 8191246163922941165590) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 981894675969933323) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 1035922479140995116) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1103473177297993736) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 108862791794726) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10671595675) (lf 8043483061248158040088) (lf 10671595675) (lf 10671595675)) (node (lf 12013887643) (lf 8634103146174271488052) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 7305631303900850290696) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 8191327255104513048646) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3539307) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 6715389547731715719196) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1035933474257371200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 828750302298767380) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 85768349646855) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1144039658134208596) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011597390000) (lf 8191102054232423186464) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832447049751) (lf 6443139083) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466531) (lf 1026915279752134700) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 134702523662358) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304358953199) (lf 12349472816) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521223397525) (lf 9150359763266782461976) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 900819987475267638) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 7231916385199915925512) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 8043591149838238384156) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211819716) (lf 1080973869248577608) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856897103) (lf 8191246162823429537812) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 98965375320116) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 6715425585324827770924) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 1144031961552781398) (lf 132505178546321) (lf 132505178546321)) (node (lf 1728691) (lf 108862389141536) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1053959969609433174) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 864790090944610356) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 1103500669249847366) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 8412580072309605793816) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 1143997876692221976) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369576645) (lf 9371999931821271629878) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 774702707851493400) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 8043645193033766928412) (lf 12416589991) (lf 12416589991)) (node (lf 13624713357) (lf 8855464086054305038408) (lf 13624713357) (lf 13624713357)) (node (lf 140203773485287) (lf 101165136592918) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 900814489111822380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1053968763756265568) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 882806693175001126) (lf 17114783959) (lf 17114783959))) (node (node (lf 119307280490633) (lf 1080990363466727526) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297241) (lf 8043744285419708792884) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244826) (lf 6493929528659879837704) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1143997876692320280) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 1116998268757901376) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 7969876222341210996748) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 1053925884748972056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 1035913683047972892) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 1117012562409111636) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 114359276273686) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516071190661) (lf 1035937874518523976) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 1144008871808499756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631447) (lf 1103490769484300296) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521802424) (lf 114360350015526) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698127515) (lf 8633778871607937433624) (lf 14698127515) (lf 14698127515)) (node (lf 11946770586) (lf 9372026952319524274228) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451415) (lf 87970057289736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 114362765934666) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 7895981168451274506268) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 1144019866924875840) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 87970862596116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 1026906486007955484) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 1053928081825988636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750412361) (lf 1144040757645852756) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 101165807681568) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 126452897726548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 1116987273641721900) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348761) (lf 1103492969447112726) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754603131118) (lf 7969876242132420296752) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 87971467575444) (lf 810731502253277208) (lf 87971467575444) (lf 87971467575444)) (node (lf 141300197695665) (lf 8855337975369133785142) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338081) (lf 101164197068808) (lf 6510338081) (lf 6510338081)) (lf 3440941))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 8633886960198017777692) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 8634040106774604464200) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076833871) (lf 114359142055956) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940553) (lf 98965375418420) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 810742497369554988) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9150621006130030886998) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 8781623044573571514400) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 1144031962157006934) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 900818887158333492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043033) (lf 6124949611188743929864) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293443) (lf 13960151120) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 9150449835259330035736) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7969885227341442498568) (lf 15772475619) (lf 15772475619)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 8486466127796380549144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026930679425286276) (lf 900825485033406528) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219110) (lf 828753600296828940) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652997285959254020) (lf 864774700399067160) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879620745) (lf 9371810766343270563868) (lf 11879620745) (lf 11879620745)) (node (lf 15906513037) (lf 117654187327572) (lf 15906513037) (lf 15906513037)) (node (lf 140203773485231) (lf 999900282413105174) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801122323) (lf 963875882433953856) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 8633977040986658373676) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 1117021358502264928) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 999900283486847014) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 1144042956669141003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 8855419039062914973748) (lf 12416622745) (lf 12416622745)) (node (lf 794715) (lf 7969669054559328321544) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 7969930296323065118788) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8634112137980363456536) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 8486466149786613104704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411962027) (lf 114358605185036) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 774704900767711243) (lf 1433745) (lf 1433745)) (node (lf 15772000427) (lf 1144000075715477532) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 128649974775892) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 130851950936086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733705035423890) (lf 1080973869248479243) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691405331) (lf 8486466138791496826924) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 1103490769752735756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007277) (lf 96768432144426) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 6641602569237720039448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 8043645207327418089526) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099679) (lf 828753600028393480) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 122060286967896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 8486276978811053899804) (lf 125906229436579) (lf 125906229436579)) (node (lf 12101460473106039095304) (lf 9371972915721065496640) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676909) (lf 91269397528596) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 810742494416699403) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843385361) (lf 1144046255204073556) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007267) (lf 12349341728) (lf 2007267) (lf 2007267))) (node (node (lf 118208171548823) (lf 131950455947348) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 819754093865517108) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 16442982432) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067257) (lf 114361021104176) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214846487) (lf 9371756720948718764056) (lf 2214846487) (lf 2214846487)) (node (lf 140750441873584) (lf 981884780365381686) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510288929) (lf 999900281473581064) (lf 6510288929) (lf 6510288929)) (lf 3211569))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 7379517370382741323804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 8486484168583169130568) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291535) (lf 130851816718356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252833928) (lf 864791193073483830) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 1035947767908532314) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 101166076117028) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 119856096346202) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 8855337974269622157364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006220952) (lf 7453115184498247565320) (lf 136354006220952) (lf 136354006220952)) (node (lf 3482023) (lf 14899675230) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 8043681219631762702360) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 8855419040162426601526) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 7969930263337716285448) (lf 15772442787) (lf 15772442787)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 9371909843336049639448) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 101164465504268) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611021453) (lf 963853892201398296) (lf 11611021453) (lf 11611021453)) (node (lf 101166882275492) (lf 8486403079600620503068) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756332376204) (lf 1080981565829988436) (lf 129756332376204) (lf 129756332376204)) (node (lf 8855513644349823500462) (lf 999881586957074454) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 109960223162440) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 963864884029325356) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 9371999957110039068772) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 7674728331454972461094) (lf 25233924214) (lf 25233924214))) (node (node (lf 7969822190145161576584) (lf 6715317487938654404632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711688377) (lf 1053941275965521972) (lf 16711688377) (lf 16711688377)) (node (lf 794653) (lf 84671522357256) (lf 794653) (lf 794653)) (node (lf 3277077) (lf 7969903275824812474438) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404707) (lf 8855491081263790243864) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489704943750) (lf 981890278326222912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458690218) (lf 7969669061156398088212) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 900805692213133323) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 8486466129995403804700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 1035953265466703956) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837104) (lf 7969732118148251156512) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 30238247673875) (lf 117657073008724) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 981879283209945132) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1103489670777962516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640414) (lf 118758665027626) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888187405) (lf 8043555118842196099096) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719070564040734) (lf 8633941017687197483062) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699579551) (lf 7969741112153366380552) (lf 140202699579551) (lf 140202699579551)) (lf 3227943))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 6715425576528734748700) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013061) (lf 109957605916744) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826572574827) (lf 12349243412) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436088337) (lf 819754097288069172) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 8634112140179386712092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595529) (lf 1035945568885276758) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 7969876233336327274528) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 117656804655190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 9371765743541136310324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972287513) (lf 134704671424600) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018049) (lf 1507390) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 7379562404179991855128) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1053942375477051446) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 999873890375680008) (lf 6913040483) (lf 6913040483)) (lf 3391797))) (node (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 8412535038512355262492) (lf 12282290339) (lf 12282290339)) (node (lf 15772377291) (lf 1026930672914923592) (lf 15772377291) (lf 15772377291)) (node (lf 132507192090855) (lf 8191075027137100775446) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 100061195714571) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 8043600165833586163756) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1144034160576036954) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1071957877390688292) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 126452897726560) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 981883680853753908) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 972886377069330494) (lf 3178761) (lf 3178761))) (node (node (lf 53328528744465) (lf 963853888913047576) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 1053942375477149750) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 118756383326216) (lf 195719848542244) (lf 195719848542244)) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 88521357631641) (lf 1053925882802634776) (lf 88521357631641) (lf 88521357631641)) (node (lf 13490495683) (lf 8634103147273783115830) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 81373255860236) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1269899) (lf 131950455947275) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 7379562406379015110684) (lf 11879637157) (lf 11879637157)) (node (lf 14027415749) (lf 1144024264971386952) (lf 14027415749) (lf 14027415749)) (node (lf 132507192058031) (lf 8191102048734865047574) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 100062001020939) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446929) (lf 7379562415175108132908) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933397) (lf 1080989262411497568) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 108862657576996) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 136348770959456) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184567) (lf 1080962874132299828) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 7969660047360073564168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 14496235582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 1053925882802733080) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 1035933474257272896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 936825693676224524) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 83572212629528) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 981870486714220572) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1035947767908483156) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 108861718052886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 109960223260744) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 1053936877918912556) (lf 12953460881) (lf 12953460881)) (node (lf 135804653084887) (lf 134702523547656) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315284696) (lf 7674755353052736733222) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120407194837147) (lf 702645111196188696) (lf 120407194837147) (lf 120407194837147)) (node (lf 1458346) (lf 8855464075059188760628) (lf 1458346) (lf 1458346)) (node (lf 53332690001999) (lf 7674566185375712411656) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 118760544075846) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 7084324429206577840156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 1053947873035288640) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726117) (lf 720657308400746516) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 85770967449628) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1053968763756265556) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 91270202834976) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 9328918612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466515) (lf 1035922479141093420) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 134700241240086) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953183) (lf 1071957878195994672) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88521223397517) (lf 9371720692151699734552) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 8412616117599299239990) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144036915261587614) (lf 7305703361494888349704) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 810733701276532764) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 1117002666804412488) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574799) (lf 108861583835156) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 7379508371979579588652) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360086160) (lf 8486529212276024311894) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1108019663920054450) (lf 114359947362336) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 1080981567373705302) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 8412580087702768582708) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 16443293766) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 13289062470) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 8486367048604578218008) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 963870382258569270) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 107761266884616) (lf 15772459235) (lf 15772459235)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 8043744270026546003992) (lf 106113677893785) (lf 106113677893785)) (node (lf 13490495621) (lf 900825484228100160) (lf 13490495621) (lf 13490495621)) (node (lf 56631493189671) (lf 87970325725196) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 810731504870522904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 864776896805077020) (lf 11879637129) (lf 11879637129)) (node (lf 15906463885) (lf 9371972920119112007752) (lf 15906463885) (lf 15906463885)) (node (lf 131407411994831) (lf 891813891356016662) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 1144014369970962486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 8043681230626878980140) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704818709) (lf 1080990361923141728) (lf 5704818709) (lf 5704818709)) (node (lf 17114783927) (lf 891813892429758502) (lf 17114783927) (lf 17114783927))) (node (node (lf 119309428007061) (lf 1117019160485757030) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526453) (lf 963869282746941492) (lf 12953526453) (lf 12953526453)) (node (lf 122060489179290) (lf 828744803935240200) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 7969885260326791331908) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 1144019866924777536) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545428901930) (lf 7674737324360576057356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 1080947482513244184) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 1053928081825890332) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1144034160575987796) (lf 7449731147) (lf 7449731147)) (node (lf 202317723467824) (lf 8191327228716233981974) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516339626117) (lf 1053952273028038728) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 8043744281021662281772) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1103500665089097736) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410180837560) (lf 8191327237512327004198) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10671579283) (lf 8855139800492854706200) (lf 10671579283) (lf 10671579283)) (node (lf 11946770586) (lf 7379562420672666271798) (lf 11946770586) (lf 11946770586)) (node (lf 105785658228184424664121374) (lf 7305649318299359805448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 118760812511306) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 8043555121041219354652) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 8486529200181396406336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974509) (lf 828753600833699860) (lf 1974509) (lf 1974509))) (node (node (lf 2214731789) (lf 1035913685262712860) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 1080949679992864796) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 1117021358502264916) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 936849888300892192) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 126450682986507) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 1144008871808598060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 16442900502) (lf 66526426882121) (lf 66526426882121)) (node (lf 140754603131102) (lf 107763951239216) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 87971467575436) (lf 8412526029114077249560) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197695649) (lf 9150485880549023481910) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 891813890416492552) (lf 53332690018337) (lf 53332690018337)) (lf 3457325))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199971) (lf 8855247889082935050268) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 9150548940839411433544) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 8191327227616722354196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 8486313016404165951532) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 130852622024736) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233367) (lf 119853210615815) (lf 48930482233367) (lf 48930482233367)) (node (lf 828762948696850582) (lf 8043681235024925491252) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903761928345) (lf 6493884492663606050824) (lf 136903761928345) (lf 136903761928345)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 9371810764144247308312) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9371909859828724056118) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8191246156226359771144) (lf 15504007363) (lf 15504007363)) (lf 3326271)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 725166411895472272) (lf 8634040080386325397528) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630279) (lf 8412616123096857378880) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 7674593209172499939340) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940485) (lf 900803497418096664) (lf 9731940485) (lf 9731940485)) (node (lf 12416491657) (lf 900805693018800156) (lf 12416491657) (lf 12416491657)) (node (lf 15906414733) (lf 1026938369496236116) (lf 15906414733) (lf 15906414733)) (node (lf 140203773452463) (lf 12349259798) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 963875882702389312) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 8855337969871575646252) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 1144042956669141088) (lf 52232775720983) (lf 52232775720983)) (node (lf 9372063017957162926262) (lf 12349390886) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7969714099905612644488) (lf 1144050653854679160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 745557) (lf 8191029983444245594120) (lf 745557) (lf 745557)) (node (lf 3326223) (lf 114362363281476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8855473066865280729112) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8634040102376557953088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 118756651761676) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 810733704162213916) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 8043744272225569259548) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 131948912312404) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 12349292570) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810731505810817156) (lf 1117002667811340360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 8634040091381441675308) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1103464382010146836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17181868268) (lf 12349423658) (lf 17181868268) (lf 17181868268))) (node (node (lf 1286173) (lf 7379472332187444281368) (lf 1286173) (lf 1286173)) (node (lf 69823216672815) (lf 864791190456238134) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612367) (lf 7231871349203642138632) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 130856380121176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 8633850931400998748188) (lf 12148121765) (lf 12148121765)) (node (lf 119310502125765) (lf 8634112159970596012096) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941677) (lf 93468420816916) (lf 1941677) (lf 1941677))) (node (node (lf 3288473609) (lf 900814492534374444) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192721) (lf 1144050653250650196) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 972865486348337184) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 136348502523988) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098979476296319140) (lf 7896026217641687826484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 1103473179177041956) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067249) (lf 118759067680816) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228128799) (lf 819738700702728216) (lf 4228128799) (lf 4228128799)) (node (lf 140750441873568) (lf 100062001266742) (lf 140750441873568) (lf 140750441873568)) (node (lf 6510223393) (lf 12349145096) (lf 6510223393) (lf 6510223393)) (lf 3244337))) (node (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (node (lf 10847144907794593103878) (lf 819740899725983772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772278987) (lf 8634058121173113978952) (lf 15772278987) (lf 15772278987)) (node (lf 110621361578709332567638062) (lf 828750302432985110) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1543675923) (lf 900819990092513334) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 7379517379178834346028) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1053962166686449754) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 972878685588357156) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 1117012563415990362) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107986675685179542) (lf 9150485879449511854132) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1117012018962432152) (lf 7969624018563054534664) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3514795) (lf 15973417070) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732817) (lf 900803494800850968) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161633475) (lf 9371927874227233570870) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 8191291192222633558024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 864779649611399312) (lf 981868288093667352) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 56630687899719) (lf 963875879145603136) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 972878683977744396) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10537246853) (lf 981868290710913048) (lf 10537246853) (lf 10537246853)) (node (lf 96768164659336) (lf 8633977032190565351452) (lf 96768164659336) (lf 96768164659336)) (node (lf 129755929673868) (lf 1117010363385823316) (lf 129755929673868) (lf 129755929673868)) (node (lf 9372026984762365821102) (lf 107762206408726) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83417800140907063963435012) (lf 109960491597896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 981879282807242796) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 9372063008604333998182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 107763280150566) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7969822190145161560200) (lf 7084252369413516525592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184537) (lf 1080962874132398132) (lf 136902151184537) (lf 136902151184537)) (node (lf 696349) (lf 6125039683181291503624) (lf 696349) (lf 696349)) (node (lf 3162391) (lf 111063962566726) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 9371999915328597213208) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 8412697187890150195264) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 8191029990041315360788) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 85770967351324) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 8634040082585348653084) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1053967664244621396) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919390896) (lf 90170691190816) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47830433718291) (lf 119855827861588) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499315) (lf 8412697176895033917484) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 16442884116) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 101166881423408) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830101) (lf 774702705234247704) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 1144036915530088654) (lf 8191102041038283653128) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260711))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 7084360458003596869660) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1026930672914825288) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929871) (lf 972858889278570516) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 864790093561856052) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9371981903129110954012) (lf 3288719403) (lf 3288719403)) (node (lf 16174948553) (lf 1053959967663194198) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 107762877497376) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 117657073090646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296204436) (lf 7379562419573154644020) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865689) (lf 2007224) (lf 66526426865689) (lf 66526426865689)) (node (lf 17248952513) (lf 13154844740) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228112407) (lf 864774696976515096) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1080963973643927606) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 9127313416) (lf 7181475939) (lf 7181475939)) (lf 3424565))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 8486322014807327686684) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 1035937872303882312) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203907735787) (lf 87970996813846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 963870384875814966) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 819749696624312364) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 9371972930014716657754) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 126450683084811) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 98962489638964) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376087627) (lf 6124985639985762959368) (lf 6376087627) (lf 6376087627)) (node (lf 3211529) (lf 999907975236206654) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 981868287690965016) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530236715075) (lf 1080963973644025910) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603336999258325028) (lf 8781623031379431981064) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567))))) (node (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 1080947480969510936) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 8855464076158700388406) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 7969669056758351577100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 136348502523915) (lf 1400971) (lf 1400971)) (node (lf 12416508069) (lf 864776895999770652) (lf 12416508069) (lf 12416508069)) (node (lf 15906513099) (lf 8486529204579442917448) (lf 15906513099) (lf 15906513099)) (node (lf 140203907735759) (lf 91269531746326) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 864785692092792876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385285) (lf 1117018059967332448) (lf 5973385285) (lf 5973385285)) (node (lf 16712130743) (lf 114360215797796) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394325) (lf 139647037456480) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 1116991671688134708) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 8191020976244990836744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 1071975465952673854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 1080947480969609240) (lf 6644097059) (lf 6644097059)) (node (lf 113812943986883) (lf 1053947873035190336) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 972854491232059404) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 1026904286984699928) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 85768350105628) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1053962166686400596) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 7969903249436533407766) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 86321931657349) (lf 109960491696200) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174817457) (lf 1080958476085788716) (lf 16174817457) (lf 16174817457)) (node (lf 122610110881943) (lf 134699301715976) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410315284664) (lf 7969930279830390702118) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 8412417942723020161048) (lf 10537361555) (lf 10537361555)) (node (lf 1458330) (lf 9371972909123995729972) (lf 1458330) (lf 1458330)) (node (lf 69825498701911) (lf 7969714090555602108424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 122059079008326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 7379472334386467536924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 1080969471202164800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941739) (lf 7969714097152671875092) (lf 1941739) (lf 1941739))) (node (node (lf 1695919) (lf 85768349646859) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 1026906483659112476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1080990361923141716) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 7969786161343779700768) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 125353386082388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1053936877919010860) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1103489670912180246) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358887647) (lf 891809487940730928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86322065875085) (lf 7084360455804573614104) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 8486403093894271664182) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338137) (lf 7969786148149640167432) (lf 6510338137) (lf 6510338137)) (lf 3375405))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 8412526031313100505116) (lf 125906229436549) (lf 125906229436549)) (node (lf 972888033719779464) (lf 1144024264971288648) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574767) (lf 111060607123476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715081) (lf 981883683873701940) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 810742496564248620) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8855464093750886432854) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 8191327234213792120864) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 8855301945472603127860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043081) (lf 16443441240) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 13557497930) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 8633941001194523066392) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 8412679167994082541622) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7453376393276635529224) (lf 15369789635) (lf 15369789635)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 963853889584152600) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 7896107289032050409536) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 7674584201973245181964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887580933094851559428) (lf 810731505138958360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416508041) (lf 8412580074508629049372) (lf 12416508041) (lf 12416508041)) (node (lf 15906513093) (lf 9372062992111659581512) (lf 15906513093) (lf 15906513093)) (node (lf 131407411994799) (lf 936849887629803542) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 900825487650652224) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 900814489917128748) (lf 11879702701) (lf 11879702701)) (node (lf 12544182333624451366932) (lf 1144040757645852768) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 909828290939273254) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307817394313) (lf 1144040758250029158) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288703129) (lf 9371909858729212428340) (lf 106115288703129) (lf 106115288703129)) (node (lf 120410617757850) (lf 675614715057192968) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 8191246189211708604484) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8634103130781108699160) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 963875879816708160) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 7969885229540465754124) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 1080949679992766492) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 125351037239380) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363537) (lf 118757322850326) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6641530511650192507012) (lf 1080973869248479239) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 963864884700430380) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 16442785800) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105589) (lf 118758396592166) (lf 2105589) (lf 2105589))) (node (node (lf 14698143899) (lf 9150287705672744402968) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 864791189650931766) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099727) (lf 7969732104954111623176) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 118761215164496) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 774704904257503260) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166948361) (lf 8634103152771341254720) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 7969741118750436147220) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 1144000076588236828) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1116978477548699676) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1144042956669141076) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 972878685319921696) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118207768879251) (lf 128651921014868) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347742228) (lf 8634103141776224976940) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106505241) (lf 1103473178908606496) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754603065566) (lf 7969885249331675054128) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 86321998758028) (lf 8486313005409049673752) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197630113) (lf 9371846809433940754486) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 936849886690279432) (lf 53332689952801) (lf 53332689952801)) (lf 3522861))) (node (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 9371756723147742019612) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256455500754599946) (lf 981894676372734024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438324303) (lf 118757188632596) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027071633) (lf 1116991672695062580) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 8855247897879028072492) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 8855491115348650704982) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 93469494558756) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 119855827910746) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107986675685277862) (lf 900818887963639860) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136354006221000) (lf 7231754255613330292744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326211) (lf 14497022040) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749209) (lf 900803493995544600) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624729795) (lf 981884780768084022) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 108860778528776) (lf 15504007331) (lf 15504007331)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 864779649745649816) (lf 8855401009271242670104) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 47833655337027) (lf 8633977051981774651456) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563297027211302) (lf 93467883945996) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95118293082253) (lf 83571944095768) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 7896107269240841109532) (lf 12416589961) (lf 12416589961)) (node (lf 129756332376260) (lf 1035945568885194836) (lf 129756332376260) (lf 129756332376260)) (node (lf 9372026984762366017742) (lf 891795194289569814) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190542357) (lf 105562176749632) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1144046255204073568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 972868784883220518) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576596) (lf 6346382606463792283672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 1026919677798645812) (lf 136901614280857) (lf 136901614280857)) (node (lf 745501) (lf 82472499068936) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 118760409858116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 9150620972045170425880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 8855401031261475225664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 129207851638955) (lf 5903633724897170210836) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 15772016811) (lf 963856088607408156) (lf 15772016811) (lf 15772016811)) (node (lf 14027448519) (lf 136347495694420) (lf 14027448519) (lf 14027448519)) (node (lf 141303419117745) (lf 108861986488346) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733704834072708) (lf 1144024265575612488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482931) (lf 9150548925446248644652) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 1103469879568367636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7674737340853250474026) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 774702704428941336) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672799) (lf 8412580088802280210486) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 7305658325498614562824) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 130856782774366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 8855211860285916020764) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013063) (lf 963880277192114248) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 94567060373548) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 8855464061865049227292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448521) (lf 981902372954128470) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 10737926176) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 136348770959444) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296319124) (lf 819754094670823476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332377) (lf 16443015204) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067201) (lf 118759604551742) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375612447) (lf 819738701508034584) (lf 6375612447) (lf 6375612447)) (node (lf 140750441808032) (lf 1026920777310175286) (lf 140750441808032) (lf 140750441808032)) (node (lf 12986944728738332016672) (lf 891787497708175368) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309873))) (node (node (node (lf 13490135177) (lf 3408255) (lf 13490135177) (lf 13490135177)) (node (lf 10847144912192639614982) (lf 7896026204447548293148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698504387) (lf 8855419050058031251528) (lf 14698504387) (lf 14698504387)) (node (lf 110621361578709332299202606) (lf 720658407912374294) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 100061195714567) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 819749695819005996) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1080983764853325914) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 999900283352629284) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573015638421454868) (lf 125353386082400) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107986125593821334) (lf 9371846808334429126708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117012018962432152) (lf 8190984947447971807240) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3547567) (lf 909835981346619454) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 8633977029991542095896) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1026920777310273590) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 114358336749576) (lf 1876069) (lf 1876069)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 8412697165899917639704) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 981890277923520576) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 999900281742016524) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11610988677) (lf 83569326358535) (lf 11610988677) (lf 11610988677)) (node (lf 101166211170440) (lf 8855337961075482624028) (lf 101166211170440) (lf 101166211170440)) (node (lf 129756332327052) (lf 1144031961552699476) (lf 129756332327052) (lf 129756332327052)) (node (lf 9372026984762097385646) (lf 7674737329858134196246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980732527781374738436) (lf 963880280480464968) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 94564443127852) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1103463281693196296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924184) (lf 7674737338654227218470) (lf 25233924184) (lf 25233924184))) (node (node (lf 1269787) (lf 7379400274593406222360) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1116991671688233012) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 828750301493461000) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 9372062965723380514840) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 8634058116775067467840) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 82473304375316) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 85767544340491) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8855401011470265925660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1080989262411497556) (lf 14966972619) (lf 14966972619)) (node (lf 9445818464107209818288) (lf 828753601639006240) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 6443139079) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 8855419034664868462636) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103469879702585366) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 972878686393663536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830093) (lf 8412490000317058220056) (lf 2214830093) (lf 2214830093)) (node (lf 35738356162593) (lf 900819986669961270) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 91268592222216) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 7379508363183486566428) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 1035937872303784008) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929839) (lf 107762072190996) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 900818890580885556) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8855491083462813499420) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1080981565830070358) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 7969885240535582031904) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551489900678) (lf 1026938371845161046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 2007102) (lf 66526963769417) (lf 66526963769417)) (node (lf 1157564758855909568) (lf 936857586492899398) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 6375596055) (lf 7896071238244798824472) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1116992771199762486) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 7305793433487435923464) (lf 6778806339) (lf 6778806339)) (lf 3473717))) (node (node (node (lf 352267) (lf 83571943604235) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 8633895967397272535068) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 1053952271081799752) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 7969732112650693017622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 981884783385329718) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 8633895976193365557292) (lf 35737416605713) (lf 35737416605713)) (node (lf 981902380672499858) (lf 9371981937213971415130) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 7969876235535350530084) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 128651921014880) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 1026919677798547508) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107586635) (lf 828743704423596040) (lf 6107586635) (lf 6107586635)) (node (lf 3227913) (lf 13288128574) (lf 3227913) (lf 3227913))) (node (node (lf 87045020344130017658339344) (lf 83569326850072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021443) (lf 1116992771199860790) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 122054918258696) (lf 195719848296484) (lf 195719848296484)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p31713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d441c47ef8fde2122401c7ef10051ece413884689e7211427947b1908a1ec23b2c86f0ec91dbe43787b28d9f215c36744f3902a13ca006c76f00191dae3b5800c8ed31da400647678ece00323b2c76500191d863b0800ca0bf034c02a905ea09f01648275013810e404a804c0872011401637390049fcf1b9c7f3472d8dce1cb2301c6e90c050d66375835886b71bac1ad428380c20a0a15dc087057510d6031843482b3017c0ac415f80be057a0b0c05f02c101e602e80788147020c051415d80be05720adc05f02b5180637486008c131ba430446058dd21812303c6e90c0d0d5e375835686bb1bac1ae43558dd60d52393c6e70e4d1cae373872a8e531b9c3944fc1810a3f020d9c085036510de03184368873018c21c443380c610ca863c703205d3fde3758ff69fe30fbc7f84fbb80c23eea84cc6510e69417e84c806682f7079402f817b20bd43162f8802a8f9b214c3e6507981aa41e2837c65505a91c962b387050e491f0683787c08877018c21d50c38b861714860c4f50b1d1fae33e87550e9d1fa641387ea8f771eec42e87e8a17f169c59650bd880a423e26e84968f7f003484787bea17703d40b28144904b10bc29b479185ee1a822d6c845104a16b213ac05904e902ae3c880aaa17303c485bc4b9019142d618a80c8a1670c5c064479b908a1e6a402c8050ef542c642a87fd0ff60f1a827c2e5209d42be403881190de2042856c08705de0322855c323019141a60559069028d120e044848283b7076c03e90aa80130d9400450ab81f60d940a550a9805a0242853c77f0f851e563ca80aa87771ce41dd50a580aa05ac0a3478b8f1602aa828d05104e9216643888590d9d41ce02a9072a1471dfc3ea406d80aa01b2839c03100cd41760b580d305be002602a8783104e1efc1398009000641723c1c0550f061e9483947a98f421ea2830c00d015641843b247c5904e1f12850c2f30d41200642e88008f1b1e34055509f85e61ae23cbc02f00aa034c0db80690f2e047284ed093078d426e2038fd6a13342040ff509780aa032c0468069212b1dfc3c442a980fe0aa23dbc08301c60b443db509390c61fd2848d091022a04645565091940a046c4d5508f904e1daa846c6ed0e3520864388820a117195c30d486390ca218a3c9c793015520664388818a11340e41a4473f8dee169c39f508787b22146070885090e721d4439903e8f2f1e5c437877ca10b12ec0645083898e170a3b1c0df0ec542063d7877f90ba1dfa83cc05920f1052e02b80ab20d2052a83fc0ef043541f61a4907ba0721c6a0c1c041030541e60178066901740ec38d478790de1e1a3e8c7d106151ede02480a28edb21bc3e04763810600fc05140058f6e1efc3b1876d0ef6202c002478f8f1e02aa002c00500d541de05584230f1e202642e8808a0eb1efc413880aa0e7019c0008144a0e30234183878720df21bc3e9506d896a0322835d0690155419e83380aa8f4321743d050698f4221743c750678f223fe40a247d78eda1f5a002c0050845214604181c910a11e76436879ca0cb015c01880d302d6412e03380ab20961dea82cd0590f6d418e43687b6900b21b4402506190de1e323d5c7ab0401417e07e81588f471e8c42287bca0bb0514033905b8f3a4166436877aa0af1eb482ac86f0f2d3fbe0448feea0a721dc41dc871107541463df80ab0eda1e4a827c22304e5413618387d181561f44825c86d0f15214602380a28ee71dcc42850498dda1de439e5047961a1654585504584ba40027e4c6ed1f911f9e3aa86830e951dde3bb87e68ef31de4439504382aa0dca820c099093d40fe376873ea07b1c7481dc34b207321843edc8710fb540d637590348ee3218c3b887f507811de63bc885f0e3940de37d841d0a3940d619a8356a067031c2e250318dce1d64393502f8dce1d64392502d8dda1c72815c6e707161caa814c22f0055409e37c873ea04b04a41cb502383fa0f0a3f1c8750fc50e5e3738337072e0d5a3eec7dd07861dc43fa502190e621d43ec501f865e0d2a80ec07708d12cf62c98b3c90b7216c36747a78e021d2a3bac7750f4d406e3738724903f21d440f5019874e0ea41a182baa02f21943ee5015804a009c2fa5013846a0bdc15d5011841e02640e6500f8dfe152c0a0851ea01b1b4c39a500b860a07e41e3500985ea0aea803c64708f6125a802c7530e4d3d2e37c83b306cd38ae71582c51e9508b6116822b0755400e04484bd07de120a800c6eb071a0d527ffc7570e693ff605a80c504293fee2228dee83070174073818300f13fe642287a29fef0cdc1aa4ff5810e0eaa7f9c0bb018200aa117c22d045e1b92299c70f0a66018c25e84349fe3018c25e84329fdf12fc2414fed86a604ba7f5c6d90dbe14d27f4ce6d1c7a145c731472d8eb61cb27f3c7030e553f9601383eb07da04dc1a886e49fc703f4098421d815e02f410c4217843a02c410b4fe18dce1cb27efc6e70e021ca27eec4b909c93f6e06182189fb30bcc34f45398a721b6c29945c18dd6097430445bd8b8203142de4fd784ce094c0154fd58de6158c38e4fd38daa1cd27e8c71b0bf63f3e430882f90e220ba7e6c04f03a13f2e081810b03953f2638d873d1f8f217c7e2c87510e53f0e37885510e393f0608581b29f7f1bcc38e4fbd86021ab27ddc23105ea0a0a7dcc301058d) (ReplayFast.packedGroup 6 0x11ec24e52038bc61802900c73108ea126a8adc65b0bba456c31451ff8cb2178431451fd8caa028416b4407880e103c01551fb87660f0a86dc089010e436a8fcc3d323ef0bec35451f5901e213a8f9c70323c947c62ee85fb22a7454c41a51efa02e0d228f6c083010e194c13182d885a709541694817902e207c28f47e78e121f9a8f5c567238947a604480850b19479e0a08e92a3cb1d6c39351e38c961cd28f0c3270d85472e04180852395190631f86410c861a7a8efc6570e79477612e8602a3b71574471c119207922d63798fd0911f209c3ef47b3865e04541a54793810602140e74677895a19dc3d987929113222445a888f0236226245ac117022a238a444c889116a046446051d9a3b205bc1b28e4ea3b336040b78e5ca3af1d5c3a651d58106021c18c82d6a3a717742fd51d184aa0b628e7c4e50935473604480852181472e10681cca3931bac39a51c7810602140e651c58e0a1ca28e1c82b10f14706382856b0eb61ca2119c233046a1b928dfc72f06861b9411a83aaa37b01fc16e8792a377016410f8760a37312b41f1860f084946de04084ab0f15033e06780d91ad146d610f8244a36704ac1ae51b18dea1cf2076c0ed235f079c06451ad898a10e2021c04300f121ce439885ea3573ed4797860f1f4946a62ff91a79f9e1c6a1f9c4f70a5a0fcc372519780be465a8d2c4f5224d468e2ee85fca343165461f519fa22218aa8cec6a923371dcc4335199a2463efa8cbc0630a7146562628748a32703b410d51918166086a046d0950119463e32886008f5300ec3d4518d8c8e18ea8c5c0d500cd46261a2802aa30f1d943be506980ae41a2853d0a70551461611182a8a3070144015418f81ce063c03c51818bda457638886e48f830b7418387c1055105860f4810502c141ae25e915c8293074c8358148a2ff1c1c1bf8728a2fb18ac15283a4a2f7405c3fa5179867a0e928bbc0a103a145d62ed85faa2e70e541ab517187361cb28b7c12906ad45b612a8354a2d71d6c39a51698e0e40c209cc4f50b1504ce09c80130265459e32d873ca2cb0dfc1b85163906e18b28b0c6e70eb243828afc6430e6945761f78434a2b717e48acc80f1079455e3ac8734a2ab0d3436585fca2a71f841a45151866e0eaa8a7c5ab0b01448603d807f22414536131835aa2970e3c1ae5149814206ac0e751418dda179423d8589228218e28a3c7130a7545163898370a2871d7419386baa283195c2cf873aa27f0cbc1d983688f8f20543e3513d835644ee23d858ea2731c4c0aa83708c5b196c31651378bca18e289ac47b0b1144ce2f4802aa26301dc235512f8eba0c9c1ec512d90c21c7284cc6e9213144ae3ae8734a2530fec2fc497d8bd2179c015494d929a25f2855c3132155449e0d5858aa24b1a240645123a1260f0a890c3010591447e12e8354a23b0acc31d511b831a072a88cc5e50c05445e15983a4a22b08ac15d5113810201fc886494d8b322532888c8631079443e18c83d2a21b177431740078f1e001c13a510b810212b43c5510981060384064445587ce1154219510781de0862211c423100b201403550b783ce03bc85b51058bd618e2881c7930fd20ee2880c5af21ff13d42c450fd8caa12727e0c5831f8143ee2f5869ca1f31cb410c50f78dca08bc01585e704d1437e0ee83650289434e32290d2a1a302840e650c58d3e434434e48518be64312168c3c910a2072402382d121bd43d61f983f10dc91e8e1b280f5209e1e8c0a250f3879e1cd2878c42f140543be25b8434a1db1a1c3a450eb866a0d52874c6470c7d439e2f2860090db00b443646b58d6e1ad439a50e5819600b403350e38eae1d2a870c64d0e69437e098813902020d5286ec69f0d3a436e2f5863ea1b319fc06450d781fa05823d6c201011e1e1c3d650d587da104a869c5e50c7d1e663cc8788a1a317ac30f5081a1020802436c86d00cd433e2749096a19b0d243ed87f3078109e63d18278a1971dec83c47ab8f161eaa864c125049600aa3d4c50b023d06860a387a9034142ee08f879b8f361da2854c3e70875429626283e70869425e36787d8a0eb12dc21d507189ba1b0a832c6470e69041e012810706ae09a282ec40b0ca2403430050518c920b5a7fdd05b00cd3fd63fd83c287db0fb41f586e49fbf1d4c7ef4fe58eb23f8243ac2df10bb033c01b82c510b90dd61ba815a90e30d4c437c04d026921b63be8787011d0dd6389836e86db0db436e837490cb41d4211485d80f641c242dc05920a1215e0278fe4800b016c002479783a64192299c5330a69076e17481da81ef03dc3cb485380f6425a424c0851fe9211e0e990ba908b074c852483f83a6417241cc07b215120c62288ffa80d70154035406780aa019a034c05500d109ce02c8272812301ec048409380f6024a0d0c07d0341108e02d8422811b01ec0464471810211c2210c05b0841109602d842484ef016413b427980b209e20a3c057028d052602b8148828b015c0a2446f810211ba047c07b011d1c9637387249057219442d47e590ca1f92407c86510611f2643887c88ecf21743b347b590ba1ed23ccc85d0f311e2e436878a8ec321b43b047fd90da203a3fdc7fd0ff51f863fe87e08f9f1ff43e74829905620a2411c82b104520de429883e9067214c41b480d90a62032413c85310651b3e43a86ce902b)) (q (ReplayFast.packedGroup 6 0x496c8e24f319e62228444a8553112d471606080bd00c6017c2e291c50b85479e73f8daf02d63aea7c1c06100be01746dd8e8302d63b022a7cf830a9e256c2b0891e8a9f152c2a789249f07228444a854711353cc6798855b0aae2492798c9410ac2246a73dc0c1017a1c147984ddba3ce0e6c6c380611cf63cb402f8ead1bb63c648f380bd015e497c10d8ee702d60e2444883651f054986380925a9cf7361c6ed91e724c649941cf8f1900be02f4057821b1cf605d493052658736479a931cddb1b0e3c640b7925f24c3228429f8896a4bf0e7c8f34f1980c6017c02e8df91b2a145c6f64ddb80be361c031853923ce256c92f8f1924c2498c489926511360e2c6ed5265817a02bc02e816303fa086c6d45263870a376e6ed88fca4c3479c1cd9260a1f7187c87d8620a4c3017c6c380630a72497c4b5895b23ce244c930926311360e2c47e83b31d35498e05e80af00be058c0fe821b1cf5498602f8d8700c614e448991e712b602f4057839f0436226c0fe816f1dcd3c6602f80630a7225ac030805d1e5a36f4742816f11360e741c5891311fa0ecc78c525f8e02361c92dc7532035479e6c38f731f6f030405e806300be3edc3a985c50b861c148e2c4f50a6d3ede06080bd1f6d38f606080bd015e017c0b18e3d23ce05bc0ba8e93238a39d28f3ce3d02c6030405e80af00be3db4748816b1d9e471610d875b1f6f1ca48e28f318e02171271ec163018202f4057805d1c7a086c3ad8729238a1c042e28dd29c7b3cc402f805d1beb37440b68d8c9b0f237492d8d871c7a37d27d8ce431f6235fc02f805d02ca36327d8c05f1c863cc602e8d9e9c87390c0b581711c71390e72181671ce938f606080bd0b8a14943738e3d0e460e6c39a80bf0c9a02bc32a832b00c201741ca8d7d05393a3e0b38e8e9da3392439a4eb182d63b42724c0c1015e19342724df59b0e496c0b185710e0a37d471ec163018202f4057872723ca1d6410d84e51d9937d66c3925b00ba1b9c06080af0e4638f47248df521c21392724c1630036003c75892631c913ac602f8eb09c93059c0b58e489c7b058c05e80af1c79361e92d816311ba030405e80af0ace17147988d871f6238f61cd821a9b0f02f406085c502c6006c0078d87026a0e441bf8fb69b0f017c02e8e3d1b2a05946c34e3d80be49940b88e3c9f6f02f406085c524c2058c02f801b001e23cc6ed926502e2498c71e4ddb80be01746ca83651bb53ec602f805d1b52499473d4f319e62496c05e88dd0182159c2e2926100c6018402e925524be479c7d88fb70d660a828f3c0bd0182171402f91e69e63496c05e88dd0182159c2e2805f1e62499c92a925f23cf241c8f38960a4cf237405e80c10ace171402f8eb111ba02f406085670b8a496c0b1805d0036003c9329267070a0e4491881350282361c49c811911c9499e05e80c10b8a058c057805d0036003c10d8da902ca498c6c3526582c602f4057801b001e059c0b5839b04363924931c395026949860b180bd015e018402f805d0036003c6de8e8502ce05ac7898e511d8604d41c8821a9e63030405f806300c2182c34f8f311f6f3e9c3078fb6a4b748dc1cf92552462237492f80bd018215ac2e2856d24ae496c7ac926124c6107492c5263926e0ecc487526192320ecc4c7525f818202fc03180610e061c9c30f86210eb243ea92dc0bd11ba03042b585c524ae4794381925924b610744bd925d8b32252a92dc56d247149664ad85991271495e0318f62a4ab018402f8707067a0dca929cd7d0e6949461d99027248f0f046c0c7fb10f9237691988dd246d35f6007801d0ca219541344d7b8356072a46ed251248e48a41c48701240e0e5491988f311ba07f46bd88e891bb48a41ca8701240e23741c4925111e6491c9198d7b80c2017400d800f026a48f408c8d7d00be017400d800f026a48f408c8d7b06ca3602479c90303fa23ca928d247017a48cc0578701240e086c927c05d1b5536861b28da09c8b1f6c1a54e4185f60a7271bc11900c2017c71b8e411c8a0d942cc8902a49b017c924524b924a22540fe890ea48f006c919800f24520e5409a80bd015e1c04903821b0712017c923923d24921664450524982d605c471f52478036003c09a806100be39f47628e4b02ce2244922c3651dad490e4ad81fd12251a0e03180610d061882920c8290bad48fe030805f067a0dda91ec897128207f4488523b80c2017c19a8372a473246c2cc89249d9b017c02e8e8f1b9e05ac7665237914248d62cc8896a4671c041cf9004a463240c917c59911f148b603180612457178c30f52298e024012913c06100be0db2912c2df10b500160028274a4471b7c3718236a4430cf41d3521f843e037e1758274807f00fc06f80789003128423784031002204a876c75521d94406386874a8777078417683ba8d8313dc35ec3f70dc9076635e87310d810686239910081f7076407d81b702ca068290ec04d0c0d486e891871e939b273490d89a702322aa290dc115023628024e6c9cd14ce045c5bf521990c220bc2fc52178d061c243a451558dde1c6283ac7130dc92076233907508d5206e200881b0a1e1b2436685fd111e0d2a40dc81b103a209c3f09154a42b1b2c1a65213880248462ee85f8a41f0df481a520d8e1a475a905d0390699482631490530e75481e1cd91e4a40b) (ReplayFast.packedGroup 6 0x34bc39a527f8dbe1b6429b526b80c208e481fc05d05393e9e00d800f239204d26e7c07d084601746e788851be5373e02e807d113a373a7a4c5e30c0d38a60c680bd015e018476c8f1b200a08541e481c91e920ef40da88751c5139ee17480088ce739ec935807d087a108c339889d1f6a22147d34fb5887a0304057844308923e5c7d78fb309ca121471e8fac913b10f444e4fa7818202f405780631f463e7c27286830b8a1c3c8e246739cf649ac03e8fb50ce522762118d9a8ce710f4211888500c63e8472480c1015e13946b2805f1d4a01847918fa70846014c7d2818d0aee144493e8ee301a605ac45488af10fe4554377885f1f8a164c44e85b1116240fc39d8673029149f68959004a4bb44ac10d4fb58892108c21e926b1cf6366c06080af00fa3ebc72484e51ace0184797925d0c1e49ec7da4e7b80fa10f406080af00c249d42218d3b1cd6394c7388e5f09ca39242428e671c7a49ec73d8e72a4f71abc39a524d80a649340e9904aa4f31f6c1a74e3d87c612a406080bd0c161a0c2e285c30a2215ec71e8424a4eb018c7324621a4ae104a30ec6210db21872802c0bd015e401269dc01f001e1ba42098d3aa4d7396c9359277030e49d293bc0631ede11247b25275887a108c2bc526b887a108c02f926b02c615842bc8e9102d63b3a935c42300be0174935819b115e157c7b7526ba4d610f4937c4230add49b67ae84431ec949ae03e843d0f323dac21e80c1015e1394221806100ba007c0078f5d0826495c78a82a10d6639ec7ba4d59892238823ccc0631ebe030405784e500c601846ac805d01f71ad4150407d80c603ec03e8f6489a306ec3cc407d80fa134421e842301f615bc2288d8380c63e92268c07d089a114407d843d084613440b1926d1b06366c9354d83884602f4057821b079a42646c1526d89a2058c03e845101f610f4211806300be49b40b385791d4149b607d807d09a211440b1843d0846018c2bc8e609b07018c00f800f0af2104c7c644d180fa03ec2688d83246a1444228806300be3a947d28e65032200bc07a8ee31ff6211292bc70f2459490e376873aa44b11ec31c4d8380fa114407d8d83246905261b282e90291360e031818d1f4901f6211807d110b157c2a9895480fb133c07d805d00c637b403e84cb09a210f42118deb244a058c0c681911b06368c44292398a2215ba442c05d00c6017c6c881d301ea01846db906905d2375a03ec05d00c634ac06080bd010201f44428de71b3219342c29242a44b018c07d805d1bd601846db805f1b22132c268843d084602f405785770a2217546d182151bae07741b282e903b636640e281c31ae2360c03d80f50295254e32a80a1093d03ee26780fb12a537fe10f922492a716644a940fb888e1114265843d0846030405e805d1bfe37546978dfb24721444326857902c603ec921c5c3247b1d5439a40fb888e0174211843d088a37ec6cd8d891eb234bc6ff80bd015e03ec9278191043649bc1e687349b3706342bc40fb83a615ec07a80fb028e366c3cf8585102238dc6f8523980ba111c2228dfb215f10f42b746838e121a0a802c191043539ee307925c9c7b42bc2374e3787c611ba6c3c7db0691243e11f85fe912702f4057816304363ec23ccc08f0f32047a211d26d1c7a361c44984230ace48e405e80af02c6086c00d800f121e493c7ac816511e604d41ca8da180ba3752479c05d1b11205e1c492548847108c4499259028202f493680af02c6086c00d800f102e166493a88f8902f058c00d800f24ea240a211cda124ae02f493680af1126058c10d8e3d0a7a361c264806300ba23cc005924b02e2119491e83fb24861bfc27488170a1d002e02f8e7c8007002c001842291e702f493680af1126058c10d805f1cfa02f405788f29b433d6405e926d015e224c0b1821b00c2017471b8141248636846ce4e37817a49b4057889302c6086c060805d0036003c93b8da91cf6171480283950712236c47c81351c6d49de05e926d015e224c479c1630436006c00788f324eb499c09a83891f61495e05e926d015e224c0b1821b1b0e03046ff8e7b0b8a4014487924f24863d640a0838911e53d6602f805d1b2d243e031805f088e3a940b58ee2912749dc6c388931bfe38f406080bd24ae48a43ac85c50ad649a2449d26d1c7a030405e927724524954449893724ea243c44a83b30ad617147ac4893817a49b471e80c10ace15b444985c5116222441d98f58a4ef0e7c91b5275912215b447a52738c961802938c9530b32260245cc91b023622e2937c64d24d13ec602f805d1f6104fe2cc891a827704fc09d9060a4db1d6c1cd87271cf63dca92dc707070a47926ffc06300ba37fc7d352579b0e01743938e7b24ae37fe2238dfe9e63194c39a4e3d9e62361c71e925b00c601746fc84471f45496e73d925aa4d7018c02f84471d4205ac76f52699142133c4564e3d9b0e13249348fb71e6202f4057805f00ba006c00788951c7a0e6c1ca821b249639e46d38167026a391a7dbcf31073e3edc7b64f319b0e1324798806300be0e7c9348fb70a72498c9358f1908a2246a935c91f088a495a798cf3124d3018c02e8468a4cf1c1c1bf923aa4cb0cbc8665263a4c614fc2a9891ea4c724942a0895aa4bf425c1a44dfda2a645d26edc06300ba37f43078dea9b0f376c73d8d8724b7))) (q (q (ReplayFast.packedGroup 6 0x3d40308db7021e02fc029800f003a06d48bb81db1ae212442448ddf1bce00ec1ef811d00fe02043b483471b82087c15d8dad21ce09a203fc07f04461d920edc035011f0334047414b80c6017410e8deb00be364407a8d2b087a40141e6814b1da237a20a5d00500ba018c02f8d911bae07740308db70792371416f83650f1e0374265814b03b601ec6cc81c51ae1132e02e80631a56132c26689810c9a49f23d6c64d0c051e3e0c880bd015e085210ec05d00c610f43c785530a16377c3d6821d00ba018c02f8d9102d214f4087819511410876339805d00c634ac10e47ad887a1e3c031805d0a16377c33985590aa61eb4404810f03a1202629e805d00c634ac39a83cd1012167c8cb9262901302f4057821b1f6e260a3d6c06300ba12444188de8843b1cd41e6821c8f1f14f4031805f127214e42cf84230c4325042af8954884b06ec3d6412f873e15ba07dc05d00c6373407d839f00ba018c02f8d91025e37ac28890ae825f14542a3854d0846260a07dc43d0a22018c02e854f0ae237aa000c621025e03ec0008e651cce109402e80631bdd109602e8de5087a12bc71480c1015e3924272806100be01741ee8d891b2e063428d927d03be36ac6df927b00c6018402e861d1c06014c175860f12f622a44418425101207ec3c74e6780023682732c0fb0002397e031805d1bde395e6f2843f1bed395603180610e1e187a714c05d0036003c3758d1f031a04d26cdd19b0d4d000621e8e29000203ec097806324da018c732818d1b361c8c7d34e5382d642040334e299c521134000843d00c639247d04e2981f6000440348f38e461cd244ec64b2405201e0318f90891f219c38f40018002058c223844301f604bc21e805f091e397c403816b1d39201e44280bd015e201c7148ed91dfa086c1e6835324a5201e44280c1015e13947248e70891f018c936400181f6018c936812f01f6110c000818d1cbd000631080fb0886111c247851b03be12bc4038f9510fe018c03080531e3a00047a686b30c3a49d47cc480781f6110c22380c1015e10f42728f94891f017c74e40fb81f604bc310859f087a007c00d800f113a3c0c310805f091e146c71f448f9e42188478180fb087a123c09743cb87961cd2247c8f3095e38f406080af00c2017c7358e531c7e123c242849109ca077c7338e0501020f8c01680cb100e46e473986b31cae0b7c926927d1c95201e065808100c2394c05f8053003a201c40488110f0e1e3c238883905ca189415e82bb1ca93c86781805d088e3622781c0631cca03ec09786210b3e10f400f801b001e2276339818d0826227409a872306a615d4730cd290c0538be33086109a53018c02f86df0db214ea2e6c661076646c207dc43d1c7a0304057806100ba173407d84e48b9b3dac2e684471b4117360318f6489571bc438e412fa5061884694928d025e49da000c0d505be1e2c834877b0002019a097c59f232e1734030805f00ba014c00d800f09564a247378f551e5e3abc242849101aa0b7c0ef8fad1c6a46dc016829d0f0a1dec047835300ce06d40b1812e8957167c8cb85cd087a030405784e50d46018c030805f00a6006c0078e611e9e3a847908d6301aa077c16f848509223e6c7178081095646dc01687d10f0a1dec04782c500ce06d478181631fd9173621e80630892153c947895b0b9a39940c28ee2a51f151c2a6839f130549de93b928d80ba375447986210b3e465c21e92810a9e0614946806300be01746c88da30a2a17344ad528d80ba144c4ad85cd1b5534a69418d290e5e4a2e21e9287818202bc35a84e49ac73e442278fa49a5310f403192871c7a34a49448d63089e3582944c44308923e5a943c43d0e6a3924941528588924a12941c06300ba4a1c4189289250637a2944c4491bed4a1e9409283250b111c7d7528380c634ea93ac60f11511f4e3b787d29a5b37bc2208de49a53018c02e8d2d1a5611046944e4180c20174720523f8de641ec80f4e3d803e003c3748412913b19cc7d348858036003c37581348f3306ac91046cd8e1a48fa339c01f001e19442094621910a19cc21e842313061e6471e853d0c4225ec377871910c21f6c40c889d088615e429e89410a1e167436688c5069604a44744e71a4fa3b7244ec4231c7a221421e8d9b0ce6108c4c1862112f638f429e86ef0e32217c7e28799083a256c030805d1b66374c30789410b2a1cec4b785b1130d188671e88850c42108c21e805d1b363752310c423087a018c00f800f113a49b4310856e9c7b19cc211898300ba25042ac8dfb0ce6108c4c189410ab21e6421e80c1015e018c030801f001e111c6c184130dd219447da8faf12f6139493d91aa9b07110c7cb47998ce622143cc84c90846260c031805d128215646c18d3b1bd5360e21e80631b363d923ccc6730846260c442843d128215646c18d9b0f3136be43087db203d34ee7d084511f49221693a8673087a0304057806111e6111c2218d3b1cd6397c7298e7109ca39242428e671c7a25ec307927b1ce5089e11382250d9d1ade367885e8ce719cc4798423110a19cc35b9283250a10f4211857900ba006c4388daea50b4a0c2118673087a01742bc8dd0a50719cc02e8dd5031a19cc940c05d1bf549ae2728e4924f91ade33986b69b9f178c30146b7887a373c72480c1015e139493586b700ba) (ReplayFast.packedGroup 6 0x17402983dd0076106c2cf842303fe02a405281b70f0e023c6bc41ff8912074c030805d0f1a35ac6b682df01b207fa3c6c06100ba014c0488dbe883700ec1ee806100ba014c3c6851b083635dc0488dbc8f1b074c07a806100ba051c3cf8787011e35ac6b68d7705be12bc3c2478b8012188405384190efa04bc03f819102c600043c584a900ba36ac02e8dc900c201746df80d903a603d402e805305be419c1b28ddc8f1701746f8478583a6036483447818a3649ba3bec76d010201742448df08edb01ec35ac05d1af106de3cf81b70f1910660538e5e84eb0aa43e291bc83ff03d491c9068836f106c0a3412f814e01fc00480011cbe017409786b31c060184031861d00ba03d40308053052236fc6f28db10c1e0f7401d821f11061efc90f412f887a030405784e4823b02fc05783990655029e310807f03220024221811d025e029c2488edc814f04bc310807f03220184762812f00120004017862100fe03d40db819102c6014c70680cb014e0a4475e41b7825e188403f80010322058c76480f520f21dec3ce90df1dad04be004800102c61884069802f1ff610f407a812f108a108c91c411d80120004017862100fe06440b1827501a604740db8067088e110c0308f1b01ea030405e877b0f3a1ff409788451e52144420b841b091616fc792857b08dd06de0db80d3088e110c01780f500a63e547838067043e1dec3be879d091621147d5841701021d920dbc053000e111c1488f52800f074c06980f520f20b7c3bd877f0f3a418c422841d0836001a08ec447036e38cc22380611e5608e4069802f087a04720dbc0d3088e00bc07a806100a606dc79580a71e0d06de069844700c2385470790730ef61e7486f8e24823b019c0dd807b03a6034c01780f500a61dec3be8781036e1e7482a87b105be0ba4423811d03fe0d8c86640a780f6029a13ac4471dc9029e10f80a720e6105c8c340a7843e01ec06590730ef61e7483191bb028e106405382748c43002435a876d0c4210f406080af250611246c184e5088e018c030801f001e3ed44bd91ab08261abc84c476d8b3e146c8cb895a8d6b4a0c0048621089200040b39289092238d4065859b10d91886000928102d2002428b807f0d6a18844ad855f073e259a310c06300be14e42cf84230c42154c2ac89828d6b018c02f889b0a72167c45084230abe22ba2d2c387120501fe000810f00fe3ec40b1805d001210f402f85a51b1a350c2238e8f018202f40578e4924ba13922d2c07f0002059c6d0407f80fe3682136c36511f9024601a807b01ea074c04780cd0f121e143d087670f1609b40a2407f8012018c223807f019649b46ac8f6a80ff000401780670012111c000802f017e018c030805f00a600743bd877d0ffa1e1c9368f151d2a3dac07a848509223d9c71084a907c611c4048807f0c4a0af415d8f34843b146c44d412f83be146c0a3400980c600247b240aba1261c7a004c0090156018c097821d1ea1132e3be8066843b0004055821d01ea059c03180611e4641e43bd879d21be3dfa185c301078d0b9606080af24d504be0978063087a0b949438d3a85cb0f24802412f80c63592004c009025d088e0ee8e7a825f018c7714009825e01f405580090002034c017822304390b360b8802f0297074c82f412f829602ac00080631ebe017c0318e9f01ea05c4069802f087a4a0c033877b0f3a2114288812f0ae106de0e980f502e2034c029877b0f021e743c587b1108a080428885a524dd00260a580ab000205c406980af00c6018402f800f036a06ec0db8f1f1d3e38b40e980a3057a00243db82cd1e023cdc839821f05ca429a004c05f00c63a7c0308f1f0d6a00247bc41b780c6017c752806300c23c8c00081b5036e06ec0318e31017a006c0d980ab000202bc00780a309961edc166844d00c61e3c3d2848b0eda3c1479c808106151e9622688068f1f018c25284a10eda122c2c28f8e8edb018c7ce44cb83a605c406980630d6a1e3c3b684cb09423e723c7c6b5017a006c0d9844d00c6122c2c28f8f0b9e129444084ca8edb02040048f768d6b018c16f82e91e8d132e0e9817101a600bc029904a836f06dc0318eb686170b943cb422383a6394a0a5c14b03a6087602f80631d49052e055800102e2034c017843d018202bc272814b043a088c03186b502e200bc7188f51011e425483c4223821e10f4031805f0dd238f46a48d611a66074407a81bb09a21004465421d818202bc21e84e51c92018c2448d6500c61cd435a86af1f520bac0b880d300c6014c7ce8f512216432a0a5c06300c23c8a07dc061207d02ae02e806300be36440008dcd01f6052c6d181d301ea05940a387a10f5e1e943eb8ff90f3e10f410e8de901b601f410081b5037602ac6b8407d8b9e01f2055c0db00ba018c02f8d9103a603d40b281470f4a1f5c7fc80611b6e02bc029800f01460af41858dc104460b3426784cd1b8a220416f80aa86170174031805f1b22074c07a8165028e1e7c3b680611b6e0b948c2421d80ba018c6d180c1015e392427286a3043a0c2c01a803b1ae212446ef430b8f0e0174031805f1b2203d40308db700a6023c6b884911bbe12241118de71b820f7c03f4223815e003c05182bd00c2018c02e8db7059a371416f80d90615023e0dd808e843b41543c3805d00c6017c6c88da302ca)) (q (ReplayFast.packedGroup 6 0xaa78fc2fb078d3c7684e871c9c5f07b48bb421d9c5a0c84717821d003e120a78dc31d05b53c1e40a884a9e0b0fec26489529e071be41d9873c9e031bcc38d4efd840a0322716c0890982120c00f83e912a6138435780c90e6a068c7164ee58182120a717c0890642368c10e84e11c5e068c0644edd89921a9a01ac5e10dde00d276cc70d0ea13b5e38486229da30fdc1f48600846b08d411586029cd739ac5bd4ec98dde1adc8ff4ebd9ce23ade6d888789d67102c9014eab8cc24122752c3711d3f07a474ec10503651f763ee901e9d1f218438f4e698bc639a2743c84d0d4d39ce26786a69adb0c646b64e718dea198439d4e6b8b262df2734c7030c31343632d86691a19399e2d185a71921399608d81191361315e2a4855f18ad02ae05583c69cbf00ac1a28e5789f21b92729c4f902ae451a4cec11b02322672724d17b078d390e2ca8cf09c7b1b9c8ab4e338eaa1d34718c6d10e6938a63ae8321043a120c0138e291c5f44ac716c6d7074d38a60d981e307ad087626c84c10439389621784d08aef15dc0cd4d658eae359270ac6e722d5383e2cc88e89c1b06ac704c58b1be31b8c1d3487390e61c726f7c41d0c21379e32d808e9bbb08ac3034dd786320b6a6e6c0bf0055372632d90489b8b014424f4dc3881a127a6d7cdaf1f7d370681d8fbe9b7320dc43d873c9b6f104413286069b6b137420584649b63218c8464d9d815e026c6ce802a9b5b19848d84da583c603226d1c32104393686208849e9b3b1384191849f00a20b6a6ccc119023626926c8c00111bd360e88891549af309643044d779986458c65f4d73880246a26b8c6ed1fa135be12c86029adb096416d4d6b8002246a6b4c4cf0d5926660fe89989acb1d3c3a687090009358e380874c98db154c2aa853f18d935862a489fa9ab30c6c16d4d47855606bc0644d439c8e39a42e78e6c9a772ea43348baa9a670bdc34e4b5b8dda1bcc5ad4d2b8aa615545ba4d1d8c8e4502479c25b2191041e07e810691971bd4717480187be20023d1c1dd0f4511be378846e81bf192406f4883a512358a43fc031236921b6276914e90a7193483840f782e203da423c02d10a507fe0f581fe814b07ac05240cf81aa033a422c3b3204d20e60f391069063015c4234811819620e2404c3370749201e32291368ffb04a490747d78eaa485a3dfc39d23811ec60f58fc08c6718cc80947a78ea61e9a3d7c29703b11e9630780028f4306ac2c6479f83561e762c5878f8dc60eaa3c6c4c70f170bdc06447878dba0e923c0c33d06dd1df61cf8fe08ef32134354476d8ad214e2391c70b21c51ade888871c8d6b1b8430f469b8bca191430146998d5a466c38f469781aa000a034d05b00d1188619b83a68aef057c86b819c800b130417b86350d35000e001800489a31c2c27a85b10a6112be2d8813888df150c2748520884b390c6e8441b8df61bc437b8d1c883310646fb88311bf510669428d3a811b00b404644178dca0fb4172c5ef0055023e376808e843b1d7435f420384624022046c0cb011a019a0ffc4bf0b0a170a0edc6470be211e431c41b7805e462a0a4c1491842150c62441498a7e1524615414784520a0a097c697018e1a6206fc2b305a9034610680cd8eae0f52054c04b0145029e2a2854b0aa232da03fc6ef0bb6486438d407d80fa25042a4893880fb15542a1895a806b1adc38d40099142018c02f853f0aaa226c45785390b3e108a003c60f01bd000602f8009000e00047ac84491d5d0006003807f001200047ac843d088601f402f803505ca39f2000c05f000e0024000810f087a07b40538443088e01f405481d11d56017c06080af00c6018472484e50e6a1abc7048e871d6618740dd860f119902a6221805f006a124474e40a7800e3d6203ec05f1c7a351a01ac05f088e3aaa003c0090152110c223807d1f2a00d4310807f087a001c17286e70af1001e01a80010152059c43f8009088601f431080f5087a0304057806100a6029c27285110af2108c76e8f1d03be12bc069800720d23d3417586b31f3102a603e80350c4201fc004843d0af210f402e86e70e463b4472b40a78aee0874211408f8ef21cea03ec0350c4201fc21e8e3d0ce610f44798578807719cc24d4035814e018402e8dbf0012000403f8621014e00ec0548035094606440b1853d01ea014c04785110ad6493c0e980db00fa051c44089830f42052483487af05be080c048c7710e3d023e047862100fe0644053924e811f0004004807f0c42029c01d80a9006a10f403e878112b500d6068819102c601740298035011e36aa01ac061006a03d402e8d9d03a60334212859909a1023e01a807b01ea074c0668091011d03460c8816301ea030405e806100ba014c06884911ae635a46b5808109520f8c0e9812f1ada036416f8785036e144428d88111aee11bc2bd85be825f10f471e928a81a301746fb40a98c4200ec24280a700fe06440b1800101ea0024030805d00a6122c3b6812f01a236e46d281d3037603340ed80918f121e1c3d081b7028e02a420b809081a3000401a80a70c4201fc0c8816301a2493c0e9807d084904be05386b4814b16140d9403b814e188403f819102c6000407a800900c20174029812f08321df43c5924f03a6122401d8db51b8635bc16f80d90376076c3c381b6807710f424481d301ea) (ReplayFast.packedGroup 6 0x22435c894f05951ae63aa90cb08aa1a2432b87d708e638f4044846d219e1ae426e84e11ad60322865c1af0b161b6c3a646b98d7232ec8658cc08d73177411f862922b21ae2865c5e12195433e5908b2916461774865d067222218a284fc82b0376115432b87d708da2e0c5c085e10c5220f443187550fae2e048338d63170d20ae0dd87551056422e3748734a07f0cbc8674adb8b3229e2535ca6b0e392b5611c913294d7219c4198610905706ec3aa8e091fda1f5c3ce859d105629ac52a8ad515b629fc11f85db20aa1f7c41385fa9057115432b87551c123fb423690cd0fae20ac2ee8629107a405c2cc8a4f047e415453c482b95a629ec2f086fd065e18a441e9017105614141a5501b847e1f862ed87498dde3f42280c32f0dfa1b3a22ac7551c621d22165c0c909c20ca4361422f8aaa2e620ddcff908ee1e74044850103761f8489b8e0d152a2acc5568a61045e2ac48458aa6845f22f4374847308ee022480d9133059644cc3ac86e9207e1b0c84f87b70d42127c2f18703082200ac114822f0c3e13d422a508b917a022423686ed0abe1c7443087db10761ed455585e31b9e180411c841120aa0d240158a750d9608a484547e19c7a14040dd87e11c1a2ab23f0c46d0f3a14040dd87e1219638345598aa923162ac2865cb2116562c945948a49163e1bb48d2879f16360a942a490ca8fc3383453041bb8a0246d4374912b01121e747fc91370fc247042399169241e431c04484771ad644cc374859b059635ac89982390eb21ba40da903f0d86427c32b82fb0f6e1a840dd849f0e0621f42088f0300562f548ab822ea0d341a435d515789ea455a3f0d1b50a0246ec86387e1228f166c65b47e18fc240a62cd8cb28fc302243ce8ff9226e35ac23b9133047240a2165c4850c021b7c37086d904be43da0ddc7fb0f9e1f841e381bb059544ce3048603082244ca814c477228e40a46d8cdb1107940a623686e901121ed42cd894118b632c42a685e31b9e324c300805109ea1c3c81451478dda11b438e859b10c21f6c41d90550f6a2f548a38cb0a41f166c58f51b59c7a46d28e0c59b184106ee0dd834ea36b1e7428090c7236a46ea8dec32707a546ee2809168a373195c83151b7911e0d3a8dac59b196632bc65b91ab963e462e11f85dd1ae145a62cd8b7ca18f166c65c509fa13e1b0a280ce3d0a0142869238f02a0371d64863901b0db21804242903f21421b0a280d1690f3a140470680891ff244dc2ce847708da46142cc88c515322b3c56585590dda1c7443087db10761ed456485e31b9e180411c841120aa0d240158a790d960a04845c711211618a28c2c59915a145a62ce8e0d219944de20591370c0206ac8b1c6e1074d455e3ac91690e0e0e2c2b8901aa26f102c26e849f0c021d8c3708db500c644da8a3c33d0dd2178c38883a70b0e1b9289bc6e90816127c30086090dbe1b6402490f6a1af030c1094d998b323122280c5011b3238f42cc8d129b3314042ce879d226e383423690cd21ae08fc8a38599159e2b448a78a790e0e366429e901aa29f177419786f920aa1f7c3ec88270d9e140c8d14d99847e1c1c393838b1b320d3c40d87df1532209c26e86b8a28f1d648a0c599159d44de71e85991a0d1e16338866f01ea1e12280c59d0a023834883510b847e3e867d08fbea20f166456550e3847e422619790890e39435e2cc8a4ea157166454647c78b323102280c7c70b3a1e7486b8e0d0bba438c29e85430aba155455b89a515a2293c27a90ab14f21bb411f832f20aa1f7c3ec88270d9e14048d150e38b322b4452786ed047e437e38e8861105e1f6c8d1850d069d435e7068599158d1f1e3e385991735432e35b910c8f8f167423690cb0f8e16645328b57234a1e7c5c682a50a8644348888fbe8f8f16645cb46b98bba468c1fd849f0d721b0c045865705f618a43e382caa19b166453250cb867a166453290c983560e9a859c75920e5429e10190a6a15f13d4855c71302aa14d2853c3810f0142760f683c6a1030ca4859507983ee07c44e550738e0e0e2439350718e021d22834c6570c51419e377871aa0c70bec0ec505b847e415619783488d7b0fd435e503f8eb21ae27cecdcf0c3a0a140ec4cd98a86155466c47b58bc219a431442458f6a0912704c1ab0e6a1b542c54d9d898203226a3c7110f011e7623984771ff202246a3879d035e06ac7048f9d0b3622f46ce4f9d811225046ce4e098b32167404488c51b3b3e741a183a49a8f11cc23b8ff901120abc7068d9d1c1240fc2cd88bd1a8d40fe70480891ff211dc1578d9d08e602244a08d469c1316742cc80891ff211dc1578d9d08e638344628d479a8e382281dc32f201140e665c83b317a9404e447834c8fbb0ecc3ee500984720d227fdc4b509821afa7fcc4fd0362162a7fac6dd074d3fb6386874c9fc31c3c30c4fc1867a46027dbcff510f93ed63c3874c9f572f4c1d98cac9f5313ac61e4fa7800224927d0c32f21113e76855802b1f37027c16b4f998e161b927c8c4b509c93e3e8ac91749eff069c0e74f79a0721c7a7bbc483096a127a7b3c1f713553d7e1c0836c9ea720f440792109ea313944a94f4f8ea6358a7a6c00112693d1e1d991989e7300044964f3782a614e2795c027002e04d2794cc1f0b263082792c40b12a53c8e26f80c89dcb007c7724f2189ee)))) (q (q (q (ReplayFast.packedGroup 6 0x19643154b558de61bc45aa45a197162e542d08b8e9717169c2d18b8aa57f170c69452bd817e0aea95dc3d505220f5a801c38320054ae61d383a9010e462295bc085010e0ea24f8c5630a92157c4f851c7815a02dc10d91c6a56b462401592b3834e0e9a957d221034e4aba958d2b10aa2159463452b193ea153450752afa442415c0d1815aa3130d0c8c452ad8de61bc45d852a587520e9c04386dd25493fd67fa91d6a557072c0e780e104353dde7bb849ca553127407284e4a54f07ac3fa52a58eae40641d492a385ee1d2a8dfc6f10de62f926e6c1ab213211dc3a291bf1b9a406282bc33d0e1a493c1bb4201874a18cc372411f823e415c100523d8dd2192c91e52a1a0420d2a94fc65b24854a7637483430bd21b9294dc5e10cd245f294cc20f07ad4a5e388827f0bc6186a94ac64b1c79491e923873ca5270cf41bb87810706056a942d1630c01482e905871ca00748848bc81c507ee0bbc1e84eb3a33a4232411c6610d4d10ce30f861b098a10ca3fac0c320311ade7068e29250a06ec41186b71d6606ec2c98ca90cb61fd44208c1f1f571d6c84c484197a60c047d590a08feb06ec654900305961c1c60f87f51082329235bc1bb250a208c35b8eb38b2632b235bc1bb250a208c2368593195232ac32d86b710da3164729c6511d6521b62678d9b2119208e2368ca1197232d432d865110463854794830110da2f5456acf030766491a436c6511c2a3ca465a90030e0e210465887f58bc61fd2420c707067a194477290030dd2022423691ff10861f3c1c583a51ca61b041528ad51f71208e65c8cb7196a196c37486510e6a1d7c4118bd5065e423443088670fb620ec3b983490c5a0afc3544823a44245e40cf82a50c5a2104411886d214e324a948c2a507511fd6734861f09820be434e438b8e0e0cf41d283a70406068c0d3838a8f97196c37b873c81171f2c3fa83c703da0e940e882a501160b22853d1790e26429a945d28b19654a3e6f89126a51b41545f852898ada3f9a943d28d250d4a169429289251b1664945c59b15594a2694292879966167456552859c1a4a0e93e92818b32164c653527d99ea32ca20bc02b0686105a932cb471a063454838c23f0dda49ea7dac75320e135966b287571f69302e37686f318153de611f9264869f3de41a7527ba11a361e7e888610d96361a487c23f2352243c8a9c6c722a549de0e181b2a4eb195c35d438b86ee1e041c5815aa4df0ecc39f47dd822a07c43ee40e3808e038c051524f84060e92531ca6314ca165c5c84a638b26166c5314a8b9516164c54652198dc20e928f0cfcf0e3146de2f49017849a180a7cec70f0dc93b461c38d469c6746dc8d14ddd8982076259cc0d91bfd172e1d9821d0ba6171c1e18d81204d08761d98fbf1e8e217c2e58fc5204d06ee59c821d0376329c2c98cb2843b193471e821c9b630e6c193829a9b071b9c19e87070dc91e7680b905487ef377415d421d9b622ce40dd9239037619343ae821d07ee130424180290f3a427c36b912a8f3b0bdc1d286d70e6912d63ae91e087ef06ec326821d1c662ce4801846d0f3a12d4241912b07ee1b5c36883a50406188c6c14e6b97a6164c5ea4e29963a164c58f421d8c9a38a4190864d043938b615591fc9b47193c6d14db19c6636c2552caa50b26165c5534aa59942166c55247718ee21c6a6d8c1bb1c5a36c432584b51da2120a6d8c1bb167238b47358db1247139ae32590030bc63e7430084c10812120a6d8ce6b167206ec23686b70b2636c465846b78dda3284652920f0f6a171c35b4e6b967206ec90c8cac9c5b2ce473581bb249e38b46108b390376494e2c98c1e9c5b48e42ee864d24a638b4244859319721bb47e88239047e3c6c58f4e2d88da400c6c185dd0c9a165c2c98aa7197249bc32b84c10d0a18a42418e2d107a00a458f9017057608fc82a917917a949be0ec861d05f60c7413f8b1f24db2f54935c23f24c70ecc93252538bba19346508cad0dda166c552925309123f4411c823f1e362c72929ccad0dda177492983fb24bb469c908525392a62c7490fc23f1fa1360e6c1921f0b2632c26c1cca1195a32946c185c7241d493e0dd8b39242d493617d909ca47332ac2c98cb6a43f1bbc38d886110761ed490cc5931971485e6518593195d360e6c187b49cd706ec59c8e6aa41f1ed4829918aa38316745474b399c662ce28ddc59d237538ce3268e329673193459c4ddd8bd2377259cc1bb167233d62ca859919e92ce671e8b38a37716542cc8ac0a36b01442094b3983762ce48018ed10906130426c8f9d08da433c2ca859919e633e46d8cdb10f69462e33486f50e7544b619788592259351e13f8d4696732ce40dd90cf226e16542cc8cf91676462c67851118bba3f4210ed1fd0556087259cc59d0376444459c91598b32165467c4b398376400c23686ed0b3216545608cf116720a94886883d10c6203c38e92130a7a15746378a1d09ba40728abc4dd12a544de2ca8599172144460dd90cf8b2a166467d4b39863a47f24e2cb03167205044e2509f85760e92535c0e10145274e38286e49057045c4e941bb8c9a06ea40dc55b10351f5e15291788f3b0c9c0ec42cb867a45e4383838504060dba0ddc1bb0eaa422c16546b99556166c6584455883a153453542cb83761d54865909f1056115434484730f3a) (ReplayFast.packedGroup 6 0x2142d58c931a56360c27b92dba5b64ad284ec65b0df21cea81ec71d207a21ac08787fb213a072a975c65b06023aca974c2a50c554556411919b22a94b9e2f192cca5cb192c1d3928506860d1420352e182aa415a96ac38322714b362178fe0a2c7192c6e7419d873206728aec1fd078d405e1cc80d090db1ba42f1915c8b7b097c30442b58bd2179c95a403b807621b415a84af8b62469215ac651095e102c966921d1eee020c15a92190c0112be96a886d0076405c257921d22c6194491e87870c0210242de52d590da00ec80b84af0ca248f43c3921d1ad608b68b186510c02180c204822d25694b162048606a02f1944436923d0f0e06ac90e92c508124b5480b85bd8c0609342de92b4a5bf0004490501790da48f40d586510f0e4874962840925aa35ac80b92b48ab7156c47352d98aaa15642ae89f4a33f467c38d52d58dc217a495e83a4a59316542cc8beea58b06ac90e865110da48f43c383f787ee4b2496692b4a473456491c49f98de61bbc5ec486d8ca227e48b1886d257f102c300486d90da27e480886e90ca244ac01d92bf034213946d08ff2a57f27e490e8ff3a2c6194430084091c1d3686328809d1b4127e6374865110da44ac01d80850356068c0d3921d1a56180c3008409081609347f992b50906170c02f80af232e13942bc849b073227e290ec651002e02742088f76a39f164c62c455b8aae156c64150f79972157c63350039972158c5054fcb97fe154c5e64e61865e1bcc1b346b783fe1ada695c1a7034606ac04285e90bce3fcc95f92b490db00ec84c875f10da10242088d2b1c1d37366e68c209c1f0e9c1d4801906864af2695c03b21321d7c43684110816102404281ab0346069c6958e0f049a4b12707c6511cc244ca695c0850ca2170c06092db1fe52dbe5b78b75173e154c5c34b6f96de34ac2af8b6a96df2dbc2ac8b7c9b9b157c6064d4397aa15645e14c6d8b32315e2ca8c3a93f302140e381c50326017484748e7945227e42a98a0890db194494286510356068c43685c303fe12e424b486d834e021432886e90376127404e86010c121b7c37086d91a5243da01dc651007606ac706886d074e0ea437186e1068a021c2c78dcd013a104490e81ce90db194401d8e0d035622ac2e2886d082211cc2c784fd018202ec204802b0dc608d41d548ab816e1fd2436c4b908e6125a34ec4bf0b8900ee32888e70812102c208803b247a1a743c3c083011202b405d91ce8d3b4b0c80145bd8b323e9a2a3d2c709ff44dc2c98b7a884b178432c8454832f000444a403b91ce194437484252256065c208840b0812194400c92dd074a0ea41a183452312071c7f980af1dca139401d41978ca2239c205841108121e4c0cb92dd09fd109647384110812194496f842511ce151c2de92d88a8f383c47044ff9b22188a00cc08500324ae2248c49118da315c2a344178b2632a20cbd2e1084a239c208840b08124264328879325ba105c1e68787032d105e32888e7081210443c992dd25c21ba4212912b0816072c7e581a7074a1b743709189082e35ac2cc92d4832f15bc0cb87930dd21944895869d256a4af400d80af01823b9491684ff09ca21b424d8fb1038a0ea234ec02509fe4a72311d1890749105e374929d082e3fcc0308063017e1a74311486d8e2a4a7495a92d51e9a22b445588951162196c4364541892231b44f88a09014e3272248cd4309221502971c5931955065e10681cb02c2065a970c65111ce104420492df867a45e442492dd846a4af695e92b49a87324c65b854d18b5153e3568cb48923150c2ac8c68884b239c205856f082212446a183a125b2006c02e805f015e02f42a78001026a086c2128894a5b3471c96e5003a3124ad411a83a49a871244473840b258616f620884090b7a400c6a192b4a007021495c4d4382421024328802306864b622dec6510dd21e4c8c492b5004a17a427f86e50e2a09346e744918b7a239c205856f0822400c96f801b015e02f47d3854f026a086c0e884911a8635ac000811911294b7e19e884925bb239c2088409256a1944012840925b70934899500391ce102c9619003067a2124204865102424b66899841108120e9c042908f849a4ad2801c41108121e4c95a85e90ca2405a473c65120064b3484788e70b2a238296bc0ef20814b1e89b8b7ca007194480192c71ca64b3484786cd25aa1664967c59312794b1e801923d0ca20fdc96345419906150467043f7815e0fda963d2cd211f19447bb92cf0106027436e82b50749400e84c86510b7a4b1c729908f0ebe4b347bb8083013a0ad480191790ae61c54967805d1039400e32892cd1eee394c10690030e2a4b3c02e805f0732064c0e39284a5ab260c4a0896f12fe240c4bd84eb25a70cbc01a52cf8ca23ddc9678083013a4a7495a508f8376423a2a3cc9d0a8e3192604c6ed0de61bbc60452cb8b2627f2963c5bd258e4b2a968d2210346056c1b643f781823b942728496856b0fdc05f82b525694b3e37192b309fd4b2e32892cb259b179c30052cb8ca23ddc041809d01324b3424b84e501824b2a966c6511eee02740418ee525974ad4964c5e90c013f2e7e584fea58f19440dd849d0106027430085e90bce4b1695a92c39f4e4b062cc8d6a91d723ac47492b4a54f1d4c84c4b8f8e02475c3d384c70b7e02dc9534b8b8bc2)) (q (ReplayFast.packedGroup 6 0x21ea3a0cca320a61d021e2c3c5007620d458443c5a2c220d420b8593106a46447249161078a1c1411688350ff215ac2cc8ca7205621023fcc7f910aa20d42cc916116f649444f987f290ab1fe472483c5106a40942c991910b321c144fe8ca703fa196c42a8e7317e2316242ad28d10a91fe641a87f8a2bb159c3954bf18ace0e54395487d860245721e2d161106a39243fc8417143e164c18085991cce4a041e286f7192121ee43d838b17c521ee37b873b0cb60e2c5f846b788da1ada1e2c65b0e7621ec43e87730ff61aac2ea83c507660e2c8e7528d8ff60c2a8e7c5991cd546462cc8b1ca17f168c85f5023908a408482a4e49845a20d46564a0d8b46169c5064df184360ad26dccdb91947177431547cf8f9e474a41ac1ab167a47348d284f50b66167c2c7842308ee0e9c8c4809d203231c48c881cc8f9f1f3c41a4c71824e02740e74b3d845a2cf261fcdf111552cf695388ab8356163c893847311561712116c6e700761d4c39a864d045a4a940d581a30f4e2e3c978865725ee13fc20b8b090ac2133c353884d0b3238a44f9c82f047e474c94045618b32473a116c7530dce1cd43268343082e00ec373852b045a1584812834309fe27cc584c59925e927ce3fc89f3143f166471449f3847e0c042cc859318b2133c61f86ac8ff316649294561845a1d4c37387350c9a14ac01d8ca316120d0c2b084178b32105a2b0c9f3167a0c042c98c71143e133c2b081fd078e1fdc3fc877310521aac95e85d693e7164c2cc89f31c51223e82a888f23a527ce11f830113e6133c7de8c3f909a20bc3ed91d3251927ce4f992ef03fa39221a1c1ab074e0d0c1d44b0999461b9c295803b20462c242c98c3c9613164c61f8bb3161245ee1979173847e47c2811d023194542c685886ac9947328c6c184fe8d6f132424c434386861ada651c1ab25ba4bca116d295045a1d4c37387350a56193401d90230b32494c2c98e6b1c5227f4651911b03fa08fc1e3917b20a9408e1a38fb5a38e06ac95383a7224e0d142db91730569358e811917b069508b61168d83170716645c1422d9f6a08b40d584fe8feb1d4c3d384c71ac508b611687f4a0ff16d4239858c8feb3ed48e383a7068a4bcc3fa82b52556086c83f8135039202d400b840d09061262979c3a7068a0ad437191c7224e16dc8b9c21b016640627dac7530dce1cd4326803b066e409442492f30b32164c31081ab03464bec97b92f50b2616647da917307f6307c92887f3105e484297dc93d1e453ed638086e71f694bd62c98ca29f6b4bd47da92f9897e16fa97bc7530e494bd626086bd09053c8e26b8f22a2e712640e39172a5e71e9c17b8808a5e30cdc1c88809250a08ac1aa52ef9782416c58652958ada49826c1c39524511ade3d382f705750ad60e581cd008e04d2116d2611b0648a201dd2f1056a06ac35b92ef0076238494a822ca5e34bbc35b8599056a00ec94a88e9035608b2977c2b525bb06ac31044258de210927d5c0b50b890ad615a90990ea600ec96e92ef0b2624f47d552ef856a42643a9803b25ba25047d552e58ac2319296ec5950b320ad484c8753007625bc7d5528590124a1415d52bd8cae167c7da5285818e0bdc391509b898e16fa391c7570e4616fc3a74d2b854a20221fbc4f71f310ad615a871700760fdc20586511a56426415a871700760cdc822875e99f313dc21483f892eb0cdc475c39322dd0ad635b88eb056a2e4488f8cf8856b23ac1fb86b70816487432882b5007625d47d548eb87ee1adc2c9921d0ca2102c9428601010a17a42f392dd11d53b961c7916e9a57137424b8ee521350ad694286010c1202142f38d2b056a4af42d08422a23f0cdc88f509b866e212413382b50c964b94939909b0c05447e1ca911ea137069c84d52ed84ba1812963c4f70dc945f632d8eb29faf071c1ad43f787ee00ec8be92c707ee00ec2ca8fd718dd4b1e2cc83f7007645f66b58faa9faf00047d5c3370ca20e9c0d3826710920ad4300860308123f5a1fbc6b7243a194494a878707ee102496e92c71f56487432892950f0e0fdc20492dd0d6e16645738b8316d62e145c48b7b11c22d7c267865b0602168c8c4917d0d554b7632892dd10114af6129833710924af44044267825a099c1ad46b7868e1ada96dc45f053d0e762b6839d0e594a9e0d58df0a4a327f48ae911b99520c0458e404b8096073a847c59f0a751ade01d86b70356383494a908e908332a458e8c1f0cb621027f9c65b1e05212e1c4872a8d6f1adc90e8ff3010a212a656c5930b3232b21fbd21d0ca20fda425c593243a19442cc893d056a212a82bc3010d511ade35b92a70075360e0c8911a8a571d4c19e905722f23fb43d3838b0c6614ac7cc46b780763eac35b49738cb2343a35bc03b0ca238f435b8d8312e63834847c59f084608b63289285081610443c3822c92e716544b9921d12de08b26c1c03b0ca238f435b8941128a2c7c6108cb9196a0c046c18e0d0b3e0e9c19e925117a9360e90e822c8d6f00ec7d586b70b2a02140d5921d12de0ad4328884b8c02180c204908e8d6f00ec3288e3d03562c7c6598c21196a32e435b83010cb64b6c4258fc51e0639ac19e8d8322f94b6e4a081ab243a19440d380850d56132424b840925b545f6426884b10763f1439d86c522f9360e3288cb9128206ac650921d034e) (ReplayFast.packedGroup 6 0x1f3489b438b82924a940d582cb0ff208b46598cb7163e324c6508bd50bba46fc27687cd07162df2165c59905951f7e379912c8597052495281ab0f9a1f7c16547f98e1a4abc1c1862c8f9b052495281a303561bfe19b837f90124a14115900085974a9411687ca82930dfc0a4822d0f9a0b2c37f87f910822d1c66e8bfb047e150c7d04841a37e177440d823f165e2bf42a184e92259206e86f85070a1238ca37fc37f029208b43e686ff244206ac89b46ff845a0dfc0a487cd171a13a416585430de22e6c2ee8aeb16ae3efc4308b3d0dfe2162165c22d1a262d2c6708b9f047e0b2c3fc8bfe8f9b32cc65b8b1f16fa1f3464947f98e1a4abc1c3862c8dff0cb486441498b3205222dfc6870b7d0b1e3aa90e10dae43220a4c22d06fe052416386ff0fbf164c27f92811c5232443e6c23f0bba1bc47e846ff86fe06ac86486e30b1e11dc7da8c711c1d0b1e64e8b29199a2e1c2ee823f0f9648841638bdf05f60c0419786ff20aa33443ef87d90eaa20dc36784e709da32ac2c7864d08da41a23e5c1ab25c50b1e9108bdf20aa1f7c1d487cd054a0b1a0a4cc2b183a2d7c5838c2702921bc411f87418e3216be7e791d286ff0cdc475822d25ba0dfc2d787410ae64abc43d87bf0b2a335c5f7852b14391efe2ae8543141d1d062d792dd0e4b08b48ac45af86fe0cdc4758c93045a15cc95789ff10f62f54053852b82823aba1bfc599066e23ac96e8337045a4abc31088090406494c8e7837f259615cc97186f30ac63f540fe928110d217743ba8fd104720d6c08781c302ee0d94760437fa5c64b2c8e7856303fa46621a6c75521c10d0e94c80c885970cbc2ee84e9174d08b61a6822d007632bc165834d045a00ec72142cb845a00ec1a691611a0a0d0c1658bf71a0606ac95286211a122e5c37c865b065e0dfc8d287bf0b3e288439d811925410dfe0d58740868708b401d834d068633c42ca8cae869b14ac165822d069a0dfc5cd8b4717f60cbc11f8dfd106a342a295c22d069a49f41a1c7f906850dfe1a6822d19660d3496e8cf4869b0d342d7822d22c20dfc3e582cb0a56343439286f78dee33da392c7bf0eb617743928b4d047e30fc2ca8e6b0cb61be419791ef069220f43ec86290afe1b3a392c725172228746378ca1047e046440d47cb8b5e08b4686822d22c216bc3e58cb522c2165467b47cb8a560dfc1a685af045a210438287cb194e0c0461f859524da2df2420c70518760c0442087cb871218b619e924f0f0114ae1bf822d0b5e1b9c2958d0d0c5a16545be917b17a918b65c8917b17dd0dfe1a685af045a0cdc5bd88491b0634348b0862d06fe1bde2ca8cb486ff18b419b86e70f96499c1bf835506ae08e461f859511e613dc7e086f719611f2e61f85950cb630845ea830115a918b619b91610dce30ec4b78cfb19ee0c0432d862d06fe0d541ab823911e613dc7e08cf30def3e3c94d462d99f62fbc6bb90a0871708fc197925e869b16bc1c58b8f05961774116916117e2213c1a6862d0f962baa316c22d07160b2c5f8862d17ca2e34197823f1bfa20d466d462d845a16bc1c582cb22c22fc42ee8b8f109e0d3437b85ab19c608fc316873b10ee20bc8e9462d906a18b2671c22d0bba16bc1c582cb171e2fc4427834d169b16545be434d97222cec66b8bef047e1bdc1978ca10bba13a4367882d0fb2468c286834c8f972cbc57e87cb1691213e67d884f16992fc65f8838a987f433c65c484f9802338c61f8ba090832e445f78d771ef11f2e37b84ed0b562102246ccd719ee1f2c67d438b891a16bc116838b0bba213a68bcc931a2e32e2246c38b0919343659d8ba58b2a2c7a246c22d0b5e2e9481291611a1a21ec40482a5091a35dc2ca90389aef2fbc1d98cfa891b123466b8bef143a05041ca8e8a891b16546498cb90b56123268bc5ab1089343661d8ca78b2a308261fc23f065e13b45d3c6ff212e41525d2c22d0bba16bc373852b1b06213e4278b3d1747165459d4b3da26e165411f8cd717de415437f903e909f32845be8c9317aa213c27686ff065e425a4b9c09d03a1213e58f905b17a916be0d58343234a167c2d785b308461fe43ad8ba28ff346942cf842303560e9c1a283370b5e12bc2d990c3239a40640598df103560e9c8e6879d835611dc63891888e834a9461f462d9a1a25cc68b448d996a32e432d8740868706ac1a18c3e845b00ec3ce822d078b166465e422d8f3a00ec584803b0dce0f143ad879d0ff22dec165822d0356469427a83a70e6a167c2c7832d08da458424681cf021e0ea4152862d069616646bb87de8c5b18b45d3479d8ff20f141658b3d174a329c94085930b321d6c3ce9161109e32a432d8e730e4a1582733c32f19ff04641a5479d963a1e745e94ca7967a0f143fc8b7b09fd2e961168cad167b0f145d287f980761fe459e8b088ff32cf494083c5194e33fc59e85930b3238a47339161047e105c3fc8877105e20d48ba8ca499ff329c1e282cb045a2cf42c98b4117ea08fc1978dfd106a33fa3cec23f0f3939262cc8cce994f329c59e84fe994f0f145f8c75b066e0e44310835703860f52420c32f10812e963ad81ab234a167c2d785b308462e8e80883a9215a2d661cd83d28c5b2e8c5ac8ba50c5a414c84e4b7b8e0a0e448f2487b82c2057442ac345074d21068e1909c906b0e6c8f947f9a13a))) (q (q (ReplayFast.packedGroup 6 0x874371882d058e177419e896d0b8e164c596496d8b2625b456a8b4c97a70b2c371821d105a2fba10ecbd3058e0b2c19e808b183e32b42c9821c983f2f4c5f8c2cb17df0cdc27f4bd385962e9e19b87ca905b06ac95288aa8af7454c2fd448d8e1e1b94172c5ed05c90b2e165848d0af520561998bfc891b0b2c246808b058e432461f86ed102a165437f481585961234163808b219246ac61f4749a43e2c7a37fcca1167608fc40d448d859612342bdccb3219233d2246c48d05962df48649136891b0b1c5d382cb25662124246857b1dca1d24864838d06aa08e48e9882d102a4a6c37f855d0b2a28723e8cb1f0aba26f22bdc48d058e2e9c16592b310921f442bd835522de08e43a491d3105a205494d85950dff1bac4a08cb10dfe21022bdc2c7174e0b2c2bd87d08ff308e47e8457b8af617743768ba506f6329c8468fd110c2217c43585951cd620ec7e287fb076621141e0857d057e18ba3e8c48d058e0b2c3fc8163074e06ac3e847f9a19232842ae8a1c8e931efc649855113fd123624682c70e922e9a246c2c7174e1bb42468bd306a9123624682c7174e432416586ed0e3a21ac3fd885f1f8a218441d85dd174a0dec65385951cd60ecc42283c10afa18bc15f8740891b12341638ba721921bb41658849194225bc38e886110be20bc41d8fc524264a6c6378cf3085e1fe461d87371aee1cf41d2865717c7080c30e448d974e0b1c86486ed059612345e9c2390e811236376873706aa1c7442f8fc5091a0dec65385951a2e39aa246c6ed0e3a21ac3fd885f1f8a21844178737194230ec9098c6f06f635dc246873d078213748dc4ba7974e15ec165808b187d2e9e165808b219233ea165c59305952e8e75b929e971f1f3c5934b018f9e2c02439c6ed10e50dfe1bf85fa96f70b8406e904c969b08fc84491ce96870e043634b3d8b323292596cb1d15f62cb427487de896b193426e84b48d8f1d748de42cb858e1b1c37682cb2192464411f911125012b562a485551921171e2a4855516350b2e16590c909fd08768c8823f0b3208747358c1f0b8e408a4f9c3011f7a17541e349718e1a18b2165c599059525b637886f317c52106125825b00551fe61bd84a106aa23cc1ab44a18e2209fc2f6842b0c3d0b2e86492810596432416386c70942158c3a444a189423b944fe89d50b4640041c68239074e0d5c8e981c3105a44bc7e2909d140d1d2637687488e4b0e9c0e183568597432494090c9058e1b1c37687250ffa164c4fe85630e3a218441d929b194a1c441654725843a158c2c98724843b164c8e7821d183d1d263a0823920011b1e04590c919590b1e116803b029208b404582c70e921b1c68c8d1316962e7c3fc823f067a453c5ff47f9845a0b1c86491588f9f0e6489747cb8356022c37183451156449c2c791cd0b66406405f80b30f3a37c23a4c22d058e4b748ac44a1866e3b9495984a08dff13dc2f68f9c8d8f1664163454f89ee4602247c37b1fed0b1e116808b196e0b1c2478bdf0f964882247cccd19aa4b8c2ee81ab074e0ea437186d7054a449c2cf848f06663342250d17906f2080c316871325a1123e32d909d20a618aa199c75d21c10b1e1168cb725c608b40458cd5196e0b1c5c38c2b199a177459481ab066648845ef4333847e416c19786f920461f64367859f09ce449a163d2dd25c5022e01d808b091e32bc2a7808b0076123c6578e430666022c247803b195e12845cb8c41168606ac257922119b246fc5fb832f207a0c041638d048a9f4a940d58e42894300ec96e8e42891f022c01d848f254a06ac584448f8666022c01d859918462c8458481ab095e488464a8bd70de215243108b7f058e0cbc81e8301197d0cce045822d0076052668385991981022e0a484af0116123c2a783330dfe429c5d184a119e90cce2a78149095e022c5d183330a9e123c0a484af19ea44dc11f881b0d6f1b1c8f844a18b2a44dc5f7823f0de6206a199c54f011605242578ba30a9e123c0a484af01161d2467a8809054a0cdc3758595069a33dc35b82391fee1f441bd86b704760904180859512da25c42ee8bef0de61f3c38d925d075e0ec4430886b0a0e0ffc281883b10b21fec34c900b221a0ccc25090608fa323ac50e47cf860216545f786f30ee11d262578c568a9f123c0a4808b19662c7c2ee854f0dfe2df4853823f116a2f5237fd2a5034612bc37f454f811632cc2ee8b1f091e30842a78b7d047e223c5ea9179054a1adc65a87e70e9232c235bc7cf1f71153e0458c21163e123c0a4870b0dd60cdc3108809054a0d3465a83010a9e0b2c5ea454f996617743798fd124ba1c6c11c83fb10c2219c1ad883b0ee6071c31786b70a9d123e0a484af011608b48ac8cb6871713ac3ef408b8b32022a1bfc827091d022e0a484af0716022c714859309fe4a0411f888f17a64b844fe856313e63a3a045c149095e0cdc04592a503460dfa2d7cf531945022e375838b029212bc38585931c520d3404582cb17a5022e60f911b066e1bcc38d886b10c61fec045812924a10b762d7871e84eb0b7413a47cd81ba1a94171c2e30fa11c9647589fc87170524257822d25c50b2e1bd862c82930e2c0a492a503560b2c392859519ad1c960a487f905964a940d5838b0e4a150c27487cd1082213e2ca8bee90831f7c2ee8cf48f9b0e2c0a492a50356) (ReplayFast.packedGroup 6 0xdca1e2c64b082216f200cc64b236e00ec2f286010822102400c83c508f606ac3d08ba521821b6c27e856f1a150f1601d864b0bca18042088409003246dc1e2840908224ad2219c71104fe10ca743c27b046d39ce388861e989301cc0794bcd979a31222f4c5e904a2180a437c1d1039a03fc4374e57809e04d2723c1a90242073a719ccd1039938ae27b83f8973f1c4c963441b88362e7a5f8cbf10a8615646074e298e1e395a6a1c0891a85386e0d38125039d377626c8ddc9c1f154c6f74dfda18216346f8c4b90b892fbe30e8bef1fe137be27a907482b707a40ad4de79e7a386c1628ef29b9b0cdc1ab4d9383d204140ac4d85866e3b926a1c3e900551fb66a18e471b0a05ac71d46758cea1fbc3f64d439a86364c0b88e789a8705940b38da6979b350c2af8bcc9b8304a40cc4d99a38a465a6bbc69d0b1d130e2618434907f3ba46fd8f551d5e20fc7974d6f8df244fa68bc53d0a7212421bac7fd066a0dd41b64d0ba38a00aa0d2c1a50b152f365df8bc30aaa2f32684c7110aa61b92615cd99185532b61f38b1693e327c49584c3f995a30fa084c37302121b92683c7131cad340e30186e10bce17a41ad8cfb824a00aa650cb0f0aaa2c2a58bc339067600aa2a9c33f194114a658b8b4b0aa62ca2291c5290a461b9265bc0b3016a1a82650c3410055239e47389ef0ac6316a473c55d0aaa27d22adc55b11ce4b9465b4c39994230e267bc71309f20d043724c8f8b3e329a506cc8f141a43da67ac713208533c6050849a99db05541b64ce382520d72624cfcb17bd306e6718c1b1856154c6244ce39b9a15642aa8c12991f323c66a85531a3128362ac8555190921e65068a1d0b56283a3f2c7e510f1336e08081030dc9335e05a80c5043533461058efc908f37ec4238e34998317943248d6e9957025c0e64b9f8dde33b25c3cb870b322e7a653ceb72485329604b831f05ad30e661c8c2a994332842a18ca10aba277a35bc5dd047e1adc7e84ca1983a15444ee4c39987215144f54c918dda31aa5a0c595168131c61d98fc898d7141c92e49b598d615642ae89b498d72c2c2b289b698af315c2ac855d13ed315e6308565140920b6010882c9373315c2a1855d1371315e58d8551136d307e60f85590a8631aa60fcc610a9a32625f8cc0d0a9a30725f7c70f0c352f4e2148468977744544044b3796522cdc2a289c2974f2eec4f3814118692e3e1528b8e974b06ac2c74b8f88da18ba59fc23905312cb61f384368c5317743144b018542010c14d4979871a44ba4b6c1411d2125462ca8ae8929f165459f48e38b2a2e4a45ac84106a922ae1d983c0909f196c8ce902c905b004409a8792903719646f74815905e3a1a3e5c3b30f951f467158efe8f97196c18092468dff0ecc7db8f02878b4b7c2ca8d6a8717068c1d343338d121d2a163c1c5093508b695183a480770ccc10e803b058e25dc4bc822d1a0e32bc66c855d0b2a288467881ab09ea163c3ce90c88667087401d82c712ee25e41168d07011632bc68485950dda33c40d583330dc60cb419b858f172e1e744718a2086670874163803b195e16548648cf0858f087401d83c5043a00ec163838b0666158c2cc86e3161225244a38b2d14010cce3e5859907161b5c37f82c7043a00ec0458b091986469437683330b3e1c7465f885f1f8a4a7a3e5c38b0dc61bfc10e803b105a2c223a4c3fb08cd1bfe10e803b07162e9c584438b843a00ec8648b088597152464a421d843a0b2c19b838b173608b4689803b011649921c5c7cb058e022c10e838b187e1bb43a486ff047e2e923a4c6ed0bba206c3a4438b8f960e2c163821d05960cf419687d1047e20545ea85070a1225b240ac5dd11691f4616586e30356163c04588ab239a1b741c5853d224e4714163821d0f3a1f423e5c21d05960cdc5be9137043a0b2c19b82c707162df42ae89cb067a2d5c379808b1742177437181ab0f96449c2c7820d0b3e11b43e792090cb62e721c5c2c7043a0b2c19e894f102a17741c5823f1f42213c5ea438b963e2bf41c58b3a902b253c163808b043a0b2c19e83370dae1b8c0d587cb224e163c2cf846d12a208fc7d08c011bce20524a8cafd0de62f4a4a7c21d05960cdc5be9137058e0874165833701162e8436b86e30f96449c2cf8de706662e7210ec21d05961b8c1638b010ac615545028951129e4a04596c1ab0f3a163a580c2cb067a0b1c10e808b18162c042cc8bdb21c62c92580c2cb066e08745c1496d847e404c8d1421d960225b410e82c705960cf40458b2d0ac615545f78b2b136e2c7457b820d0b462e3c75b909c97df41c46564b4d847e49ea596cb0112da0b1c165833d165a287a57dcafb0b2a2bda596c23f1f42473a580cbf112db06ac16586e30b1e11b44b691a50b66167c8e684af043a0b1c19e83450dba2cb4580853d0abe158c2aa91c50f3a05644f78a0b0a6e483c8784b0183561b8c2c7846d067a0cb45a6820d0396043c5f78dc11606379c5804bef83561b8c2c7833d047e3e842cc88f90f392d365f7859915ee26dc5a68fd497df08fc2cc8fa117c21bb45e9cb4d0e392cb64b691cd095e06ac16586e30b1e469416383370dba2cb429e85630aaa47143ce89c8965b0b2c19b82c712da12bc8d2859f0dae2cb410e4b4d90c220ec948910c965b16645c483331bce2e124b6cbd30596)) (q (ReplayFast.packedGroup 6 0x22c2cc895892df046449c451d89d214724adc657011d2506307808e924b017c1b28e92922f259c809895500be006c00788af026a15cc0a081191c7522060458881018202f42e289672026255400d800f115e04d42b981191cd923a600088e8920722c42d3889a91d3247c2d38936918b01741938061053a003c00e914320c2192c13448a180c201744624881932a169c4b3466391fa169c48643e581160e762cc8954869f166447041138b32022e031805f073a260c089895b069e25ec045898107ca23a433187130e16240c4c3832f0cc242340008ca710c224942cf87db0eda228467f894087cb0f9436e83e50dc60e744c1808b13020d3c4bd86ef0e36217c7e2811312b6018c02f888112810f961f28917073a260c1a7897b0dde1c6c430882f208a40044bb860d847245d21f2c39d1306022c4c0834f12f61bbc38d885f1f8a044c4ad860d120617344c3894107ca2366385806300be13d446c4663873a260c0458981069e25ec377871b10be3f14089895b00c6017c4a08663110314ec2cf8e71130e16c41f246638226256c27a83e48c1b1c4c306408b8226256c04589030e26183404589030cc6018402e88810702231619382a091032504089895b017a02bc00d800f1f4e15a410d81350b2a25bc2ce8d7b1189198e089895b0e26018c02f853709ea25041f2c59512dd022e031805d000224941f28663000224941ce8983069e25ec377811312b6018402e853d0ad222844a0808b053a08e44408917071a23a408c832f241523662d8853a910308e41af834f12f60e744c183bd1f7e0e84440886081170004492811312b615a4450853d073a260c1a7897b0dde0bec193831d122e3efc78e886b03e21fec46288ab130e1c2c3aa874b0cfa022a331c39d13060d3c4bd86ef00c2017414f82390cc614f438e908910c223a4440c82f04ba45d44bb46638002249428bc06300ba0f9626e8468869f044c4ad870f073a260c031806100be017430e8e55245a195c2ec8d2924fe25dc2cf853d205626041bf871f0472219c14e877323ed044e1ce898300c6018402e86f102260d3c4bd83e511d2187432b866312060504450839305420bec28b89810fcb1aa43bbd19b0e35145e030805d069e25ec1f288e90226198c481814111420e4c1508683064e261c28b83b3122d198e388860d86f648ea1f2c34f12f60f94739890287cb0d3c4bd81130a22030405e806300c20cbc30e86570c1a261c2e2851706ca0f92306c061069e25ec031839d13061c2430f85d9207a1ddc3ef451780c20d3c4bd80630c3a195c0898511073a260c06080bd130e171482485150a2e3df21f2c1130c1a0f9448b8f030fca3d2a306c06300c23c3428d8f12869f0e744c1834f12061834474832f0002249433189770eee00d44bf87978bca191495f4663873a260c378834f12061834474871b10d61fec4338773065e044c440806100ba41f411c823f053e0a7446c83e505f60c7448b83c713021dc41d783650d5236fc33187968c1b044c1a78903028222841ce898300c6018402e8393053e08e412e8f151eca25dc28b860d06fd1dde2748940869f1ddc913839d13060e1c450838106f623a42a88001124a02bc05e821b0226018402e85a5069e08e414e831d11b236d411f89768eef489c1ce8983070e22841c0891706f623a42a880af017a086c30581130de2030405f806100ba26042d2834f04720a7436682fb130e1a7c78e866102d6380a2d2c16702ca36aa1f2c11307320e0445081411205044e850853d0eee0e744c186f100be1c6442f881f21be2504274846f0226169474a41139eb200044a0839d130614f438c885f1102017c0298e95072606440c6822711d239f471f87df01a600bc08983e52139437e1ce90a1219f14442b950a781ae036c0bc50a1873a260c288807d1d07017c757477780c2017c7408e83073a260c3788511070e0e4c48188e9065e0dac3bb886b00fa1c72741c05f00c20e744c18511114215442b98e82a13b461c035439d873a205c481439d873a108c2cf806300022494746895b0a3614540a088a1073e15b47b04e8d8ace465a1cec4230b3e018c02f909d1142205c9198903130e3a347d3856d0eda0e744ad89170a260ecc74c4e8da13a22841cf806300be3a3284ed09d11d20e5402f8e94a13b0d1c47481630036003c4a081350232425e02f8e3ea0eb1d548805069994608e415282d4a0c3193c3ae83210d7536d6031805d1b6939ce031806100be1c4473986e106ed414e17d83d2a087018c030861ca07f192488e503d80c6017c29e927f00f940e61fd84c908c940ae03180610c3a1a0c32b808f130d404e288807d12aa14fc4c143338eaa0cca805c0a121f92a968dd8aa49b6f19546db4fd58ca635e2432c647240917a632985e88277015c09d4677810219da3f7c16723b1001e3078865000d0c7e18f831101911e5602080788cf31e543f786789f9703bc8424fc184aa3fda7dbc6550e693ed6891871a94ff29fc2ce8bda8d0f1a1c8924f8f87a603b617980ec9ef3178c8ee4f5380ee05542b481989e7b39646e881671d213bfe2d190268033192c00c80a104b23c6a77ec08301121272779c8831bf521e643c8c3e9d1f055c29b84c30a69342e388827f02ae0dca683c371050e0dda2dec5531a0d02de0428089016e430c8f4414d829a) (q (ReplayFast.packedGroup 6 0x2b2c5648a650bca201c1a48601065a0cbc6a18a792442042c43646c98cb64464565419f951a2b3c37688e510be3f14433877310c220ec4498acd11e2293c5a68a65071a067c92186a90b3e0bec1e888c9011620246e68ff70c420a94026824b01fe078c651802b03662b2c27d8581890216220cfcacf0dda224c5668a4f169a29941c688e510c2208441786570cb619845658ac90bd6441431d8dcd1fee0ae402682390bf61b240cf838d1eb5067e23688c901161ce4310819f01fe16040158481158123c65468893159a2b3c472885f1f8a219c3b98861105e0c64478891101be2b2a492c27f0535244e42f8fc510ce1dcc3539243106e1aa2488c65b104d23c615e86ed118e230c11c85fb23a6176456582b3207e45e432b8a790d4e490c39e86a903c20ed441b4893864e1d7456786ed11ca218441d86c30d76195c4498a4f169a29941c683d291270c9c3ae889307a603bc1cc821503c60ea415282b319462b2a022cacd0eba0c9c022823904ba2994489834891cb23c4527891111ca0e6c8f286dd0db240043018a65158e08fc77c4919847e1a867fb8a6488bb0e6c396846105450116193875d22c61b0c35d86030c1212ec2f286a1196e0be414d829d0732011422e80789223244456688ef11c9244e19783d3070229e2477c32711dd24464888ac9047219848468acf07361d6c4898ac7122f45d4417884d23f1244e3ad908a922320d447248f186322394477c39b0eb60f4a472d08d159d0e0e1c1820d07a123761bc9034918b0de4875483781ba129482648278bba209c41b90690bf5224e190875d07ad22060288d42906316c487f473f80be4ae4082802a8d2f310428cc599184510861d386d70752021c39a86470caa40621f1c2b7055600ea1c2c1e3010a03bc836434f810e0bd4064427989520f8c21042278c6a34ca0fdc5e50c75051633e86ba80d34964001814524c20004045813f0116089c03481fb028248d2136cf1106ca3d5a113c5490a9622ba0fdc00300d20d7c02f81451d220e843ab893d0e9a018c02e814508d21324034805f03f6022c00d800f0b3e04d448b92350fda3f0c0f6924110d107ee0a2806906be000c49e808b00be22342a581411d22498447783a11f86217c40f91d70b3e403c27488e0828b000c46e857280d3022c05e80af028a167c21181fb043615cc91a805f00ba006c007854b00d107ee045922f03bb0e049134145800648dc0a280031e9e15ca004c21b03fa00220a2c93d23ae022c2a580bd015e017c02e801b001e086c034c1350fd90026031805f1cf2146c76f400381160d3c92c8145001214f406080bd0b8a022c0ee800303f6089c0b1818d03220e1c33180691219089e0048185028907ee29e808b018202f42e281fb07020e1c80282271ce6263a113c0010de2018c030805d0b4e023c32b904312321a5c45441fb8cc62434483808f0cae410a034c95b0002018402f805d0b4e023c0fd8e851d8636f40348e5083f7018c02f860f13063b847518e6300d3034c418802f00d1000e004814524b2077429e808b0956217c7e2832f12ee49bc00183991221000e004853d028a022c92c85a7011e195c1af84ab10be3f140008717018202f42e2806300be01741d08003208622a473888c51159000e255885f1f8a1cfc1da85a7011e21a441487750fc61bc40a0836b1b2a3a8c4a084b10006429c0fd85d683bb14f404584ab10be3f1406080bd0b8a089c0ee8976844f14f404580c1017a17144bb806300c2017c2d3808f1ec63c4c32b894106da187448341dd80c2169c492873e833317ac81f41858e2e15ca0a2c009011605144b38423030a23a400d800f0ada04d20c2c14512ce108c04580090332061444d4199828a23944b7814512ce23944b5893d011606640ee91e5011605144b588e5127a259c0cc839b03bb23f419789131b7e358a0ccc389017a018400d929311250516045814511de23c42d38422828b022c0cc814502c622020ccc97b084505160a2808b073a00240458423030b15b4474414584da022a004c0c1017a171449e808b00be01740c28009033205140ee822704db22bc4818422844f152c79e41dd80be01740cc896711361ca43ad8892828b017c02e8199028a226c2b18f3c828b017c02e81990a923cf44818f6c8013061406080bd0b8a022c031806100be25dc00486ed04da40b442f8fc524b2169c39f8f191f463cb47568fe91af60ba428c894101ea07740b38145044e09e2136c07d0013022c4bb826d0012169c29f842312a90026136808b12ce24e42ab839f001109b64bb818500be017473688e512ce24e41cf889b023238ec3f680bd015e018444d821b02320e1472e826d1c9d39b604585a708460e720c2c977018202f42e2808b00c2017c00d800f026a058c92c85a71e32108c8098f2d1d5a3db40c28ee701a6074c73d85a710e60e72492c9251e2538fe2c9808a9c0705ac7734e018dba43226f6c9110115374e4868709120d09c61388612927b022c2cc808b0b361b7445e8593219224f2488c599122136fe48983b311f936a67498eb11ba51a5e439808f05da07f47618ee11b523c7425889410d2d001e258821f000d36d63ae915e9b57000448f4d7b80c2017c79683651d5933fe2cc89878b3622f24c1c06300ba37b43078e009303046c80f497f83660e9a4bdc5a712ef) (ReplayFast.packedGroup 6 0x157450843778e220dda219c6490bd618ea119cf151d2a0d947ad421d8bc219648cf41e9871a1b1a066c1e703c63fd2052c7f51e9e1e9c3ab8f8f0199025e04b8a250d161cdc305843314421f9c513821d169628a405281991379029644f88a31582272c1bd838d13ae278437983010e36219c43587730ff60c2c7de86a90782075406d84a7075e19e204bc43314421f9c5138b4b1452087411987090c4a177450e875713c2025c1bd89d70de61c6c92e8fd110ce0fec11c877303d226f41808fbd0d520cdc264865706b61d4401d84970c4203fc05241e9886628842ee8b4b1452087404b837b13ae1bcc38d886124ba20ec1fd8809054a18bc236900b1519025e4e58433144208745a58a29143a1d5c46182390d6e26f41d0827f04661c24452808b067a48848bc8377054a0aac0ad8a370e3e025c76c8657159e16ba04bc1e90b7216c40648e9d0636025c16d4a37a4420cf413f870906ee07a40ad9179054a10cc51085dd10c2219c417883b152617e43178ed907f611b42d8900b1d3928762198a21169628a410e8a1d07020e3451b89ca943b2d2c10e82330e122d6413f87350dae27fc9108fed06ee056c2ca85b114392d668e483a096971d4c37382330e692a4e3b987e7144e08cc2198a210cae1a2c3548a250e670bec413421d8e6608cc38488a50116087451285eb0d1618ec8828b4b13961bac54989d7066a1b941fa86eb21d640d4026822b19b600aa549cb4b139608cc10e8a250d1617ac31d87e7144e2a4c37982a50e3621843e482b31fee26f411c8fb896970874512868b0bd608cc31d843314422b0415989bc965309fc30dc68b0bd6186a10ec21d1652272a10ec21d1f8226f2594c4331442351c51bc5dd13ae28dc379832f10be4974367850313fd186e384861a959f141c4ff4a9393c21d5c8e4421d8c4a0af42198a21043a2a364d2859d13fd08ce549853d04662b3c4e58b2914522a3459bc2391fed2ca61199228959f08cc29e8655137a10cc510823f151a1cce9148a28846714f432a89bd0c8e28942198a21159e272c8b986550c8e1ccc398843314421c24196832f13ae08747f6922122f208b43d8823305752b3e567839514512b3e32a89bd0e621f9c51387090e3e219c3b9838d13c20c045674a938caa26f439887e7144e10cc510870924c228a45498ac113960dec1c689d713c21bcc180871b10ce1dcc567c6a90cae1d2a549c433144249845148655137a2a4c4e58ac1847e230a549c709152609fc19a836e9527498451484331442191c51285dd13ae1bcc3fc8ff6951b10cc510864705ba289253cc5eb0c0310bc3458fe08867178c328860113fe373c11c84110812394c04588a50dd21c248db825d139610cc51492611cbe15c2219c8a501164b647d0859513ae28747078432946f3c044eb49ed81ce08522dec5bd005503b626380ec8f4311ec3d045bb8e1616ec3a649c385360a7403b83a0937307ac1d3411f8e26055429b40f581ea074c08f4983a42615648f046098ca218224bdc67b220925be04382f71f9515166758a370a8a33223d2c47707f112de25887a4887312dc21c47778eee1ab24adcdf502ea05ac7484941928205d40b58e889283362c0b68dc6923311b42c447c184420afc3e0484b8e0e212a0adc10502b512f602081348877057c0ae80b1002601e21f7c4bd07de10ea48bc917189627b40f98a92922f245c56881f11455245e0fe81f7136107ee32281fa9227015c02c836a8e7700fc14c45a98cca16a439d417f82fe244607e815c91e3046472248ef901242b41e948e582aa066a461c8c30af71b142bd48c39b0e1c6a3e7c20d0f9d0146028826891271c148ae4821962e00ac0918356902b17b4218861e8ef3364c29d473d8dde19a439d45358dc61b7429a46a18d4226f42aa89b68d932ca45a5855713851a862b1855d163d185e4dc8b368c1b191c70a44a58cb620548e943b78cc2245a022ca8d008a129435083b7159e23bc566839b15921cc43308b5905f60c6452786510c8e2b1c56586c90ef10ede02286510d422b245468045094a19345668661118e230c563861707023f24306906714f20edc1da89128c2f2b1c38b86168d432a3402284a50d411b26417891923a51a8641a8acf0dda1a841c68a650ca22b1c5a68655149d1a8641a86170ca22b1a30bc7310c2e443c5274617959e1bb45a686a0894b2a3411c8651158e12945648835159e1bb47e885dd0c8e2b2a252c731094a2b343278327149e0f4c306c6f5071a0e6c5328b4d159d12962ed86f50cc245d44178fd1109a2b3c354839b20a51176330917523ea1aa217ec5eb0c35067e7fd867f0c71042e25281e116f5011654688e510c2219c3ed88330ee6011441a839b0eb62b2437a810b158e176c0cf82fd159a19848fc42fd906a2b243ad839b064e36c436186bb23ca09ac22e86570e0a185c54c841d156d067e47288610fb6042c5638835159220bc306410b8736496c8f28a790dba1b64822860320762992022ca8d11ca21843ed8737159e067c5638045151a239442f8fc50dda042c39e924310ce1dcc430883b0fb61b2417e860286070c6406f42fd83c2231c461825904ba293c53290090d4e3acc19784a505fa0c0c88146c98bb21b842f283a525d22b2a085c8e510c21f6c045865722862b34364865b0cc208e4126825d04be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe926e3cdc71b954026328847708121272359c4bb0d654016387853690e7178433486128ea3075c0ea88728b6716dc2c486db0ea106962d981a49ff7179400c840b24e53fd6027804710c9286e64f855d14353fa631f863905ee1a7a7f0c04f08253afe15c82369d033afc740816b1b653cce2cd8a4881db03b48eb4ecb8b6242ba736c6451d951b162d88e6c869308fc41787db069217ea02bc5d90d8a477c31d405580ae01540bc44ab8a9212aa293c52702b535d60b5816d1ae9052e0b5814a859f17947a786511d9621941158049059e3cca2ddc5bb0d0d3f0e205860881db1d5c1ea83d301da1d2a656c06319593f060278f2b0825005600a802502613ece05990d69cc704b409282e4939f013c86a41179cc63ecc08b811b139d3ece501811517013cf632d8ca29e430e3c1aa4279888609e20e5c1cd008e072a402c04d0092073a13cc80504f13bd60818f209d471e441d24e7b872a45b271cc97d04c63e8a70ec0ff0365386607f81e30365385e19d815c904b15a44124e118cfa37ae38587550e951df632392248eb31d643be4ce38726338a6cec64905660b626c6c82f0fb648542fd4261825a09826bfc12d1dcd358633e874a8d6f4884082838106e10c5e3aa83170d6d345e82a90211e0533d633d819899c31a0486c4c9d962e0d6a1bec8c5009a23721acc33506fa04ac1ac4a19866a0df489c4a0983e2486a4ffc42f04fe18720bbc71f02ee1dd44344879866a0df467a47d784aa123a3dfc65505b51e9e3eb862a84c3098477340e781ce045c08c8a6c81cf2abc08a8b84814f029c073855d0ac6324a363c08900c20be46ce46bb8d761e9a160c089097e46ba118c2c11c32384415f8e1683d71cc41e940e7814e33840538557193901ee1b681eb0f7e27fc0b4828d10f21efc0f589ff02d239ec92d83bd01120db403083d103c6039c19e81b306e207141e991790e2205bc363873105ea08c41a7800507de0e1414482db007611f495a80711a2e01ea43cc7bf03d627fc0b481a710f127b6176885c8f7f39ec3df81c303d627b4364925b0ae51efe4f680ff03d6496c0d981e3067a1efc36449ed86da21e40e18ea290f30db475181e313d907ae92d887903d527fe92d8879867a1efe8a2857283d739ec92d816f241a21e47d981738f7e28a4504853f143105be0f592f882d33cf40b48e3902e636320b4c16f02d235fa3dfcd610f7e27fa6b0c5551ac101ee70e8f691dea3d847ab8f6d1ee23cfc03d82c500b60bb40f0883692b7111c2268dea8453018411446c992b61b227dac33b024a45327d3c6590d4d3e8e32986069f270da428a90269f1f40b41d9886b20921fec32b906307813df61fd91569ef3192421982d50cae47da7b1c42b07f11a76893869d17493d662ee87de91e30cbc47888611f851a764dc869c9ea71924159863e9e9f11ec8744f33814602cc072900705752ac6558859d228d3cb6323865500753c663988497093a3bc607280a29ddf078c6e680ff24ed33c632a8cf09b33194c12c8dce858724f46cc42c185823ccc1618ef085830b141608eee9e2704bc34f84c10c7d3c06041809d25693b9e19b835a845308a46f942778a92155460e406b84ee00c40354ee185ee1872765c5e50c0d3ac60788eb09d87191c8824eb185e64212359c6b309c93a8e14683d080d741640354df387da460a6f1c0d700d51afe3aa80c90d0e43b425c86be943b1c343aa874b0cfa18b2223ca1d1bc6111c7c94a1d887e110c6f9455b8ab6239e47392d90aca287274ec9a1134a15544d74e9386aa40d402681309d1715742b18cae9d13193c18e83309b3f028c24d4147828e0a8a364cecf1b3e05bc73a46a18d421b22742c82b141539ee19e91449cdb13d489a49b3936639b45248119148139b608a811715cd26ce4db8997023626ca2ddc7550b75004600882d89ccb06bc31042fd8cf60bf2731c9a915560464534482b9cca20ac5374e5d96ae2bf411f8bf69ca339f49228ec49c9f08e406f47a382ce1e8a722c5c3016e03223cac1e7043503ae07587949c772c2c2ce8a4692bb16542b08c6e928b04a43c9493b9276150c2aa895c927724ec2a489449c1f19447bc4d6d8106021c32791d09193020c04391d0918335b44608599119135b62ce859b1289008e3298d6c80230044011831d04d137d632490da9b8f3b2c0b58e8a9b7b13b42804db18ca21e1c2058efc8d6b19446e740bb8dba1ad205bc0bb016d368e3a990728c830cf442440b9817602e404480870c811e3e0448087010a1e3c2c74d95810e02148a84d8b8ca244ca6c3d06b21de126a6bdc25519c5358e610859b150d34ce8f09210956345045584ceb8b3616645544c3b893e126c1fd846d22b52a2e545859b0b2e30ea664ccb7055e188a65bc02b03624ae2625c0870112434a198c25505a9044619881110695204684a881096f7039c02142998c2608e4135829896b311d431c48db8dd623e4448811911b510b6216853684ef087c13b46cb8de641ec82a43498d960d225a5cda300750d0e18f8342959f158c5be4a93863a214a546c2b322f128de2cd89fe94470c541e94a1d8abe27fa508c04515a122965608b1e91472b04524489f8de63ed23fac5b921d91e9e658856314051aee2aa855d14450676106819c8d6f1a2435d4679870e3d4a317c6d10daa017c03185368b5f) (ReplayFast.packedGroup 6 0x7e03e800101ae007c1cf8934803f01f406b80fb003e035c00088f50326192c1978ded0de6018402e8195053a08e482a8fa10fb214f47e287e3086a24b40a28937076621147c9859f232e247a21acded03260174030829d047241543ec8fa10a7a0004031805f1cea465c93f92570b3e49cc49590230bc2140449b84e70eaa10d20cac07d01ae000447a801f0326018c02f82910f5a06544308fbf0a7a49fc48d419581ae000447a801f03261eb42ec832f0de61f6c42c901f0a0a35aa0c9c00112520cbc37986cb10162b0411c88b911aa04de18e84aa803f000406b88f50de60304057801f001e064c6c8832f026e24a42098ac1101623547a888b8826f064c06b8d91000224c447a8ded00c6018409b892b0bc648ac72a861d0e1239d432b8fc7126d04de379806100ba1b2c11c829d0d360bec79c811d8cb21f9207dc3931b21035e03e839301ae48c4089839f0472255436588e081af0474089923101ae25546f688bd0de6022c0fb8ded00fa006c007839301f604dc17d81950a7a3c7208ec11d0bae0c7407d45d7823a035c089895500fa235c1c9822311c21a0c4a5803b0d36406c4a3411d80fa0e7c08989551c82044c918811d03261bcc470871b1bda218443587db0ff6407c1e3810f1c5d047603e811d01f5146e17d84ab81421efa1e1c18d22ed088e49e806300be000c2b491c50ed9065605e80af00be017410c819483270e4c03e40d7873e01f64818113112e044c6f6906d011625ec06b8987011624e425588610fb6017c02e807d0326043c09488e10006407c36688f880fb07b40c3807d1b9a238203ec08b127212ac43587fb00fa018402e83c705f6489c47c8b3f1f41035e836808b022625ec49c84ab10d61fec434882900fa37b4481806300c2017c02e819b1ec23a446e88f1103da146c2eb80d704460f0a4bdc08b02264b0c031805f0ad21db44bd88d9259d4146094819292b3018402f836506da2242136c26d1d21240e4818ded00be0174833811320ee2564913905111f141de02f805d0d92058c2b988d9259e022a836c90307c9419e0b19066a0d315742a88938a0cf02f4057821aa0a30ecc6e34e75923615642a689389237247c2a1891a9b8315b42b38068920749546f680bd015e018402f805d2452419c449808b0846198c6e08903043607f47408dc706ca39d26e0c89320a202f4057805f00ba15b46e089e6a0cf000411988f4a0c7030405f806300c21c0c87d5059a11e108a829c4c90eed4146449922900054116030805d053d410e32791c88467018402f8232a07f0e7c1ca80689daf018c03085eb0d163b5a81ec77d0dbe44d27f8c5db0bf132ae1078caa9b4b1b8c27e82b90755012e027804a97231bc437988fc900f13642708e448a6f3fc440344358e1610d429b45bb8b7637aa2e3c5c7165e150c58f45ab810a36922d0c5a10b562e4281dc56f19e712447b74cb199e61654658503598ee3cfe2ca8c62973f1c4c29b927f0dc616f2439c6f110e516f65cf85bc82e7029c0b944b180b612c483b4eed8dca13f627e84fb00553b8e7b886a51e7d3b161c783d08c1f3bb4771860f1d8940ae38d886110761f9415f862a8f831bbc32c9067043a1f843f288670f821dcc06e86a6843b1bbc10e4e4f85f6393a813c2b320a104360d884fd02191e36043878c9743032c25b45ab974216ac5c64fc79f7e3f1c78144c389863faa587c5590aaa2c3a810c54d0ab22c6a68cc0e7135a046c4e84cd599aa155c68c4e9781e213920a2c755028914561bd90348a27144c28a8e968153126c0548496a03309647d14e87856217cc7434fef88f63b0a5c9c597172516e62cd8b98886b1c2c1f385b90869239603b856911c93e36564859719e53e2e34591049347164c4d14f6780c2017c728890c9d0b319c2ce8aa09cfb0f0c849908c905720ac7428ab3022a2e225cacb9514dd130e261927e84af092412b802a972b165c5ca4e37a18e2aca70cc59d219937a68b48a609bc337848c28ab29bc316748634ddf9c96169473e4d7b8b3a28da6b1cd63199f16748554ae195c216746674d79861e0c6c72241f383e6311456581f114493586000924a97db330c2ce8ad892f724f48e245b98b724652439c6f30dda2fb237ac6f510e51b6e83286da904b1c3c41246b786821ada0cfc643033d256e2548e368d6703c435948158caa35e23fac7551ac11fbe1c98d7a89831c3c40a42278982089a1a7c061069d106e38b841a8f9b070c70c46458c8a439a3cec70b0fe91e2e321897a82130d04084472581121e72253c4a70f9918fe378845480cb01943f74107866e1c92009c013020d106e376841a8b0b16dc86544498c4a06ea223c6390c7e13143c54147828e0a820b7c58502dd082610483d08313062407544458b0a3fba17bc2f70c6a4452220c95b088e112422284411bc1256e4ad8ddf089e112c6f44ddf9f1611446ef495b92b63e324f3d0f90aed07ce4f381f303fa2a424f3cf6713cd3e6e17d84c90d591b6e7db803a8b071b8c36d91d70b060e9a5cdc38101d905de0a08176874719541d18f9b231111ae37491e2850311ac8548468846f0a0411b4b8397062e6a7cfc70d1d4b488419e8ea4887f10fc7cf4d79881635e23c4c2450f113cc63748f3092db15444b6501385f63c7217cc2f905413e7e2ed861092b7256c7cf500f9f76)) (q (ReplayFast.packedGroup 6 0x2405f81b5000601a41de806300c2017400d800f003e0e341e48381052204d42328467099214f40e88169092612241e5803300a60d94065cd4f1a463554018814a80a70024001801f0792003c034801b071a04d4047805d00c6119405f81d10912124c1e58033036a0ef46a88d39059a349a019c06300c2017c02e80531a9634fc69a8d491a42351404084a901a600bc0b881d520960ba46a0401f80be3a54031808f00ba0474233853d08ca132401980cb003e05a2065c05d00c236cc1b28dca8067018c047805d0006047408c84670a7a119426480090dd601a4030805f02ce04540b4814102ea3a047868f0b1c9a0f3c16880330e6a384c24380cb04f23c3a0bac119011e002408e805d00c6000c23284c908ce14f408a81690dd602fc02f83651b8e05b61e786da82d3000c004832705f6242c34c89088233023c0048003064e01a417d806300ba22bc45681190de6119423384c90a7a1ab48cd8718823301a408c411d823a14f40078069003604d4047800300120c64030805d003a0a7c11c826902d23ec41e7905c82d301a4457888d1f42046208ec11d011d04fe03482331121023e7a6800300120c9c03480c100c6017c02e808f01163a5c2bc816d0d9205a41e788850e6a19cc220813e82db01a42bc8f4d11ce000c0608009064e3a5c047806100be22549348f271d5225647c04119912204560ee8008822715440bb40d187f6181205dc269053d01a60048069071e0192034d2c30012088c1cc800901a202fa001c0030012018402e83990541000e030805d05420f9402e8061053a02ec001853d047200241c0808b0b3223847d088f880070174030829d00d218bc6be800280cb019405f40fb84721f82001c0091ffe0b0c00140bb8012018402e838d054102be32391c8811f00240008d6b07320e041c6819711ea237c4788595123e248446c8579058501f60b581651a3d01ae08a880a80cb002402f805d041a414200fc00906f2489a005c65920ad002600f9237001637b400f807d017a02bc00d808b043607f405d8871011e0194004853d1bda018402e859912961bbc03540bb80ba1694725400b9bda1b3400f80bd015e086c005408f811602ec004808f0ace0e7205fccff011502ee004807d01760e5405f40bb801202ec05fc01f0af102ee03e8d91003e065c000806300be006c0078721102e23d46b581350232165449090970282247c27a905880cb4b0c032808f8012007c03e8069072a15ca032c0650012159c1f2406580ca002429e806300c2187432b80bb0d0602fc72a8d290b3e023c4bb40bf80c2018c30e865712d641247398dbe81770184031853d1bda02fc384861f0bb248b405d8112817f0184031861d0cae030405f90c50e221c3c47e8fc712d502ee29e80fb00c2018c30e865724e21c7c4308867105e1dcc05d40fb800210d448f893711b238fc49040bb80c601742fc90390d4d01ae809829c80cb002438b801f219d00260b680fb003e0004031806100be0174032861d0cae05d476b8709245a187c93f8009017611a40cb8931123e3ce449485510de21d047578f2f1bf61f940a080d500d502ee264800900c6017c030806501f605b40ba87090c3e49fc76b861d0cae02ec000805d06ee12140e4893108ce0fec0c941c980c6017c030861f24fe02ec1bb8b910c3a195c000805d039207e43a4891e890b2e444c881c912c5064e031805f00c2019407d816d02ea1c2430f927f001202ec1bb8b9103f249740c941f980c6017c030861f24fe02ec1bb8b91245a187432b81c924ba257a0e4c4e71b361c72004c06300be018403280fb02da05d4384861f24fe498405d801f00fa00046f680af00ba24d4457888712ce119c23484850392002428987950fda3e0c1bb83a112160d4c0a08e7f1d323a9c7508e79043e0ec41d784a903f2216a289d261003e22bc05e80af00be01747568df90436380a004d261003e22bc6f680bd015e002404541c98a96022a0bac06100c6187400f8ded018202fc057805f00ba431483187110e1e072445789951216259c1d981411d32363c28981751d361e5473b41c9817e018c030861d01824314387801f0392139c834889a89cf007c2a88543112d07263878711003e017c0e488b11ba614ac4b5439f84ba1a6a0e4c06100c6187432b8ded011e3f1c331808a80cb03ec1cf80fb02da262c031805d00fa00042738517131e02fc060869f003e22a46f6806100be0e5440b88ed120e1f741d988cd1f0e3c5c74c8f7b1bb2199c0b5806517423b540e48e268a2f007c454894b0aae022a273d261073f263400f839f115105b6273816c886b0184031861d0cae00046f68fc71ce623d20b6c01f017a02bc045821b0a2e3d340cb8d610ac63ba207dc43509ce03ec21a9261017e182c060869f003e02f4057806300c2086c30740fb886a498405f860b01821a7c02f805d102e05b407d8e8302ea365a0b6c0bf0c16030434f801f1bda22b445888910cc20ecc7c440fb82da05ac07d4435886a175a366c1fd0115175e05e801f015e086c0458ded115e25540fe85571dd1139e49e902e8227044c4a34435803e48dc00f839f9bda02f4057808b0436158c0cac1fd1dd1064e000806300ba24c44c4840b08cd05162a881f102ed0476031805d08cd03ee030805d1bb636ea00fc07d070e007a06bc6ef0239) (ReplayFast.packedGroup 6 0x250476342dda2ee4934255417785ba2e0a07dc2f305f103c65ba87e116e102962be8800809703ec95b804b07360292025c04b01f603c462d901702ed03c602580fb18b603c40bb419f81461262025c0fb0096067c0fc4313802a0d6a0cfc327256e1d5c94c85bb256e1d5c1eb9299033e081c70084930e95067e95b875707ae4a64103849306261c8c3a786d90972067c5a543138eae475c84d874a85df160c6b2858881e31d5c36d8f2d0dd61b5c36883a50716475c3a58687041e4a64078809920823f040e842cd864a145a07dc2cd0a7a4984166831301f6316c248833302ed0b3618980fb0eaa0b343738c5b0db605da166c31318b605dc1898c5d18ca03ec1778b6b0eaa1b6c19986d707160b345df910b1f422c2c191c239026d0c4e18980fb0dce0c8a356c75522bd00060008da48d0f00043c645ab800216aa341c001173d19ce0008eec89fb000427e45bd800216f212bc00104ad199e0008d78888f000422340a580020292076c00101d90e8e00083a28cc70004840462f80023272311c0011c710b0600082c08c1f000477a42e580020b92246c001091918160008e628baf000467045bb800216ea2e7c0011e0116fe0008df28b4f000444045a380023ac22c0c0010d7d0d0e00083428acf00046644561800234222abc001196d154e000897c8a970004722452b8002397a28bc0012169144e000896e89cf0004311431f80020c7a25fc0011f950e160008384895f0004477449580022082249c0010d0d121e0008cd0890b000468144698002350a220c001162d10d6000855288470004392440780023c8a1fbc00110810fd6000918887d7000495c43e58002362a1e5c001080d0f2600090ac873b00048844379800242da1bbc00111e50d9600090b881930004064402b800200aa189c0fb062607e4199c0010c9a1c2c199879d0eaa1b6c25786d710920e2c06484e10132410424d83e90fea120a191c7550db607e2189c00101f61d54248856f0c9a0bbc2ca859903f231bc49386db1c0206ac70485b50b0a1b54199922122760324189803b0416138404c832318910c4e1d08d5a85df03ec326875523910b363aa870d1fda1e642df874a817708e405d40fb859a303462d81770586000462d8c5d123a319407d897516d62b044618b0b0472158479680a1095606ac16c82ef20fe38ca07dcc6318ca316c2ad89ef03fa1c7c430886b105e1fec1858b0b0142045463080611b3a03ec62f4115a422474c1fd823902290ba619b870122c90b3616681f885a307dc18542cd80960b0e3a986e70db508ce2f883f68097012c0fc41dd866e0e4c8b6404b809612bc4ae404b83f207740ba84911e5a16542cc8c6f190606ac378907f009600ec63f80a11a6607341fd92d71ea1012e119913b009613ec209427982ee316a119c64708f64aa480342238472474a0fcc59d0b322a620eec59918d1072632a8ffe83770004050917712a6402c1c281ce832f16646404193854a0bec8fe414f8e1a053a0bbc59b152905d62cc8c7a82df08e46eb416d8eaa410a0b4c6551c29053e0008b9a827f08e4671411d8caa028416c41198ee61ccc354411592a6402c25580f11f21032e00085e508f643a415c80cb09fa104432240cb800211ec2f290e90572032c2088409196d032e000913b035e44d423d8643200e13844038ce1056e18f2060c2b324323d4a05fc345029e043205ed2a7174902ee1c98ff6811f131c861408b909a415a03ec00109fa1604015406983ee27d2032c00110a1018e091805e80c31a2c0cc401b84c2006a02fc00111690176000824b108217c4776405382de18e2019c6470935007e15780a1003a0fac1fa90fc803b000495a401b80021e7c89382af09f90026000812d19f5000e00080a109560c4c1919177039e16ac26c8cf108ea12fc77381ba80030024001875b0846167c9618e8d0036000449e8dc10e51000600184230b3e4b0c746801b000200243ad83550dba1c9a000c00900060e6c00f801d0006018c02f8dab0e0a022c211859f0a7613d40008560803f007400480030eb647ac11c801f1b8200cc6c1896a80670024001875b23d647cc4b088a1223e25941db895e803b000c004801d006637048b840338116000c21185a70466000c9338d831219007e00191710011007600f8511000615c47ef801c803f0024001875b0116019449e87291b824b0200ec003084623a4045401ba07e000a007c5e11035000e00780690036007409a80bf25ba002400780690036007409a838d0066018402f8f5f027e000c047801f00ba1b2422d8ecd01164aec3ab80c1017a170c6d485cf1ece168c11988fe8007000c034801d110a00240b680be8067003c00480690036007409a838d20890076029801d0066007c00480bf0006074424a83ca80a7014c00e801f07f60024001831900d23ec4457888b111a01f448788a680fb007c205808e80a70074004838d11ba3ec409f401d8012000c1e48dcd003e023c205800900060f2418c806100ba003c00e80ba8067000c004831900c20174007801d0dd61ba4134803307920a7a019c00300120c6400f80bf03a2122c37486eb07f601a4030805f00ba3d7c0198053019601f4457888b114e243c44640cb9a6e35441b288da80a7003c375800300120c6400e86e904d202fc0da83bd00c20174065401f811e))) (q (q (ReplayFast.packedGroup 6 0x24365ec859d14f9242e12e8ce292130e8401f82a2920f0ecc4558d8122cd240e5ea859b14e923fe2ce918491b3236429548fd81862eea47cc59d15b523d62748f58820f25e41c681070d0d23ce95b819691e31bcc19791da88472e9421190c891db23b45eb48ef8b3a2a3c2ca92dd187905d695b817491db16645fb42e58b3234120bac3930dd60cdc7fb8dcd0496096c09182e502e906360c3818d07a923a62f388d891c3056c68348df816a0caa46dca1f1a192366204918e8093012402681d0890f121c0e848d79c3237a2344c68920e9235623283ef092d23361bd88bd84ba3fda45dc25f049a00aa45ccdcf236e097c01547b58f6a167c48c48b58206395a458c0ff074d14560048514885b15a4216415182a20db213bc277185e150c61048af83fe0e9a456c7131d1d225e44b8cca9153374472c81711d9d229e27084d90191086605a80c504311f6680a8cda8b5f1f642d78c9491434704611489b9136325c2a88a02913715742a18a12912f167456e48958b6e1d32448c5931679223680a8cf69117198c14e488789c602a2442ca210aaa28022c8c4fd0b2122065cc8599170121c662185991849069627a81a489c702c47d544db89b6138c06442cb859632ba04ac49b0b12025427e48519436150c2a88a0a909b13740ec47338e662e5a420ccb50b362aba414c5990b3a2b32410c59d1709205e40b8b849037206c66f8551144d206e2b18549142d1236246829e902f16645ce48079852166462346839d2600540ab86828fd7101424b47dd95ae167465f47d98aa2150c50043418b3a299a0a6c34102991efe3af86da8f3f1b04418479d8e220cd43cac37b0e9309fc1b74343898e0d0a399c59916fd1c8e20384648d9b0e046a345178e1a145c7cf448d894209fc3888071086a0dba1acc25b06b107d66758ac70b3a32ba0e9cceb0b3a2b1a0cbc38d1b9a0cdc800824b04b61bac3078175091a1814091868682eb183c7ce40f189ee1232052c0f102ea074c02586cd10c2219c417883b0ee6065c39981f500761c8c2ce80a5162641c45c14733962a41c45b941f5832e074c078817503ea1c8c2ce8e3b20e22daa391ca5f20e2291a0fac1f50d9311ec05e41f583ea41c482341f596d616545b64197832e012c366886101e205d40fa80f48d1f218441d8d2b1e7907d619b882f00761a3c790823923a607d2347c03b0d0f0cdc800838d0747096c1d38dcd04f303fc098419784f2065c6314279874607e60fc8278874703d402581d30d9a219c3b981750dda191c6ca833720020e3411c8dcd23520ddc1fd81db08f2195c76e8496822b3b8c7b440f181e21e54078804b03a61b344338175022a195439081f5953a1674630411590ce1dcc08a81f51536166c63e41f5856619240cc8df50cae1a3434790dd0d5211e417d83a507460ea208ac8670ee62184417866122ea393c35440f180961b34430882f02ea03c408a40a58dda196c5d1925d23a61a9c314803d0149045608a8c7f0b323182078c0f502ea07d4159811d03ae08e446180f085c708e418141f59bea07d2121c337071a45b20fac64905660664652868d0d1e03240d183a883af0acc40441d38096319c2cc8c8481eb1a1c07a82430e461bcc846885f10d63f143f187fb0d92074c499892f18322dcc54f83b31e0621145a68d6f23f60f0425981df03ea0b8a0e9d08d10c21f6c0e98a8516ba260460641d3a11a21ac3fd885f0fc63f1443087db0de60ecc78188450b9a459c73e83c10cae12cc0e981d70d96407c73081bd11762ce2364cc8b0d923052121c0f50e661a1c07a82430e921e5654f859d18c51d26846886b0ff60ecc7e486570cc2196c73e88ab060238ec3a4859d03e207744f747499536066454e46c9876642347e4886b0cae198432d87fb190e3224455819906022c42121c0f50e45074e3ce86bf15c903d636481750e921a1c07a81ab211a218441d81d316ba41c458280bd075211b415282b3221a305a0e9c85f1f8a21142cf8e0c82cb407c5c140f5836a1e54846885f0fc63f1437983b31e06211425980f518ee2db449185cd0d961dc46b78e611cfa0c140e98dfe81eb3cfc07a859516d503d6846885f1f8a0ecc77f87e310c21f6c37988c30ee2407c6b78e7d04860c142ca816501e91e765b8819917051b2696e87490d0e1b243cacc110b2a3032364d08d206a217c7e28f030cae0ecc43587fb0de617348b386c918e631d40cc86bf16191b2643587fb009622ac17d85950d921e3612a84aa82eb05d462e47498d0e012c64686cd10c21f6c633874916ee2b0480f85951632043c8a48c788e93319c2ca92dd18f11a1e3948bc51796012c5e786870e922bd496e907116a11d265e786ed0e924b745a888c30fca1d3e11c851a8e93195c330865b178e06645e44733950a1674606472994e616745df4727977e16645e14431827213d421890fe8a67120431c44318af2364c29c8533086241aa392c11b10151c8e0258e848e43196c08c46cd8e3642343798bce8d93319c6318c0d16161afe18088aa8d0f2efc2ca8bc08a4f1a3434780c885d33fb48bf82e90a4e1882029c67d0c8638443fa87eb0dba1b6402983a68b070e64887457d85f6037a28bc05d0c5912e60f8830a86370c3c18d80c8892702cc7ed4213816a031410943339f36254a193d055203e08e408782dc85f3) (ReplayFast.packedGroup 6 0x12e429445f9a3da188a2efd2b709cd003e37d800e8a1b218441d882f07fb177490891d304270fec11c81e3823a2e3c80541c187fa177c2fc41b98266396c2868a61037a07040dc8ed31c42078c75a41078742041a0f1cfb30426078c1ce4567a0f2266453244b999422c3c2af8b1e848732cc5ed8243140910c66228599184d090e0fe8112812f069c1fb401f812e077404b82550dd61c5c6ca833704863b9c2188d7f023a3edc2558605003e0c7437287090ebd10c604b865504aa3b9c218831d05b6027c09880ff0c4110c604b82550fae080204dc65501363562100cee71b2a20a4552892b0de6024c32a809f009e0b6c24f82fb20a5024e09880270acd00de15e81b5014238d401b8789012505d60b98f6e812f383c04b41078aea3dba04bc79d020e0e4c04b8d95066e05d403188eb0052009c00b85ed074e1a5410089270186031c342827d03662fbc27e85c50b1108062f683370dd61c2425c4107812e041c04b86eb0e2e0cdc01d868f042e24ac6b18aa50e3e217c3f38fc5040215cc774891707663e12100c03b042e1c3c27a8201074e1b942bc84308d1f00ec29e81731252156a1dfc3bf1dd118665ee8619155d140e2ee925d0a061b3a30cc59d0c320ecc66946198b3a2824503454f97e6164c5fe4097812e0ffe01d8828812f1e7404b4197866a1c441bd827f06e61bac0ab854f07ed025e04b83ff0e2e02940cb88730c320e4c46386a51b0a3fdc11c89ef0e3207d43478d7325151a96463839310e6365419b80631fee249c475802704720e9c06181b309f61f2c38c886710be21ac3b98fc50ff611dc2c4859f253e29fc4838d730d491f2e2a6855917e2408460f87cb17a1231e43988c68447088c67148c787260cdc7fb88eb0472231c38c8861105e2b848e98bec918f15342ac8c9e8d4b2d3c3528c4e8d7f165c5fa4619832e0ffc38b80a5012e27c401d8687118e1afc49545659c9234520cbc17507fe1c5c05280971b2a065c2b288c7205a218441786bf11da00ec30c8a7e8d7f40b443587fb11de00ec34789070b3a295435f8a90920f40b443587fb10ce1dcc6138b250d4b1a947de48efa05a21ac3fd88ef169e1afc62748c7918e2f842ce803b1505231e379871910c221ac41787fb120e00ec4638ae124261de46164907998616744cd8ad88acb15642b289b518ae282c4ee89d506021bb44834619a426265457b44319b263fac2cf8ee9108a245a04bc79d012e36541c6870901d9025e21883ff066e365438486eb012e0e4c03185ed097343d430c40978076025c37886f3139e46fa04bc9ef0076012c38c88670ee607d46b180970b3616642678fbd1491025e38c886b0ff600ec04b84b90b3a260c56544b9963e12e455349ef8e2e12424e7c59b14ed270e5a3859b14a910c60ba83ff086126c637590d5139e096c77344318e2e00ec55285b1086103de75c8e6f1dd203dc6fd43ff8f3a0ffa3cac7110f2926ae25d846491df25f44778c229337330c2ca92dd19f926565d792eb17c10ffe01d83fe90fb2f544ea8baf10fa2bda4c8d2c91cd50ffe1ff838d1b2a0cdc3438ff71b9a018c1d388fd02461e940d9498d8b3a26aa305c5731edd0ffe34a83ff0c15231e505859d13611de655984b916551a9645586a51f8d182e19b86eb0e2e085c0fa892b154a358c37982010e3605cc2b9886b1dd21fec48b868f0b9622ac1808b4687ff1a541ff44b1932230721ffc43d0c161c5c10b81f512562a946b186f30e36219c42f8773103e1de40b985731dd226347d785d501b6025c0f881ef156e2a9c5278acb118e050482b8d3308de197c1ff84b0931b13243bb83bf877e3e123bcc709085e13d43bc4695866e36541c980630856263230cc7090c321a5449343a387463fda4c8c59d1511263e57b859d1485017e1c9844100bd2636493880904fa3b824c5c243007526261529222930f16645cb88f114411e962f6842b080a13ec3d2497d8cb63f1a4bdc5991a0125e65fe859917b925de3f7803a928315545a444958ad20e4c03b9131203a2504656805f892a009402f496f8e1603b24b5c25d06760e4c1aa49678cd23f1a4b2cd3b17050cee370833906760f2c976496384ba3f0a031c39300c637324b0c25b0256452a4a3c9470aaa158c4ea495592c225545ea49618aaa15245e847798b621de409c484196ae15545a946b98d7216642ce8ac88a8715542a18b8c905320a4420495f973a15545c2479189ba33c418e8a9323fa07646ee87550f21111622283a692bb188440481a307c603224acc9c31f760b524aac54317c9252e1c9876d916204c22c8c1af0b210eb60d783ad0b1a1b8c4dc43ad835e163a0a9c15313721db20d6c345035a0eb2165ccd90595247e377891e928f275c2ae8bd491ab44c403b856911a925062b48bd2927b332c2aa8d0e845f08bc5c0493997f215545ec410d868a0432498c337253522167458884925f24c412d824b125d24de5fd859917b524d604e8dc2926730042aa8be092630d541ae812d088124be004844106ad24b64ea859d133524ae47c890284031c3c21784f5074a08045f14929885e0e9c6c990050f6214e2493c3371fee248e88a83a486270ce418946098c12104424249218c9e3a2412a831d1f760b6c14e829b072600fa48fc6f10de62fa248ec31d123709642554919a47a0062487c59917f1)) (q (ReplayFast.packedGroup 6 0x207c433883310c220641b18ac909d236546bf8ee7021e0494287855301a10d8e27486f306c501662ce803b00b10fbe083827504ba05747df88611032194c8f683050b82180c1fd86df0dc2179c2ca914d021e143c1f284e90b3a03fc55a858f088a162a19dd1ed0ca6182202cca9f1536267c02c8a96860b47b4329825d0c1109d6083801f05e2057401286f30e2e01542ba8f6f014a260c13a8305145a0cec6724305814a3efc4338773106619dc00783fe84eb3dbc1a38fbf10ce095401b8275060a0cee0a0843a806f3c2425580370516087c797431790c220ec0258aa112622a6a0aec0251f7e219c3b9871700aa15d4083801f05e20574242826e85e30bc4083801f1f7e218441d80550c9a1bac38b8575042e3ba419b87350eaa245c94d86b885e300ec08382550c9e0c746b682db0956024e04f8aa501263b9a169c04b18cd099e2f0800b0cb22c2c22a8b1a820f1c5c0838055804a0154122801f123e1c64433877304ce0b4c17883170b3a24344c7800b15010c5e17882d304ce091400f891f0e32219c02a865512c616744868a81023229ea178c2f100750c265f58be900162be2178c24505a6007c48f871910c220ec02a82550442047414182a5180e2e2c60142d380aa091400f826712c6247c2cc8bf709ba193438c88611076217c3a08d330a0608e41fd832d092e0d5423683ef0c52119432b87ae84cf0094122801f00aa240c5ec891f0e32219c3b9826717ba002c0c98af685071d042ee82131a6506566cc82591faa194c2f4830912b20586178828280ab058402a89fb0b32283a02ac161004a3efc4338773048a007c0ca815d05a6258c00f8fbf10d61fec434877510ce1dcc430883b105e0c1402a859d157e002c52543058caa167455f8abb1572046632c811885a700940b08245003e06544b182d2844309748f6865304410b4e7df88670ee605fc6738ce5032619da0bfcfbf10c220ec379817e82bb326c64b800b043a035c0ae8b1a832b09140128161003e0b4c18287170b3a15cc55b821703290c1600f826685a7099c0f7caa302f3166c6494161804a3efc4338773048a007c0bc81ef04de05844b182759f7e219c3b986f30b3a26b44d489a70016087406b8741132e0a94138c2fb047241ba0b0c4e912c63efc430883b0de605840bf8a2c82c33efc4338773006a0cb40b08a310016087406b89bf054a0bec12a82d31fae0eaa0b0c5e11f7e218441d86f302c21d02137ca03140e002c10e80d7136e057615282fb02b907be0f782670b3a16644d242678f2200ea0f7ca0303de28dc4d042218676099a0f7cfbf1132218441d81ef006a0cb494d803b1416193c18e875507160c5c26d86c283df13b496e89fc82ff1d042ee81619a66057e109803a81ef05040c280f71c2e3aba07bc7170282182c1a381851d5e057c0b0817f03ca0d6c14a80f682f305041228347004a10f438b860b030a3abc0af816102fe07941df80f7052e3d52089ca3525a6274202cc1411f7e21a43ba88670ee620cc37985e104e2107c005821d0cb2035c7d38613060a01641378275055207bc3e1811302f21dfc0178de2835b192c2e04025a55a1c5c38c8861105e00942ba81ad175e2eb42ce921314e22edc1108bad17624ab438c886710661c5c5dc800f12322ef20d6c717004a15d40d68221803e118a0d6c717255a1c6443080250aea219c3b98833105e18446078c1d1866484c6188221068e09742588c37035a3c22258c25d122a192c3d686e104ce12c2308d2ad0e32009442f881f10ce20cc30889dd13ca276c27483638bc200d420e861506c611ba308c0250e2e15d4242c141081f103c21dceaf02be05fc21d81e51cde37ec0b88ee8881f103c21d896c804b0094123c247175d0c1e12e864b04cf099c24242478b322ed2122c7170742182a012c025003e0914012801f1ca6091c4ee89c711ea278a123c7170742050443d8e94848b3074110c9df11e22d82012c0250489057612a906e804b1c5c2b98611004a258c0ae41ad8bc209c410e865901ae3e9c110902b01ba0c1c3e9824682bb1c5c2b98871100e189c10e8141054a3abc0ae81ad02bd189e4f487c113c5184638b846387423dba207c96d02be24440f288a886134b6c7b740258e2e15cc7b783a1004a097432585c1081e0c247578463122a12142584463828227742cc89e0861309743d686e102fe0d6a012d2ad0e3221844178871004a0fec9088696804b1c5c2b98025048b30742cc8c2e804b1c5c7b783a11f2e4ab438c8867106609c412285e1061210541f786150c223eb43138f3b004a3abc0a0836313ba13a401a430989ba118a122c3470d460af412a831d1d123c247aa8fbb007a0c2479787d504de0912286c50d0e3119ae2cb8bb2883f1784335841f0c2109c62f0866d04e101565998c331576284c67281f123a60c2c02a469584264842347c3fb03c519de598800b19cd064e10e819301ad0b5616a82db1f761cea17fc327170500960ae815f004a030c15d42bf950229dc0078a7c80ab07c450483c71e8e01541d883af05fe0afc88686771945188e3b988330cb2003c82b8a4a8c0b301c6018c05001e2f9a21fc659087e3e9a031c33700c5029638b80a485d31d4c174401ba3d2006a1f2c8e907c9155e19a8e928a8b1e3c2ab44b791361512175c2eb096d14a695b873e8973) (q (ReplayFast.packedGroup 6 0x1c374801b0c9646dc08b85e30e1e458c12f81331cb6222446c411781ee06e438b83a1003604cc72d811712ce07f441540e79a32039c50341b98de61c6443087db01ee06e44ee8b5f0f662a1a0dcc59d14ba267480f40f7800e03dc0dc41d3865e407c7338505006a28e20d6cb2b0016332a089c1ad203e074c73385050225074e6698967198d06e601d8195832a001a0d6c9651e062eaa0cac717074206160ca81e281ef0c1401d409384b2366419d8024800f1bcc0498007030a03dc38c88670ee606b40dc801f238216743ee8a5100162b4a0d6c6f3030a1c64433877301ee001c04981ad020e16742cc8a65003e2b24527800b159906b607b81ac830b024c07b818503a506e6379871910c21f6c120418581ee024c00d8185003e358c2ce81fd0b322b444b38ac8830b1bcc38b83a10e3221844179211020e06e207bc03b000f001c0fa818501ee007c003809305ca064c4bd418581ee095400f8007030a024c18e824309561674569896715b1090e0b680f68483273480f8340844b0e840f1c5791edd03de00389870125001e0c28fbf01261bcc4c187411a6616740f1801f01ee0c5c0038fbf044a219a0f1c1070e2e0e8407b82170ace3b4a083cfbf10be1bcc0834185812606140f191c1003e3134379871910be3f1443388330482314c33486f523620d8496e8fa90069090600f8c4d032605b462841e38de61c6443087db13c6399c5b24185830a06b66678092830b06b412a85dd0de606120d6c09301ee06b2012c3a1063a193c4ac8024835b1bcc38c885f0b3a2974083c32f0a05024e08386eb003e024c0d68fbf10ce1dcc0f18b211976259c0058cc3069a32fa0f1c01b020e007c04981ad0de61c5c3a08d33007a00ec0f1823b0d72259c71b423b8af22a94268906b1061078e7df886b0ff6219c3b9801f0036078c11d826f0c3225f43bc423b9c6e13747c741e3887a07f435c81e3105107f63858755154a16c43a641e380163b247d38b1f0b2620020d6c03b1ac5024e083801f0de6006c0d681e31f7e219c4198773048234cc11d81fd0486024c30c897d087e332a049c255063a193c6b6809305b5090e0b68224848309545008949155207c47a38cc3013616ec100423b9f7e219c00f86f30e8234cc003822590521ae432a811883c706b4083801f0de6308c6128a870e322184433882f10661dcc90881e3181a248421f8c2883c7218441791d3242200f44338773184a10f40038c291d923e9c2cb8800835b041c12a81ad1f7e21ac3fd80f71402078c65741fd98be259c16941e383fa146c1e34007887a218441d886704aa0c74744864f054a3eec413910d05360a7432b83df0f5e118422c8f2f000e3e920e0d275104d06b612a86f3184617740c2c71910c220bc41d868f2421041e379801b0e3221843ed8107030a2dfc80f803b13990616379871910be1f8c430883b0fb620bc288921123a6057401d8de882bb416c0a0414598462c1c82d8b5e827b11b441841078de61c6443587fb10c21f6c00d8107027a0af4379871910be1f8c430883b0fb620bc288921123a603dc6f48141807a444c2ee86f3065e407c11e87df12260f8407c876b0ed21f14279857f0c52443417382a8827b2dfc82a901f0472043c16e89cc820f1bcc38c886110761f6c4178c2316be27742ee921123a61ecc1fd823903c62a1a07bc6f30a19016618e864f12120b6a012c31d0c9e0b5200dc01b004a24da00dc245003e247c01287170e3221ac3fd80f70036016459a8c99142a30d40a08145123233bc18581fd19b9016600d824501ee007c48f80250e32217c40f88670ee61c5c02c8107027a27040a0898d13ee246451d8fbd099e28920a0c24512c603da09ec7170282258c2ba840e820f007c5d38c5508de10744b18c1680b3097402c8c2681ef091400f891f004a1c64430882f003604f40ae80f7020e1c5c2ba848502bb00ec0a2c59d157903de0128245003e247c00d871910c220bc09e80f70076263207bc245087a03da09eccbd140a309c64c8cc522ea08e401d8ee7155a043c0a2410793ee28cc517840100fd006e0128245003e247c38c801b020e04f42cc8cdc827b0094122801f123e1c6400d8107027a1664512413d8282061443d8eae820f095464c80599dce043c121401b90be207c48f8c27174e30d42ce84e91522147c2cf801b2341015601d9090804b1c5c01280550aea0164083801f123e1c644338773027a07040d6815d04ea247c38c88670ee60c2448784e90e32217c40f88671066178420f863f083a00d481b86690cda1854237822503be09cc2cc87bd0b2a16b20d6c717035a2cb47d289190e5223e45e8841d17b1070609e8107003e247c38c88671066218441d805900aa194c49081c102ba09742ce833b057d07065e38bcb01ae2e2c17d82a5066104f6083801f123e1c64433883310c220bc02c805505e224841f7813d242623b209ec91f0e32217c40f88671066218441789d511ee23ec5e88bd717b22bdc3a085dd038218fc20e8241047619b430a82730f721d94278813d0a410fbe01d872885e3247c05286051306057213acbc715ea002c5e5415d977e2f445ec842517b903465a98bd715822bda02cc055004a3efc433815d05e2041c00f827504ba0fbc02c85990b3a03441ff844500762aea222c77300162cba068cfbf10be) (ReplayFast.packedGroup 6 0x2d7c19786f30e36217c3f1891310c21f6c0da8b5f18463084405905501f204ca0aec4f5084505166368f288283358c01d87170282001c6b1814380d624620a0cd630de61c6c4308697107620bc38b828324223df460d40118c9e021c041801105ad00f619787248007001c001803d0e2e0504248893b12d5050637982cb0277177405d8fd0820f0774003409392ea001a01ec007000600f405386f303ea02ec3a0403d800e25dc0014019a42e2c247214003800604443658239000600f438b8fc30921003e379871b10be1f8c197891310d61fec433877310c21f24890830b20ae0c047de80db0cbe197404987708007041c46b8107003200f437980030e36219c3658239001e0ffc32887731f86373c0fc86b904ce1674311400f8de61c6c43087db203e217c4338773106620a46cc88150d7207e42f08fa70a02003c26785051925041e00c803d028600ec40b81931b32220200cc03d000e006403588d711d21c5c2b786f30e3621843ed86cb203e08e48b187ad086e17647d287df03f21ae4282841d02f22a8c555841d1529006601e86e9000e1c5c035834d003100f6003803d020e04462a18b790a922df2083c163001a0b2a01ec14511ae0514001800702c607d401cc6cb0de61c6c43087db203e00e442f87e3065e244c433880d107617746999113007a45ec11e81070fbe166c0888597037a05042778b1f24363c7409d87610ece19541d782fb0ef61ffc3e18813104e06dc20182a9094e114c4ad910c828b05fc399814380061bcc38d886b0ff621843ed8327007500f637987411a6600f438d88611076444c2ee885f0fc61f6c197901f047a1f7c083891302ba13bc27890ba827b2e4c536413b8762050c1b440a7872622f2001c0031ac501ae26e8e530816192c46a400384ee01ac09d8003184200ec61786f30e32304c42f881f10ce20cc1b18d991885000e09d806b000e166413b86f30e32218405388670ee61f6c606800312162d7a001d055047200ec00184ab18520bec6b4413b80d61bcc13b871910be001c09e8c21185e13a47298c430bc214045b18129027504f60358277000e029c2cc8fc304723e845af813b807647b41318fb5229a1b8419c83cb1f4501ae03586f304ee1c64430883b105e31042ee921102be474a035c6f304ee001c09d806b0a3104ee34b81338de61c64430883b0fb60a0c2cc8144814f043c0948daf0b322d7a035c71910c220bc111400780d6029c0038a050aaa2892053c0070ac61574659806b800e251c003871700d604ec053406b80d6001c09d8133027a1bcc38d886b0ff615742b18b1f154e07c48fd830b197207f465a413d8aba158c2a88c92827700ec035c06b0276001c38b80a79af63a72035c0070ac61574035813b11ce30844b1855d0ac62a9c0f886f30e3621ac3fd83c705f6195444f83b31972219c38b80a7110a17747e888270472195c6f58200801b1bcc38d88610fb6407c365803910be1f8c197891310761774889925d047a03e42ce88590222165c1f08769001a13cc401854d080501ae035871702761bcc003871b10c21f6c74e8a37130206e2035c0070ac6157409d86f3154e2df4197806a82771bcc09d800711ce0884003871b10c220ec0ca88848277001c09d813d030903e601c871b10c220ec2ee911324ba08f442c80f907c21e6c3d44185830a074e4e481b98aaa272a0d6c71b10c220ec0ca413d800e04ec379871b10c21f6c43587fb0ac6157409e41958bba49741098fd0830b1bcc38d886b0ff621843ed8326827b0c9c5be413b8266001c09bc9dd0aaa2782099c007022f158c2ae8c208217246426e8f2481270ec43d5403792a611a4678401b866612aa003c007126e001c4958093003e001c08b801b048e1c7c433886b0ee61fec085859915fa2ff40058bf88037045c04980370035045e01d80930227095409b4093812600ea085c87d17b903de38f8861105e23b406891d301cf166472e4093800e1c7c43087170742061441d882f07fa23b202cc65b109e372494f810b0d4d00961708836800f001c01280e700b2024c379871910d61fec0f980f70616270a049c059004a024c12a820081ef34442cd8ade8127016400386f30e3221843ed8b832122407a02cc03b00b2006c01280378e2e0954255830f0caa232408e80a10dd60d1c19b82611fee1b6c70d82af0ebe00ac01b870b07160fb42bc840712a5016607380070de61c6443587fb10c21f6c17f4055a02a3e62012c025000e016402a81f3042e202431082031b26394202cc0250075015601286f3000e1c6443087db1706015480f4025800e039c0498059004903763ec813080b307cc7a3816d0ac9009638b805904b236640124093863a1c5c049878d00b3039c00d831d0de6001c38c885f0fc621843ed871707422e0c1979055203e08e401c80250fce01647b78f4305460a6c217845f08c209ac7b28f5d1ed63e3c1b3836b07ba128c06e8d1b132628f41d7823d0275039e2188007800e039c00f80f70036044c38b82170d72259c4b185790476245c774411381ee358a073c0f7000e1bcc00d871707421c6443387730372065408b81131ede04cc72d80e71366415c32b92e70af1044e379871910be3f14433877310c21f6c09e811312fa06b444b859d03a6002c520413d90521ae4552813d1d91045e07b87170742))))) (q (q (q (ReplayFast.packedGroup 6 0x5640a0900f004210a41c681950a72420c0ed4195807617c4214819508f238aa0cac45f054105066ca814302620ddc010813f04aa0e342158141007506366bb858a82830f440f58207041e149c0a0861c82cb3c642038165093104c60a1825b026203fc1a883a682ff05fc1e8418399aa28fa0b5c8850fc21aea09fcd95028600841498315064a1a1c1bb813f02bb068c310413f8192109c202872282573754769816b1d29010e4a78b268083010c03c804106b900861c6802082530c941e840219b9a00847fb829303060f4201fc129007d00be360849880430cdc010838d1dca00bc095818c80430e34017802102571c148f24021827e1f5c0f48021027e00bc1c686eb119a04ac4468a190aad04ae0178713066a2334375837d21aa2374323812b0e69017e2f886df00be01942bc88ac8257191c78c878720d602240954021827e0e34462802f032e09fc01088790aad04fe6ca815d071a0cdc09f900f054104fe1c6833706aa0d5c026818d00be45b418a87b7124e04fc0448032831b15e42ad8f6e82bb23cc01741378a760604298412b866a1bac2bc8682825304ac20940f7a492377a078c0d91de503ae71480f1005502fe4d189a4807f063401f844f089637da01fcde508a23e52017c38d01ee02fc09b8129024a04b40c180eb007e01e419283d90e62127c24d802f1fed04de1c680f7017e0d7414983d1041a2dea07bc0bf01ee05743ad81370ae105762b780f781ee02fc1c6819502b906767038d751c150656094819c83272f7c2cc8bfe831b3e5c7d7844d1bf504de1068136830b16946cb417f8f9a18820bcc15b06d9059e15d80b30186031c25741658f6e421a0afd13b15490226044847900bd05762a08f6e82870e347fb41418a4e09f4882847d019104fe35981da8237046c6fd413b9e2618ea09bc38f07a9019e06a830d2146019a08dc11b1cdd03de1c8872c817f02fc38b80f70a8215d41c68f6e82673e5c6fd8ef3089a10e47d7412b87ce106208dc1670875045e46e837d04f24882085c027002e04c2083c0b30186085207cc6eb1b2a0cdc33940f7817e0e3c38b8cf3017e1c5c2b740e79bf6439471a402f8b4e0fa41298412805b00bc0168e0481b3220c69640d18b3629f205fc68715620e3c396875b031a0e5a05dc35506ae01347f140a7809e3f840138130812732a42cb8aae80d709fc24640398cf20554389833d19da0eac13d834f0c1e10b2003c117026d000e0018007126d006e5608a42800f00e400180070e2e006c4958bcd0126394c035893912f2064c06b830115ee166457e401b8072000c003892b0076264449581630e2e042c0508db12012006c13282511c8e00aa00dc7171256042c4bc81b50e3e21ac3fd88670ee612ac00d82fb08161a643548727099a134c32f84cf176a241448083c7078207543d54039814e000c38b80bf0a7a23b44c88955179a00e42838c9100fe02ea01cc5dd000624ac0038ce300721fe205fc0070006029c49588ed0bba04fc1bf40bb9272389449940a78006029c05d88ed1082034407388c28177029c00180f6814f000c00380a7125626440ae8954814f1c7c430883b105e24ac47685dd0d2a0dfa049cbb50aaa2eba01cc01f13f1003652a811b1649000e0019287001a00ea01acb470b322c92007cac1138500360838003001a2e0c19786f31016003c08d9028801f441c556400d80061bcc003871b10c21f6c006914925050036087812902c9000e003800d014e02ec0038003001a00d404980bf017600e400380350126058c41485990b3a293c0078a64817f1bcc38d885f1f8a218441d87db10523fcc46b8aa51b621b2c80f8239021e02fc07c80d9197103e655284f50ca21c2c418929d08da11dc8ff802b0d7210447a440bb807600e600380390256001c0018035007202ec37486f30e36218441d87db0e2e20a446b8aa51b623edc80f84f50ebe043c3858831017e4a74236847723fe00ac09986b8817700e400380bb0252050205dc093000e000c0ae86f30e3621ac3fd88610fb60c9c2a340878b3a293a01ac00d0126000c00380a701761c5c0a180870b3200d446b40bb814e02ea06cc5cb0b362aca05dc71702861bcc38d886b0ff621843ed851102c6021c07c88d70b36407c65c81bd23f5021e55288310b62112201ac6f30e3621843ed86cb130200d411c85591f862a6201ac6f30e3621843ed86cb203e260411c810f22c6021c4678034810f1b2c19786f30e3621ac3fd885f0fc63f141d988ab1cfa3c0c7a589670ea20364338866f043e253442d40358472458c379871b10c21f6c4c0832f15ba00d427580bb1589020e043808305b103e6379871b10d61fec42f87e31f8a21843ed88bf14c22acc80f83b3115639f478187851add02ee05f83e4801b024c003803900760034379871b10c220bc05d81f48073001c0ee8007012603e4006c16311ae07d4006803881f31bcc38d886b0ff621843ed8327035a1fbc39940938126001c05380f88127024c45086f3000e04ec07c40bb8176474a049c09301f104ae8f681410256048c2fc840900bd0506131865506b6050437092c48283098c8f6835b0c5e1b846db40f99ac600ec07c8d628267178c6db40f98282001c00180f90266057463641339852064c6cc8c2481f3358c00386f302c61c6c430883b01f21f1c635828281f3) (ReplayFast.packedGroup 6 0x19c781891680d300a41c9804f066e0e9431a80f91f760d4c0538069053a1acc071849880d31d8c0c48498809f00a40278069028e02fc0d68ee6817f01a407c8337028e00a41c98353002a403c0b08166809f00a41c9833702fa051c321804f06a602fc552404f828e01a40148393066e3b9c26e804f154901a607c83371b2a051c01480cf00d20974325869b236e03c2034c029072a0084034813081e3403c0b081af111501a6014814700d2033e14a87af03123b9a034c1470c8603e4010802907260cdc0be839502260d4c12d8291050e076477880bf042e05f42ad85790fda01a205fc25b1b2a04341fb80650a6501a62bc855b042e190c05f81db1b0e104c0788069019d044e7738029072a051c32180f9066e0e4c053810b0af2044c21b80f103f1066e1d381af1c39033e6d38ec71dd63b0476f8edb019e110c175411382fa042c2bc84c30c7241ac457853881f3051c0cd8113033603e401d41679dce0cdc6ca8313074e06bc13c866302cd06be061909e833700840148395026203e601481470cf603e40d681af03360e5455841af8052051c3c5867b01f206b477385eb259a0e4c1ca81850ae610ac1f4861d051e119a0d6c2911099066e01081470cf603e40148393042e17ac9668873072a33d43c5833702fa15cc0b9819b122e3aec73c89c51ac63c7417d82c503b21224705419b8bd6051c33d80f9259a21cc0148395072605cc38e886b0ff6065c42682fb115624aa0cbc0211ac503e60148393028e19ec3c585eb17de0a2c1438ee7073e03e40ed818481f3029c0ec848901f1061e96e9238830b0cdc6ca800905720e920becd93074d013e803804f0ed904de22f813682cf01c414e4165969216645934161818e427a0a9c19d23ce0b1417c40f781ee06146c4414780520e54010875f0dd641943af86db026104de230849e81f3219455240eb9be2221a019cf91093900a60148d95066e24bc8b6803b0066076a03ac1ab09f612042c7404189ee274a019c029066e45b401d80410066190c71e40338052365419b916d007637343758153006601040148d95125e0cdc8b6803b0be23fdc375868d0e0610ac1f6861f0512119426f895c808300cc014833722da00ec6ca892f1fee01040b086430d0201d42eb81a307560bdc85e407580ea0ca40a340418052008437587be806700a46ca892f066e45b401d85f11fee096c125916f00421bac09b80f901d602c4020803281d73f9c075857082a702c41d3895d038e12ec90086da826f0cdc014916f22da00ec6ca892f00421bac3df81610c86403c36d84790d5e1ac424d8099160103e67f2903101f21b748b741179976330c3308cbe81f725148e340b1816602d434f40a385e60caa019c0fb0d3e237c0a3402f93c228ac4eb8fc7145100a619b86eb1b2a045c031802921ea0fc4051802703ba00bc0ed8927018625fc058852d0b1100be0148d95022e018c19b86eb098a00bc4dc83f30b8900be6ca811700c600a41f880a30b122a92014c0a31b2a045c031802903ba0cdc0a9802f006602c6013833712fe13ec2c485c5018e131c0ed8926806726e409b402f8146365408b8063005237340ee81530042183c01780b1080a0fe42f88130805f365408b81531b9a018c013833703ba008401786d90e0a00cc0c5807302fa059c29c897f0342152c0988141856e0502019c021022e054c0ee8d9500c600bc6e680290c1e028c013833702ca059c4bf85890a5e066c2498a6b107200cc493416793723cda0b2c0a31b2a045c031815303ba00bc6e680290c1e009c19b852502ca16244bf41659b2a045c03180290146054c09bc5911549028e6ca811700c6009c0ee833702a6022423b8927018625fa017cd951b9a00a430783370dd61af41f681370dca3c642f8892701661cd4051864d1fba00ba0b0c67b0d0a249a0aec30108b9054e12d91b2816301dc944856d11261d64058857713ce0864077828082870a8c0b0829e8263000c558401380260562058c0c30162051a08bc337074501a603489da81f315c42bc8705206102c606180b1065502be3af9064804302bc0108757071a050c125825502ce2022057c0210eae02ba010c117004203e44c581dd12c20e346ca80631fee373447e8027066e0e9c0d98477080a057478c8a2281f3045c4b0802100ee0e343758d9503ba36140318ff71b9a36d407c917924420adc0988153090239940ae41539dde3a7c0cd4131830e060409883d081f3365408b80630be200a44b08021032e45c40a981ad01f21e9438a4153822e054c0d6415d880a05920a9c33700423654031842902a623cc807802112c200a40138077071a0a840ae807c835b045c6c28aa4832f0e346e68117030e3b1401081170ada0e342b48ff71b2a018c6c28961064a0a1432380210be2009c01483370dd60e9c0cb871501f21af40d980c51fd1065e19b83a71b2a10ac30e8527035e2a920cac93b12ae261429f896882ff17c40a0415d92c2008418a8365092904c6142836c822f0e346e6813102860e3408b81250f3205740bf828506e902e605c85bc822f045c098414188f243a209fc55d145504c60a18d9506a2096c1258131028204fc27e869c827f0e3409f817e8283050c12a8d95049604c4004825b0c1e00ec0a0848117490506098814304aa365409f83510496002401d812502ba)) (q (ReplayFast.packedGroup 6 0x3654375864700be018c04488571e321cd202fc00100961c1c1ca833701760dc200fc2e90ffa007a02ac001223e1bac125825b09fa17d422086e4809700041ca9229005900a62718df1033d007e247825b06f61f5c19b870d2442025c0828370802b1c2c19b8d950dd6007c00a824b07ee1e7c0144015866e1bac77383130216012c00a40018002061c0008ab0809713d42fa8f98807f17c401d402f8e0e42cc1b7803b051217c4839872b0e6215c47f489ab0c71005600a819a805306bc01d83a70366007e27c80548003008400087d7005a000c030800104aa3fdc0178029003d00be00087d702da00b2014c00100421f5c00182550142367200fc00100421f5c001802d00ce008400087d7000619241c982170e2e007c4648255057a0d1c189857302e600a414b828b005e3b9c085881d081a00ac13c810302bd00be07a81331e123ba47978dfb014e00c443f80d302361dbc2654029800200843eb800304aa037a00fc00100421f5c00182550d350006000825d091e000412e80210d36000a000c02f0096000400f87e700521c4413f82fc800300bc000803f00be1c4c316405f807e000419a802f1fee092c0d78dcd074e03fc6ca825b0056012c50e864d0076066c23b84fd01d6162202ec5d9225100fe025802f1b9a3654049825b0496017400083350e2e1bac01f80b900da017c032828509ba03fc0ec8633075500fe38b802f007e01a2057c179074d01b612d824b066a1bac38980b906e617c40ab8d9507ed01a62b98174807f017400080690ffa058c049825b0496012c3218625005e1c5c6ca8063011217c40ed81410cfe00fc0a888a70192171404a8aa4807f0f6c1428289217a46b4248856f1f5a37ec7d28f550952035423888130efe039c0368ef1007d01a60348d95004e018a049c02f1fed01a61ac83350dd621e46ca827b00ca16f202ec04b00021c343fa404b80020cd4017804b0e221d22025c05d000200bc01086eb0096024c05780690e263fdc6e6825b00760372034cb3700d102be025805d0a7a000419a802f0dd61ff41ac8d951fee3734031824b033613f40578713017f43d408f40af8096000419a802f1fee092c0d783590ffa37340cd8d9509fa018c04984770b1240cc493409380960004017897080d31c5c42885af1872185c40d815d096d012e025802f00ba3fdc11c816a80971bac0178001066a01746ca8ff71b9a092c12d804b0ffa018c2f886470112076c7f480b10976367a025c70d24421e0468380ff045214a487a853d05120364233804a80bb000419a802f00ba0d5412587fd00421bac6ca851500d200ec38b80ae80d31c344b892210466238202ec05d00020cd40178dcd1162155a02ec001005e351c010802f00020d646e68123012e3fdc12582391b2a018c19a86eb00ba45e40cd82a50be216f420d871910c21f2454580131f7201a202ec00106b236540178ff7049613f40108dcd0246025c11c8063066a1bac049871300ba1ae40fa92870dde1d02049c6eb1052106c38c885f1f8a219c3b980bf114211dc2c4859f01262b647388ad2817f1c6442f881f10c220bc2fd91750e8217fc2ec83fb08ee3c642c483f920ca167c20a8cc50a3a33a204bcff71b2a0cd437585168127167408b9057164101d61fd84c9200d01a6049859d0b2a2b0a009c0130b3a165c58e40678d8a2a92023c6ef0de624e2017c37b0003008400187170001004e52485951499000601686eb0d5a0cdc6ca802d0dd6011c1c588eb00023fdc4978013046605cc2b980751322076c345900f04d9000601680011dce00bc11c8337008e432400c87e1009f224465840018002011a003c9bb0b2a26da000c6eb005a365419b812d024a019400089910de6001c004c4170ded001e3758d95066e04b409280650002236c1a980070602013c3f280090cae076a000ce010356000437240079b2a04b4092806506a60cdc47580210dd6001c38f88670ee6013c004864720ca076c32b86910e861a9c4ae83ed09924102027cebf05720a2c1d581ab038e08c446d4047805a0cdc02383a71b9a03fc7fb83a50572096c19b8d950dd62a94832807d0e8a0172023c829066e0e9c1d281970726364c0108217054a013c773829501ee011a027c39304f23fd45524047925a011c37983010e362184433886b0f921dcc3fd82c913e60c2c0df89a4808f26f42cd8996805f0a1c30d402d80520e5401681d70042000c0c3802d04aa3b9c0a3864f063a0b6c0238337129600a2016c3371b2a051c0168307005a00ec0168337009e00bc1d282b90c6a051c3218d9509ba125c20684050039013e016802f066e051c1d2863500520e541c986eb0c8615e407c817d1b2a43843578497093626c485280990e2a175c4dc8538805f00b419b8d9503b606147738097074d00b607c80290726013c017839f005900be19b8ea3018e05844918312805b00a40a3802d005e3b9c148825b009e0cdc1d286350572214c78c84050a8a2a92017c02906a6051c016804f066e0e9431a80f91f76190c37584dd005e0a743b1849a805f1ac4832402d81f2008419b8147009e0e947dd865700520e4c0be8395042e156c2bc80691dce0a5412d82910fda00bc01689af147e27644f581f70dfd00b62ad82170af21fb43518c090e3a217c7e281f9007e3bc47978dfb1dd23d5441f82df005a) (ReplayFast.packedGroup 6 0x25cc0268230811f11ec3be87a103560eb4047405d95da2bac57788d311a201745714031877a06d483283d725760f5414b83991aa6355c6af8d2f03aa00c482f814b02e2353469e8d9301fa0ad2033c00d1b6a1c5c25a87cf003615e46b3406596822caa02ed08d10be3f1437685a91d7a19848aa8eab03c21f9426a83b520990116032801c807b395c24581d0805b364c42a8158804b0e9c1a282b480371c5c0518a0c801b00040068003004a006c495803d008a1bcc38d8ac10d9608e404a805d019a219c3b98861105e191c23d802d1f160fec7f8859b168901760068003007a24ac3658239012a1bcc38d88610fb62b040128066808b1bcc38d8ac10d9621844338239105e1dcc04a8a57019a191c23d802d1f160fec7f88a52807b24ac379800d004a1c6c00d8003007a298c433877310c220bc323847b1f16208401683fb1fe216e2016c47b0c8e401c4328efd099203943538657207a16cc31e85b5005900f649586f3001a009438d886b0ff6219c3b9801b000629745318a6d0c8e11ec02d8f8b148203747de807500fd006e012800d0006011400d8ac100ba1b2c11c8095007901760068003004a011400d86f3001a1c6c560886b0ff621843ed80030d9648fc11c809500ba26040de91fb160d02561598d9d02fe027c2ef405d95821bcc38d886b0ff6217c3f18fc5017e291200dc6f30e3621ac3fd885f1f8a02540608bab16d2006c578805b1729006e38d88670ee62184417864720ae006c7de865708f613243be805d092d0306379871b10d61fec42f8fc50c8e0304159859d16be22ac1d982fb00ae1fe406f40c18de61c6c43587fb10be3f14060859d0b2e2d7c42288ab1e06167c1808657207a2ba2060cb67108a3c0c2cf8657207a04f204aca5d14de29b44558f030b9a0c0432b8a6903322902022c00d00060114560809501822c0c02d86be818300340228ac1012a0304001908d10c221ac3ed87fb131e033c46181bd047215f41e340cf86960cb488b40c180062bcc02d866a812b00345608003148622dc15988c302fe08e404a4045808a296a05fca591166295c2e680d8812b367488b809f07e90096552800d0006016c0068003004a025455240af92a22b9a04ac67d0efa1b643fa400f801e2d52032c2b90bbd009601280c111fe02ba012c025001a358c49580950b96293a012d07111ad006e5608b94801b0004006400f8de21bcc0078af8801b0034012801b0caa177449586f31fa208e43ab83190b06375c1eb810700c9006e006801b11ad00960128e37004a23fa022c59d16a5006e00d8ac101cd006e00d832f22e6293c2cc8a48801b0034022928680a729e45e6404580b62a92009cb4515fa2cbc06a8b3a801f08fc2bd400d804a003c46b8ac1007a003495b8ac10e2e004c2e380bf0d41004e323871f10c220bc009847b00a63e2c1fd8ff10d710036006804480a74adc3ab858505de401c43290650b6a039436b86d1045a032201ecb03165600f452c400f91ae003c01280531582030652c859d16550116560923f15fd00968468867008a009406086550e4220a2060c6550642033c4134025804a4a1a022c001008a02562ce859b114a235a022c3bd008a166445188d680b711ec0604025800202540128a6315821b2c11c83030025009604a80e9211a219c3b983bd01d60af42a78a63118608e401280d105663de2012d08d10be3f1443387731066176c4118dad0cc239c446585c91d66078402d8905004903460688f8c81d7263c8388a62812b025449588d705c61b2a04ac737016e11ec0748647211a219c3b980eb0bd63b0c7a78657194e167c41486a7075a0ae426480950a4d03ae07486470e6e012c36f91350b3e423442f8fc5105239c435c40e98eba2a94071d0650daa1b4c07140e78b36167458f40e38efa44d432b8c8e819b033453140dd94d22ea457682d117310366365832f18e235bc45583b3108a3d2c33281df1672227a06ac5db1b79033e32b9060819b2b0400940cb9896032a063c38711c902262f78088817f0e644b740ad8f26121a04ac0ad012901f68f4807c81770e6410440af95822e22053c5ff22ea08bc49e908d10c241c46c6850b1645028e38b8b6f20e212e204bd163124a09fc94b829f01d2028a049c713015d022619f823680db1c340764069854a087201ec6f30079019e593898114ad01963ab83d71ffa03341ce406391c62e12030c47b1ea5017e40890e480ab1c3c295404b88f61df47f480b1097602a2020c555027d00fe203849e805f11d4064402d856e0322014c6930d220322010cdfb011a38d200fc47b2276163436f87470ef9005679a8e5b1d2a3c546ea87a31eb5000600083370f2a012a000c0210dd600041ca801f002a03ec4978337008239ec01f40158002007c38283950dd6365419b8ff71b9a092c12d860f002a00a4031856b017d00a600080150dd6007c38283371b2a0e547fb824b1b9a096c30786e51cf6447c06e8279075641cc4498637014e3c6200ac6eb0002007c19b83951cf6447c0168fdf0ea615ac8328014803f00041ca86eb1b2a0cdc7fb8e7b00961c1c00f8029204a24bc1f690f50d7a00ba014c0010096007c38383951fee096c12583371cf637346ca86eb00be0e9c0d7819b01fe015427e84770b7e00a42c4405f8002012c38383951fee096c19b8e7b1b9a))) (q (q (ReplayFast.packedGroup 6 0x45e431883811aba1cd2059c2ed09660eec39c867481270cf40498780813b25cc04e88b5093902be15c82af007502b62088e6d2439022e1a4808a814f0e246a340a58a6e39a200ac0150305028e12686728133230c0bb4097809220141f18384812b08ac000826880c3191c030804a811f0acc324830f243204ea046c5e500c1010e0f28042810f12ec34f40738632246a019d25b02e60e04305402b8bd200ac13283e48047008c04f86e90e261adc2a9833d1bde3a92010c0a10caa00844378953013600ca01fc03f0bca44d46db84fc80e31b9c3a98fb680c7018c04b406f90461724738406b8dea2e2c03787bb209d019e386806700d501be5c582a70771019e250827f029a22ea032c64b236e0f14474802a80c7097c13f84c1086a342c45d405f8cae01762f2877c80a7051418088da80a310242088434809b0fec43240398072021c58f4047847e0eda01fc33f007d010e0ad818c808348e43cc8ab0800f0834003403f84923a1a01ec71716de209411740398b323cca00fc679018e08140e1820b0071003e006801f0142003c0028003063a409a00fc001003d00c632384790fd500a604e8dc4804302848bb80310399003e000800f001a001400f80a10e2e0e84001802108f621946788029044a116c7b740218042007c0028003008e0102010c00f000a1c5c11280050e2e003c00f83a1000600842f58d5d1ede3edc2b986010ebd00860028717003e003c1d08003001a008411c804280430284323811d05623dbc09b8142803f00f40028003001a007c02e400f8042003c014c00d000a1c5c00180470e36010401f847b0d8a47340d081a521fe43043af86670352038c2558a0d0052095a023c7170dda1bcc0238955179a29e449940418e36003400289910a8e21ac3fd88610fb60c9c91f85091e5100fe43587fb10c21f6c13b8111064e2552007c021000a000c006800f009a00f2007c00500061c5c01f86f3008e014c007403f800a000c38d88610fb600fc362803c807f04444aa905b0b8d00860b18005001a06d438b803f0ebe017c15e80a11f6e00846b380511a620234692806f0081008603b802080bf00fc01e805d800a0034001804da27a1b7c047403f801a00fc026802100de01047b78295052e12aa020c18f031645da010c0a1057a058c0da802100a2010201fc163001a06d421e8077007e013415e80a1108e01460c883c2809b0014001800d003e00f2021c7e11186220200fc647003e3f4c89e403f80ee058c006803f057a0284020cdd500be388201fc0050006003401f803d003f06ac00f403f801a357436d403d91b62b042a3400580020012014c479080a17c467c40158082400a002c00d000a1d5c00a86550392475471886d700371d5c1c5822d23ae0d0c3a54015801a006c106882d041e081c0028757007a38c400a80290e9500f6796800c806303fc72b401b800a00343ab8031007500162fb800d000a006c01e865501420c646eb91fd047200fc430882f23a62e0c93c810f18160f8c0dd83fb235100fe846871f0e361bcc499403d841a20b410782070caa028418c8dd723fa0ab40648475201633c426b84bf03b646d200dc00d000a028432a801a805b3cac72b8f7680370c646eb83d1073221ba002c005002b00ec0064007824e25ca002c71700ce191c00685f7000e0834416803d000a40342f885f3079a007400d840d03c50016106882d040e083c0178647007e078c00283cf062a0b342d1842108ea0b1a002c20d040e00b41078527008611e4363800509ce0ea40e180710029010e32390e90572144c7dd849700a20a6a01fc2070c8e0f3483286d7074a0e9c2898227058d001e0068007004b1b8442485f30be2173c00e8fcd003717cc2f886e10c8e0e942e786370939001e033800d011e001c01280c5034602ec0e583a707d60bec37181db08f2195c7ec803f003610147b1403f8e3e219c3b986a900c62b040b24025801a001c8e5839900ce009400d8077008600bc32b852718121c6c8d388670ee600fc56083d105f61aa44a08b26807f1c6c4338833007e257a021c099064a137c079403f805e195c29387e5045e029c17d85db053100960038399001a023c033871f10c2009401f80b3016a02641928073015a043c15180af047249e201fc067000e009438f88670ee600348e58399011e00bc1e8865705f61aa40214025801a472c1cc8ac116b604a4560808f005e0f4432b82fb0fca018a003c00d007a001c0d18024807b1c5c3508ac10027074c2ae8ace800f0034416808f0e2e019c32383bd036a17dc38f885f0fc6004c059809920220c940e8886f034e364c72b84bd007e02942bc803d000e2bec05791e7033a0be4379832f10ba21d41708366807b2b043e8815308022722009c00d105a023c0178527009a0194006882d005e149c02686570e2e019c38f885f011e025432383bd00ba329c018802d002600f48748fe9088e0ae425d85392402125c2bc84050b9d00f601281a7105a191c23c8005007a0e9427386e30dba14d404e849f0a76115c2bc4013a17e004a017c647231a18e41f1802e809b019c560800d011e02540268c3e812b191c2e1908316b10136416808f0c8e1c5c018802d009a43a431c8fe9088e0ae432b84bb194e480424b85a10b9e14e42028578809b20b423c8475059a03241f184e7013a) (ReplayFast.packedGroup 6 0x194439a87570ea6358c55886f30006023402e80390cae0c043f2402b8002235c003800d15621b9c3a987350caa00e411f9065250e223c495402391d222ec1f2400b8eaa002c23581f48017001c00691611561001e00391611562002c01c80231bc248f40154023800e4584558800b0072008c015c1f5158200c2011c023067a2a9400391611562423442f8fc50b3e0e9c3d88737019621b4943918b0d71008e552800722c22ac4005803911823fe400088d720e201940fa400b954a002c6f0805b0045002e00581f5154a001c8b08ab1118219340b687550e1a1a2446b831d118608e404d88950b01008e00581f5250e17740039161156219346b882390056008c04f8f1a8057002c0fa8aa5000e4584558908d10be3f14433883310c220ec2ee802b0d721bd4334802704d62624315402b855e0222011caa5000e23048b08ab1211a217c7e288611076219c27e80270d72008c2f68544804f1ed439e4023954a001c460833d001607d432687110ce61cbc18e81c080172a94003916115622304374923d1bc2423442f8fc500464a1c00586b9113a178c47485e9082213f42b04023859e17947a782b11a3a104427e400b800e4584558923d1bc24234430883b0bc219a43d34007954a20a40198ab10056012435c86ef0e36219c42f87731f8a002c05b8de10cc23af40378eb30b3e001c01c802703ea3cc4017875f142200fc40a80230b3a4a1c2488943127e0162013c0070072195402486b9105200cc55886ef0e36219c3b9800b1bc2208c2648aa500fe04641fd9007250d001e0198ab100921ae4377871b10be3f14414800b1bc236b475e81e10cc2219c3b9883310c220ec1af90571ac601ac0039286801700cc55880490d721bbc38d88670ee6218401588290002235c0138039069207d46d8800b00da358a013c0331562012435c86ef0e36219c4148aa50caa009c0fa81190085009e0198ab100921ae43778829154a1ba40e48d63005e035c01387e48093351c015c3811ac600cc5588829154a00ac0fa86e90ca236c439a875f0e1a00bc0248603231e104402880a2809317942f1928701ae1ae2017c033156220a455282fb060200e40468d9904b241bc94380690d7100ae6b18033156220a45528001070e235c10b8ac100721954015802f1bc2423443387210087016c943402f85f600cc552802f106215cc0b983be805f00cc558800111ae2b0401c88c30472195416d809f20de0a9404d8829154a11b423d9287043a443435c883d04fe218c14e871f00f214f47128172805700cc558800111ae2b0401c8655118608e4041823d10522a9401586b904fe010c6f08b29250e00bc23684730092195c3548f070c510126024857913fe15ca024ced90b6e16c418d81731ea900be5588aa5106200bc2b981730de23eb434c80911e5e3ba43f28081095a036c0ea82ed10b5010e552917d1d664a1c32b847b220900ce00088d7071200cc0fa8829154a496c9148d631bc2029c35c86611eea022c097805b007100ce6d880330dc201448c74033954a19448db88e9074e15140d8825f07c900c600088d6805f07bc2cc859d156d00ae55286ef01ae1ddc03f8075250d002e552800b20ae009e02f9286804b236c00c81450a8e26449358c3e802f005c868808522ee03fc12c83e4802f330400b80250142194c12c8083005604847bf40258812179c80c4017923a01cc0508db119ae00940008017090600ac0d481cf02020e9a00bc0730ca6009c00b840925ae086c06181350375009667880ef19e2402c20584e4803b19542038935006d005601d8007805e191c91081a7036a00541c0833d1092053c3668b4322f20adc15c83bd000e0e0c1e983d100661cbc0e287130936127404385bf0085001e0178647002a0e0419e8849029e1b3400091790572001c96a87131aba43cc01280b9013a1b92003c647005e00541c0833d1092053c3668b4322f20adc15c925b006608340038025003a18e404380312075010e7ad8f751c423d0c4f68ef8805f0e0402181eb07a200541c0833d1092053c3668b4322f20adc54680490c7200bc1bc849b01c2012a024c0870162012a021c043064a005419e884922f20adc546804913720d94025c647015101261c08f728087167c552801507020cf4424814f0d9a2d0c030802f8dbe1b642c48ea4802b0e0419e8849029e1b345a19179151a48843188637044e02d40ff8015005e0f3c7b98043005e00541c0833d1092024c910404386be0a347ba8f5b1da6375402581e10776034c74f87e902561e0c74a402f802a488419e838122f20adc02140158092488419e8849029e02d40ff872f22f22d0c113863707020adc546925b0c4a1e64017838307a200cc03d8385038a148c04a80150d42379c05987391dee3d041628e1e81673bec7a282c51c4502561af8f71022a3db40598f56805f48840d1833d1092053c8bc8b43044e18dc192802e809302d48bc82b9151a488405d81a70b4e02fc1e780490c8a025205fd1790572488405d80b50e5e18dc3188381067a21240a786cd056e0e0c1e88033070a00a405c40bba4420cf41c09179056e02ec021c3d100864514019821108ea16aa021c0b50e5e45e431b833d1092053c15b92211d3e37bc2c3847f008608442d540bb87020cf44249221050a024e049836d02a23a7c23f82cc816b)) (q (ReplayFast.packedGroup 6 0x18e402280ad012e3682000c00b06be001400182bd000e00b40068019001e48e48b0800900a60004012400d8016001c00182bd005a30fc37c8005028a0ecc95b86470dd2179484c800d00121d7c02980150f2e491c02786572406076c0fd80a5046a104402a400da2c23fea005c00b000e000c15e802d1321002e00182bd000e002c006802d00060af40038c3f007600240089239000a000c15e80530002151c0a280130032022c33080a7009d004e1c487070dce36c42f280231e861a6c14281088023001400182bd00a600042a38eb320e2195c3308019252e013a006c0132166002c61f8003057a001c91c80010a8e41c400c8ffb0075002e0058da3002648e2005c00b00060af400887550006005c56090990031002e001801715821c5c00282bd00161c6c38f86ef0036003400c804f1b62394c03183870ab5006e29e871702e60b2c2488195070e019c03b840b11d22072006c53d0e2e3b2c00686ba8017000c15e80070016219c3b98003002e2b0400280070026051400c8009250636c482b8fbd0cae13240ed8da10089005e0008003057a001c0168546802b1bf41d98661248d004e0038003057a00b2002c003000a0af4008c02d000d00160038f2d0002151c00180051c2a48e4008804f0d6a2b0400c40118002151c70a9239000a001c00180112506406c00c80ad189639b420480448023000c15e80070017189401d4005800a385491c4005847200042a38003057a001c36580151321000e000800b000a48e40018007004e01cc00c80a10caa151c0b788c2800b00ac0088003000e009c039800b2472001400c4011804e19540018007002207248ea86d70da2006a008c0b70006004400280b7004e002c0038003035643446558013041a081c0b981a1063e38b406440138016064c05b8007004e028400190d11956073c106817b0026005c1888e2c802f0b041bc8cf08023000c003802700e6002c0a488ed002222140d590d1000e009c8a481ab0006083c0bd8013075202f415582c08027000c0038207041e009c32a800b0b16163409c86d51fa611cc2b990f3079a032413682f523f900460058003000e009c0398149000208348bb810f247e1cca005c01100060e6c30680350dce1d6c87081650026002c32c92070e0204bc7ba4013906a000a008c1690005003629e8ecb1c4a156a001c00d004e001c001801d0b32004491c8c2b00262f7c0008b870d9206ac8a480211999004e00680410023007400680270006001c050800f000200a40088323118600bc27f4011800e005c00885930b3219542af856300262b5462c89fd09ba24d41c3801e8027001c19188c30fc2004c0188110805f1c7c7e780328053000c007802b000e05142a3800911861d3c017401d801a009c001801d001e064c61592390006001c00086c9035645245c38d1300434344087888f03da407c11c87db09561fcc78f401d801a010400680270006001c19e8029000200e415282ab055e0acc01b823909560cf432080070f3248841c580092506069c00e821d19623b448c98020806f001c46187990a8d00a619e86410caa001c01b803905560abc910838b063a069c4538029095500e6003811d075608e40d588c30a8d00de32080a11c36098401c8037049e02bc08e403989b213844ae40338bfe013404c403189ea055401e40038006001c00b87990031000e0038017029200643648002805f00bc2ea85d1015500be34c85d32161009e003802d11b50036003800d004e00b6364803a804f0034038802d000e06ac947800705560abc0d580b70caa43440f383a706f2009c1a28029805200da016c00703560ea2015c799000d009e255809b079211cc6fe8cf0801b458400388db028a005c32a80a100e2006461f8009001a0ecc4c88707067a2a3491083a52506069c1528f3d107a210c40787fb00020e241b891d304720b740168181109500360048c3f000e005c00c80a10caa00349418c3b0e4213243fb84a50e9e0f02006c009187e001c00b8019014219546ce82b3204e08e417d83c10fe61fdc3f8882f0ee63f1402b85fd1e0a001c050902705f60acc35586570866023a005cb450b322c8a003c007004e07d40068ab100164584414400b8056195c0058de1154a198432d86b91fde4a1a015c007004e07d40068ab10056358c0058de102d200e470a864d10521d6c00088350736235c02386b88057002c6f0800712563c0c01580390df2009c0fa802f250e0ecc6dc82a50002235c68b8271248d00be003802703ea0034558800b1bc22a94495864700b600e470a8d631e0600ae43b87db004e07d4003892b20b600c2013c6e90ca200ac013916b1561009e01586510dd2002c6f08aa5225620a401386570cb6017494340278ca2002c6f08007125600bc55292430b3e00cc943803f0002235c365908d04722184303883b0dbe178c01386b8807f2a940058de10dd21944015912b105200bc921859f00664a1c7fc80b7081210442ef82a5043a22e435c40339ff20b3c2f28f4f0572104403e402f80163adc6f0402b80163784003892b154a358c1d9802b1562000c02e86571f9100ae6b180071256000446b800b1bc20ecc8b0882900561ae43308d1704721a6c0978f88805719440058de1000e24ac6cc8dcf007208e418092628017002c414800712562a9401581f50dd2) (q (ReplayFast.packedGroup 1 0xd7c00382c32472003c00c8005001a07ea002c00500060af4003800100160d7c1619239001e006491e800900a61bcc32b87e4801b1794625864703b6) (ReplayFast.packedGroup 0 0x700060af401d8003057a001c01680010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31713 : (runProg 6 (evenMask 217) (s31713,get4 s31713 0) p31713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h95 h102 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R Z4862 u106 106),Z780,Z780⟩,⟨Z1726,(R Z5493 u112 112),Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6882,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3947 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4963,Z958,Z958⟩,⟨Z1914,(R Z5690 u112 112),Z1914,Z1914⟩,⟨Z2855,(R Z7217 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R Z4341 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5219,Z1197,Z1197⟩,⟨Z2138,(R Z5838 u112 112),Z2138,Z2138⟩,⟨(R u121 Z3045 121),Z7547,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z576,(R Z4662 u112 112),Z576,Z576⟩,⟨(R u84 Z1425 84),(R Z5377 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2321 u61 61),(R Z6739 u95 95),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,(R Z7787 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4883 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5610 u106 106) u112 112),Z1787,Z1787⟩,⟨(R Z2664 u116 116),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4022 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5001,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z5761 u106 106) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2877,Z7274,Z2877,Z2877⟩⟩,⟨⟨Z467,Z4482,Z467,Z467⟩,⟨Z1223,(R Z5271 u106 106),Z1223,Z1223⟩,⟨Z2213,Z5962,Z2213,Z2213⟩,⟨Z3107,Z7614,Z3107,Z3107⟩⟩,⟨⟨Z621,(R Z4741 u106 106),Z621,Z621⟩,⟨Z1443,(R Z5402 u112 112),Z1443,Z1443⟩,⟨Z2402,(R Z6784 u95 95),Z2402,Z2402⟩,⟨Z3425,(R (R Z7825 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4921,Z883,Z883⟩,⟨Z1820,(R Z5632 u112 112),Z1820,Z1820⟩,⟨(R Z2771 u125 125),Z7069,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4084 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R Z5029 u112 112),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5777 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2929 u116 116),Z7419,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z503,(R (R Z4562 u106 106) u112 112),Z503,Z503⟩,⟨(R u121 Z1277 121),Z5291,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6182,Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7694 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),Z4780,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5446,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u112 112),Z6822,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R Z4942 u106 106),Z907,Z907⟩,⟨Z1862,(R Z5668 u106 106),Z1862,Z1862⟩,⟨Z2830,Z7154,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R Z4274 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5053,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2072 102),(R Z5800 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2962 121),Z7471,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨Z1352,Z5343,Z1352,Z1352⟩,⟨Z2260,Z6602,Z2260,Z2260⟩,⟨Z3317,(R Z7750 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z4831 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R Z5472 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z6858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,(R Z4866 u106 106),Z790,Z790⟩,⟨(R u102 Z1744 102),Z5502,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2612 u116 116),(R (R Z6915 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3976,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),Z4982,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),Z5694,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2860,Z7244,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1204 u20 20),Z5239,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2149 46),(R Z5842 u112 112),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3055 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z586,Z4682,Z586,Z586⟩,⟨(R u84 Z1429 84),(R Z5381 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6746 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3375,(R (R (R Z7796 u52 52) u95 95) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4887 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R Z5614 u106 106),Z1793,Z1793⟩,⟨(R (R Z2740 u54 54) u61 61),Z7011,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4030,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1044 u29 29),(R Z5015 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),(R Z5765 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7283,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z478,Z4490,Z478,Z478⟩,⟨(R u84 Z1227 84),(R Z5275 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨Z3120,Z7624,Z3120,Z3120⟩⟩,⟨⟨Z632,Z4746,Z632,Z632⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5409,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2409,Z6790,Z2409,Z2409⟩,⟨Z3445,(R (R Z7832 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z4927 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R Z5636 u112 112),Z1827,Z1827⟩,⟨(R u126 Z2807 126),Z7079,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4096 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5037 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,(R Z5781 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R (R Z7442 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,(R Z4568 u106 106),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5295 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨(R Z3258 u125 125),Z7707,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z689,(R Z4789 u106 106),Z689,Z689⟩,⟨Z1649,Z5450,Z1649,Z1649⟩,⟨(R u46 Z2456 46),(R (R Z6837 u52 52) u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3528⟩⟩,⟨⟨⟨Z163,Z3863,Z163,Z163⟩,⟨Z915,Z4947,Z915,Z915⟩,⟨(R Z1869 u116 116),(R Z5673 u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2836,Z7163,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R Z4286 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7484 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,Z4616,Z550,Z550⟩,⟨(R Z1364 u28 28),Z5351,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2277,Z6716,Z2277,Z2277⟩,⟨Z3323,(R Z7759 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),Z4835,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6864,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z801,Z4870,Z801,Z801⟩,⟨(R u102 Z1757 102),Z5590,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2634 u52 52),(R (R Z6957 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3990,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1007 84),Z4987,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1963 102),(R Z5753 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2865,(R Z7253 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z446,(R Z4430 u106 106),Z446,Z446⟩,⟨Z1210,Z5252,Z1210,Z1210⟩,⟨Z2189,(R Z5847 u112 112),Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z591,Z4710,Z591,Z591⟩,⟨Z1433,(R Z5390 u112 112),Z1433,Z1433⟩,⟨(R Z2347 u125 125),Z6757,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R (R Z7801 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4891,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5619,Z1805,Z1805⟩,⟨Z2755,(R (R Z7020 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),Z4046,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R Z5019 u106 106),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2913,(R (R Z7290 u52 52) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R Z488 u106 106),Z4502,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1245 57),Z5279,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2236,(R Z6062 u28 28),Z2236,Z2236⟩,⟨(R u126 Z3201 126),(R (R Z7630 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4750,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1559,Z5434,Z1559,Z1559⟩,⟨Z2439,(R (R Z6804 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3472,(R (R Z7846 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z4931,Z897,Z897⟩,⟨Z1836,Z5640,Z1836,Z1836⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7104,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4189,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5041 u112 112),Z1114,Z1114⟩,⟨Z2048,(R Z5786 u106 106),Z2048,Z2048⟩,⟨(R u121 Z2949 121),(R Z7450 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z525,(R Z4576 u106 106),Z525,Z525⟩,⟨Z1322,Z5315,Z1322,Z1322⟩,⟨Z2252,(R Z6314 u95 95),Z2252,Z2252⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z7716 u52 52) u116 116),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4796,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5464 u106 106),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u46 Z2465 46),(R Z6844 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3545⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z935,Z4953,Z935,Z935⟩,⟨(R Z1894 u38 38),Z5681,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2840,(R (R Z7170 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),Z4310,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5207,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z5817 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),(R (R Z7520 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,(R Z4623 u112 112),Z557,Z557⟩,⟨(R Z1390 u95 95),Z5358,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6724,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3333,(R Z7765 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z770,Z4840,Z770,Z770⟩,⟨(R u65 Z1700 65),Z5484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R (R Z6872 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z808 u112 112),Z4874,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1768,Z5595,Z1768,Z1768⟩,⟨(R Z2660 u116 116),(R (R Z6990 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4012 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1017 84),(R Z4995 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5757 u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2873,(R Z7261 u95 95),Z2873,Z2873⟩⟩,⟨⟨Z456,Z4450,Z456,Z456⟩,⟨(R u84 Z1219 84),Z5257,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2204,(R Z5852 u112 112),Z2204,Z2204⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7602 u95 95),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z596,Z4735,Z596,Z596⟩,⟨(R u84 Z1437 84),(R Z5398 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6772,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3415,(R (R Z7817 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4897,Z864,Z864⟩,⟨Z1816,Z5623,Z1816,Z1816⟩,⟨(R Z2766 u125 125),(R Z7043 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4074,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1067 93),Z5023,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2012 71),(R (R Z5773 u106 106) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2925 u116 116),(R (R Z7393 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4554 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1270 121),Z5284,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R Z6134 u95 95),Z2240,Z2240⟩,⟨Z3231,(R (R Z7671 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u46 Z659 46),Z4775,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1574 u29 29),Z5438,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2444,Z6813,Z2444,Z2444⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z4936,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,(R Z5664 u106 106),Z1851,Z1851⟩,⟨Z2826,(R Z7133 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4226 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5046,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2059 102),(R Z5796 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2955 121),Z7463,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4586 u106 106),Z540,Z540⟩,⟨Z1338,Z5321,Z1338,Z1338⟩,⟨Z2256,(R Z6542 u28 28),Z2256,Z2256⟩,⟨(R u126 Z3301 126),(R (R Z7738 u28 28) u95 95),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4811,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u94 94),(R Z5468 u106 106),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2507,(R Z6852 u95 95),Z2507,Z2507⟩,Z3563⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z943,(R Z4959 u112 112),Z943,Z943⟩,⟨(R u102 Z1903 102),Z5686,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2851,Z7198,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z396 1),(R Z4330 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),Z5213,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z5821 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4652 u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1421,(R Z5373 u106 106),Z1421,Z1421⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z6729 u52 52) u116 116),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3341,(R Z7777 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z775,Z4847,Z775,Z775⟩,⟨Z1706,(R Z5489 u112 112),Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6878,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R Z4863 u106 106),Z783,Z783⟩,⟨(R Z1734 u38 38),Z5494,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2608 u116 116),(R (R Z6883 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4965,Z969,Z969⟩,⟨Z1923,(R Z5691 u112 112),Z1923,Z1923⟩,⟨Z2856,Z7223,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),(R Z4342 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1198,Z5221,Z1198,Z1198⟩,⟨(R u46 Z2141 46),(R Z5839 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3046 121),Z7548,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z583,(R Z4666 u112 112),Z583,Z583⟩,⟨Z1426,(R Z5378 u106 106),Z1426,Z1426⟩,⟨Z2334,Z6741,Z2334,Z2334⟩,⟨Z3357,(R Z7791 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4884 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5611 u106 106),Z1788,Z1788⟩,⟨Z2665,(R Z7000 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z294,(R Z4023 u112 112),Z294,Z294⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5012 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5762 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z7275,Z2878,Z2878⟩⟩,⟨⟨Z469,Z4483,Z469,Z469⟩,⟨Z1224,(R Z5272 u106 106),Z1224,Z1224⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨Z3116,(R (R Z7616 u52 52) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u93 Z628 93),Z4743,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1490 93),Z5404,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,Z6786,Z2404,Z2404⟩,⟨Z3427,Z7827,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,Z4922,Z884,Z884⟩,⟨Z1822,(R Z5633 u112 112),Z1822,Z1822⟩,⟨(R u126 Z2800 126),(R Z7072 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4093 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5778 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2930 u116 116),Z7420,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z512,(R (R Z4563 u106 106) u112 112),Z512,Z512⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5292 u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2245,(R Z6194 u28 28),Z2245,Z2245⟩,⟨Z3242,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3242,Z3242⟩⟩,⟨⟨Z679,Z4782,Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5447 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u112 112),Z6831,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,Z4944,Z908,Z908⟩,⟨(R Z1865 u116 116),(R Z5669 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2831,Z7155,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),(R Z4276 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5193,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,(R Z5801 u112 112),Z2075,Z2075⟩,⟨(R u121 Z2963 121),(R (R Z7472 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,Z4606,Z546,Z546⟩,⟨Z1355,(R Z5345 u112 112),Z1355,Z1355⟩,⟨Z2261,Z6638,Z2261,Z2261⟩,⟨Z3318,(R Z7751 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),Z4832,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,(R Z4867 u106 106),Z795,Z795⟩,⟨(R u102 Z1750 102),Z5505,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2613,Z6942,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,⟨(R u84 Z1001 84),Z4983,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1957 102),Z5695,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2862,(R (R Z7248 u28 28) u95 95),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5248 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,(R Z5843 u112 112),Z2151,Z2151⟩,⟨(R u121 Z3056 121),(R Z7589 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z587,Z4698,Z587,Z587⟩,⟨Z1430,Z5382,Z1430,Z1430⟩,⟨(R (R Z2344 u110 110) u125 125),Z6753,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4888 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R Z5615 u106 106),Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),Z7012,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4034,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1051 93),(R Z5016 u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1992 7),(R Z5766 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7285 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z480,Z4494,Z480,Z480⟩,⟨Z1232,(R Z5276 u106 106),Z1232,Z1232⟩,⟨Z2228,Z6002,Z2228,Z2228⟩,⟨(R Z3121 u116 116),(R (R Z7625 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u93 Z635 93),Z4747,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5416,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2413,(R (R Z6791 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3469,(R (R Z7835 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z4928,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,(R Z5637 u112 112),Z1829,Z1829⟩,⟨(R u126 Z2809 126),(R (R Z7080 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4098,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5038 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2035,(R Z5782 u106 106),Z2035,Z2035⟩,⟨(R u57 Z2946 57),(R (R Z7444 u28 28) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R Z4570 u106 106),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5296 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2249,Z6210,Z2249,Z2249⟩,⟨(R (R Z3259 u95 95) u125 125),Z7708,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4792 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1650,Z5451,Z1650,Z1650⟩,⟨(R u46 Z2458 46),(R (R Z6839 u28 28) u95 95),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3530⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,Z4948,Z917,Z917⟩,⟨(R Z1870 u116 116),Z5676,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2837,(R (R Z7165 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z367 71),(R Z4288 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5201 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7485,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,Z4618,Z551,Z551⟩,⟨(R Z1365 u28 28),(R Z5353 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2278,Z6718,Z2278,Z2278⟩,⟨Z3325,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4836,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5478,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6865,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z805,Z4871,Z805,Z805⟩,⟨(R Z1762 u106 106),(R Z5591 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2635 u52 52),(R Z6961 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3998,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1008 84),Z4990,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1966 102),(R (R Z5754 u106 106) u112 112),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2866,(R Z7254 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z450,Z4434,Z450,Z450⟩,⟨Z1212,Z5254,Z1212,Z1212⟩,⟨Z2194,(R Z5848 u112 112),Z2194,Z2194⟩,⟨(R u121 Z3060 121),(R Z7594 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,Z4719,Z593,Z593⟩,⟨(R u84 Z1434 84),Z5394,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6760,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,Z7808,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4894,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z5620,Z1813,Z1813⟩,⟨Z2758,(R (R Z7029 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1058 93),(R Z5020 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),(R (R Z5770 u106 106) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,(R (R Z7292 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z489 u106 106),Z4503,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1251 57),Z5280,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2237,Z6074,Z2237,Z2237⟩,⟨(R u126 Z3204 126),(R (R Z7641 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,Z4768,Z647,Z647⟩,⟨Z1560,Z5435,Z1560,Z1560⟩,⟨Z2440,(R Z6808 u28 28),Z2440,Z2440⟩,⟨Z3489,(R (R Z7849 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z899,Z4932,Z899,Z899⟩,⟨(R Z1843 u52 52),Z5642,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2816 126),(R (R Z7105 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4191,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5042,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2049,(R Z5787 u106 106),Z2049,Z2049⟩,⟨(R u121 Z2951 121),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z526,(R Z4578 u106 106),Z526,Z526⟩,⟨Z1328,(R Z5317 u106 106),Z1328,Z1328⟩,⟨Z2253,(R (R Z6342 u52 52) u116 116),Z2253,Z2253⟩,⟨(R u126 Z3291 126),(R (R Z7725 u52 52) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4798,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5465 u106 106),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u46 Z2467 46),(R Z6845 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3546⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3880,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),Z4954,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1899 102),Z5682,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2842,(R (R Z7172 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,(R Z5818 u112 112),Z2105,Z2105⟩,⟨(R u57 Z3022 57),(R (R Z7522 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,(R Z4624 u112 112),Z561,Z561⟩,⟨Z1391,Z5360,Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u112 112),Z6725,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3335,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z771,Z4841,Z771,Z771⟩,⟨(R u65 Z1701 65),Z5485,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6874,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z809 u112 112),Z4875,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨(R Z2661 u116 116),(R (R Z6992 u28 28) u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4014,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4997,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5758 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2874,(R Z7262 u95 95),Z2874,Z2874⟩⟩,⟨⟨Z459,(R Z4474 u106 106),Z459,Z459⟩,⟨(R u84 Z1220 84),(R Z5268 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7607,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z597,Z4736,Z597,Z597⟩,⟨(R u84 Z1438 84),(R Z5399 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6777 u52 52) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3417,Z7819,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z871,Z4898,Z871,Z871⟩,⟨Z1817,(R Z5625 u112 112),Z1817,Z1817⟩,⟨(R Z2767 u125 125),Z7049,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4075,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,Z5024,Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R Z5774 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2926 u116 116),Z7407,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z496,(R Z4556 u106 106),Z496,Z496⟩,⟨(R u121 Z1271 121),(R Z5285 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7683 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4776,Z663,Z663⟩,⟨(R Z1579 u29 29),Z5439,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2446,Z6814,Z2446,Z2446⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z4937,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1855,(R (R Z5665 u106 106) u112 112),Z1855,Z1855⟩,⟨Z2827,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z343 7),Z4254,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5047,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2062,(R Z5797 u112 112),Z2062,Z2062⟩,⟨(R u121 Z2956 121),Z7464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z541,(R Z4594 u112 112),Z541,Z541⟩,⟨(R Z1339 u94 94),Z5326,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2257,(R Z6554 u28 28),Z2257,Z2257⟩,⟨(R u126 Z3303 126),(R (R (R (R Z7739 u28 28) u52 52) u95 95) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4826,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5469 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6853 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),Z4960,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1905 102),(R Z5687 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2852,Z7199,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),(R Z4331 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5822 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7530 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,(R Z4654 u112 112),Z573,Z573⟩,⟨(R u84 Z1422 84),(R Z5374 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3351,(R Z7778 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z776,(R Z4859 u106 106),Z776,Z776⟩,⟨Z1712,(R Z5490 u112 112),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6879 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z785,(R Z4864 u106 106),Z785,Z785⟩,⟨(R u102 Z1739 102),Z5495,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2610 u116 116),(R (R Z6899 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3963,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4979,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1951 102),(R Z5692 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2858,Z7224,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),(R Z4343 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1202,Z5235,Z1202,Z1202⟩,⟨(R u46 Z2143 46),(R Z5840 u112 112),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3047 121),(R (R Z7550 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z584,(R Z4668 u112 112),Z584,Z584⟩,⟨Z1427,(R Z5379 u106 106),Z1427,Z1427⟩,⟨Z2336,Z6744,Z2336,Z2336⟩,⟨Z3372,(R (R (R Z7792 u52 52) u95 95) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R Z4885 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R Z5612 u106 106),Z1791,Z1791⟩,⟨Z2719,(R Z7004 u95 95),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R Z4024 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R Z5013 u106 106),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5763 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R (R Z7276 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z472,(R Z4486 u112 112),Z472,Z472⟩,⟨(R u84 Z1225 84),(R Z5273 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2221,(R Z5990 u28 28),Z2221,Z2221⟩,⟨(R Z3118 u116 116),Z7618,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z629,(R Z4744 u112 112),Z629,Z629⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5405,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2406,Z6788,Z2406,Z2406⟩,⟨Z3428,(R (R Z7828 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),Z4924,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,(R Z5634 u112 112),Z1823,Z1823⟩,⟨(R u126 Z2803 126),(R Z7073 u95 95),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4094 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5779 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R (R Z7421 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,(R (R Z4564 u106 106) u112 112),Z514,Z514⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5293 u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2246,(R Z6198 u95 95),Z2246,Z2246⟩,⟨Z3243,(R Z7696 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z680,Z4783,Z680,Z680⟩,⟨(R (R Z1630 u30 30) u64 64),Z5448,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u112 112),Z6832,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z909,(R Z4945 u112 112),Z909,Z909⟩,⟨(R Z1867 u116 116),(R Z5670 u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2833,(R (R Z7156 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z364 71),Z4278,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5196,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u112 112),Z5802,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7481 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,Z4610,Z547,Z547⟩,⟨Z1358,Z5346,Z1358,Z1358⟩,⟨Z2262,(R (R Z6646 u52 52) u116 116),Z2262,Z2262⟩,⟨Z3319,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),Z4833,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),(R Z5474 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,Z4868,Z796,Z796⟩,⟨(R u102 Z1751 102),(R Z5588 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2629,(R (R Z6944 u52 52) u116 116),Z2629,Z2629⟩⟩,⟨⟨Z268,Z3986,Z268,Z268⟩,⟨(R u84 Z1002 84),(R Z4984 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1960 102),Z5697,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2863,(R Z7250 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z436,Z4366,Z436,Z436⟩,⟨(R Z1207 u20 20),Z5250,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2154 46),(R Z5844 u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3057 121),(R Z7590 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z588,Z4702,Z588,Z588⟩,⟨(R u84 Z1431 84),(R Z5383 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,Z7799,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R Z5616 u106 106),Z1796,Z1796⟩,⟨(R (R Z2743 u54 54) u61 61),Z7017,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4038,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,(R Z5017 u106 106),Z1053,Z1053⟩,⟨(R u7 Z1993 7),(R Z5767 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7287,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4498,Z483,Z483⟩,⟨Z1235,Z5277,Z1235,Z1235⟩,⟨Z2232,Z6014,Z2232,Z2232⟩,⟨(R Z3123 u116 116),Z7627,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u93 Z637 93),Z4748,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5431,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2425,Z6799,Z2425,Z2425⟩,⟨Z3470,(R (R Z7838 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),Z4929,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7097 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4102,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,(R Z5039 u112 112),Z1105,Z1105⟩,⟨Z2036,(R Z5784 u106 106),Z2036,Z2036⟩,⟨(R u57 Z2947 57),(R Z7448 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,(R Z4571 u106 106),Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5297 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2250,(R (R Z6226 u52 52) u116 116),Z2250,Z2250⟩,⟨(R (R Z3260 u95 95) u125 125),(R (R Z7710 u52 52) u116 116),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4793,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1651,Z5452,Z1651,Z1651⟩,⟨Z2461,(R Z6841 u28 28),Z2461,Z2461⟩,Z3531⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,Z4949,Z928,Z928⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨Z2838,Z7167,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z368 71),Z4294,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5203,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R (R Z7488 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z553,(R Z4621 u112 112),Z553,Z553⟩,⟨(R Z1388 u95 95),Z5355,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2288,Z6720,Z2288,Z2288⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z758,Z4837,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5480,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6866,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u112 112),Z4872,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1765,Z5592,Z1765,Z1765⟩,⟨(R Z2637 u52 52),Z6966,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),Z4002,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1010 84),(R Z4992 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1969 102),(R Z5755 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2869,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z452,Z4436,Z452,Z452⟩,⟨(R u84 Z1213 84),Z5255,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2196,(R Z5849 u112 112),Z2196,Z2196⟩,⟨Z3069,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3069,Z3069⟩⟩,⟨⟨Z594,Z4730,Z594,Z594⟩,⟨(R u84 Z1435 84),Z5396,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6761,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3390,(R (R Z7810 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4895,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5621,Z1814,Z1814⟩,⟨Z2761,(R (R Z7032 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1060 93),Z5021,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2007 71),(R (R Z5771 u106 106) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R Z490 u106 106),Z4506,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1265 121),Z5281,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z6102,Z2238,Z2238⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z652,Z4772,Z652,Z652⟩,⟨Z1571,(R Z5436 u112 112),Z1571,Z1571⟩,⟨Z2441,Z6810,Z2441,Z2441⟩,⟨Z3491,(R (R Z7851 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),Z4933,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1846,Z5643,Z1846,Z1846⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7116 u52 52) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4206,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2050,(R Z5788 u106 106),Z2050,Z2050⟩,⟨(R u121 Z2952 121),(R Z7457 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z529,(R Z4582 u106 106),Z529,Z529⟩,⟨(R Z1336 u94 94),Z5318,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,Z6350,Z2254,Z2254⟩,⟨(R u126 Z3292 126),(R (R Z7728 u52 52) u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4803 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5466 u106 106) u112 112),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u46 Z2469 46),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3881,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z940 u20 20),(R Z4956 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1900 102),Z5683,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2849,(R Z7192 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z389 1),Z4322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5210,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5819 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z7527 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,Z4642,Z564,Z564⟩,⟨(R Z1392 u95 95),Z5361,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2292 u106 106),Z6727,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3337,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z772,(R Z4842 u112 112),Z772,Z772⟩,⟨(R u65 Z1703 65),Z5487,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z6875,Z2556,Z2556⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z810 u112 112),(R Z4876 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1773,(R Z5608 u106 106),Z1773,Z1773⟩,⟨(R Z2662 u116 116),(R Z6997 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4018,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4998,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5759 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2875,(R (R Z7270 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z461,(R Z4476 u106 106),Z461,Z461⟩,⟨(R u84 Z1221 84),(R Z5269 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2210,Z5868,Z2210,Z2210⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7610 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z598,Z4738,Z598,Z598⟩,⟨Z1439,(R Z5400 u112 112),Z1439,Z1439⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6780,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3422,(R (R Z7821 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,Z4900,Z873,Z873⟩,⟨Z1818,Z5626,Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z7050,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4082 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5025,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5775 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2927 u116 116),(R (R Z7409 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z497,(R Z4558 u106 106),Z497,Z497⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5286,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2242,(R (R Z6162 u52 52) u116 116),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7688 u28 28) u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4777 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R Z2448 u112 112),Z6815,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4939,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,(R Z5666 u106 106),Z1857,Z1857⟩,⟨Z2828,(R Z7141 u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),Z4262,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5050,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2068 102),(R Z5798 u112 112),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2957 121),(R (R Z7466 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z543,(R Z4596 u112 112),Z543,Z543⟩,⟨(R Z1340 u94 94),Z5340,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2258,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2258,Z2258⟩,⟨(R u126 Z3305 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4828 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5470 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R (R (R Z6854 u52 52) u95 95) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3886,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z4961,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,(R Z5688 u112 112),Z1909,Z1909⟩,⟨Z2853,(R (R Z7200 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z415 65),Z4334,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,(R Z5215 u112 112),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z5827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,(R Z4655 u112 112),Z574,Z574⟩,⟨Z1423,(R (R Z5375 u106 106) u112 112),Z1423,Z1423⟩,⟨(R u46 Z2297 46),Z6735,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3352,(R Z7779 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z777,(R Z4860 u106 106),Z777,Z777⟩,⟨Z1715,(R Z5491 u112 112),Z1715,Z1715⟩,⟨(R (R Z2585 u54 54) u58 58),Z6880,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,(R Z4865 u106 106),Z787,Z787⟩,⟨Z1741,Z5496,Z1741,Z1741⟩,⟨Z2611,Z6913,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3967,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z4981 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1953 102),Z5693,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2859,(R (R Z7225 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R Z5237 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2147 46),(R Z5841 u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3048 121),(R (R Z7559 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z585,(R Z4670 u112 112),Z585,Z585⟩,⟨(R u84 Z1428 84),(R Z5380 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3373,(R Z7793 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4886 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1792,(R Z5613 u106 106),Z1792,Z1792⟩,⟨Z2735,(R Z7005 u95 95),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4026,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,(R (R Z5014 u106 106) u112 112),Z1027,Z1027⟩,⟨(R u7 Z1987 7),(R Z5764 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7279,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z477,(R Z4488 u112 112),Z477,Z477⟩,⟨(R u84 Z1226 84),(R Z5274 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2222,(R Z5994 u95 95),Z2222,Z2222⟩,⟨(R Z3119 u116 116),Z7623,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u93 Z631 93),Z4745,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5407,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2407,Z6789,Z2407,Z2407⟩,⟨Z3437,(R (R Z7830 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z886 u20 20),Z4925,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1825,(R Z5635 u112 112),Z1825,Z1825⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7078,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4095 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5036 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5780 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,(R Z4566 u106 106),Z515,Z515⟩,⟨Z1288,(R Z5294 u112 112),Z1288,Z1288⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨Z3245,(R Z7698 u95 95),Z3245,Z3245⟩⟩,⟨⟨Z683,Z4786,Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2455 46),Z6835,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3527⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,Z4946,Z910,Z910⟩,⟨(R Z1868 u116 116),(R Z5671 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2834,(R (R Z7161 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z365 71),Z4282,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5198 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7483,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨(R Z1363 u28 28),Z5349,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2276,(R (R Z6694 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3321,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),Z4834,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5475,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6863,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,(R Z4869 u112 112),Z798,Z798⟩,⟨Z1754,Z5589,Z1754,Z1754⟩,⟨Z2632,Z6954,Z2632,Z2632⟩⟩,⟨⟨(R Z269 u38 38),Z3988,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1004 84),Z4985,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1962 102),Z5707,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2864,(R Z7252 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z440,Z4422,Z440,Z440⟩,⟨(R u84 Z1209 84),(R Z5251 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2160 u58 58),(R Z5846 u112 112),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),(R Z7591 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z590,Z4706,Z590,Z590⟩,⟨Z1432,Z5389,Z1432,Z1432⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6755 u95 95),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,Z7800,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4890,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5618 u112 112),Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),Z7018,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1054 93),(R Z5018 u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),(R (R Z5768 u106 106) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2912,(R (R Z7288 u52 52) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z487,Z4501,Z487,Z487⟩,⟨(R u57 Z1239 57),(R Z5278 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R (R Z6022 u52 52) u116 116),Z2234,Z2234⟩,⟨(R u126 Z3200 126),(R (R Z7628 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4749,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1558,(R Z5433 u106 106),Z1558,Z1558⟩,⟨Z2438,Z6802,Z2438,Z2438⟩,⟨Z3471,(R (R Z7844 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,(R Z4930 u112 112),Z895,Z895⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z7103,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4120,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5040 u112 112),Z1108,Z1108⟩,⟨Z2047,(R Z5785 u106 106),Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7449 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z523,(R Z4574 u106 106),Z523,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5299,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2251,Z6298,Z2251,Z2251⟩,⟨(R (R Z3261 u95 95) u125 125),Z7714,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4794,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1652,Z5453,Z1652,Z1652⟩,⟨Z2463,(R Z6843 u28 28),Z2463,Z2463⟩,Z3534⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z932,Z4951,Z932,Z932⟩,⟨(R Z1893 u38 38),(R Z5680 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2839,(R (R Z7168 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z369 71),Z4306,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5205,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z5811,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R (R Z7510 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R Z4622 u112 112),Z555,Z555⟩,⟨(R Z1389 u95 95),(R Z5356 u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6723,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3327,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z764,(R Z4839 u106 106),Z764,Z764⟩,⟨(R u65 Z1698 65),(R Z5481 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z807 u112 112),Z4873,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1767,Z5594,Z1767,Z1767⟩,⟨Z2639,(R (R Z6980 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z287,(R Z4010 u106 106),Z287,Z287⟩,⟨(R u84 Z1013 84),Z4993,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5756 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2872,(R Z7258 u95 95),Z2872,Z2872⟩⟩,⟨⟨Z453,(R Z4442 u112 112),Z453,Z453⟩,⟨(R u84 Z1215 84),Z5256,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2198,(R Z5851 u112 112),Z2198,Z2198⟩,⟨Z3071,(R Z7601 u95 95),Z3071,Z3071⟩⟩,⟨⟨Z595,Z4734,Z595,Z595⟩,⟨Z1436,(R Z5397 u112 112),Z1436,Z1436⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6762 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,(R (R Z7813 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z4896,Z859,Z859⟩,⟨Z1815,Z5622,Z1815,Z1815⟩,⟨Z2764,Z7038,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1064 93),(R Z5022 u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2010 71),(R (R Z5772 u106 106) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2924,(R (R Z7381 u52 52) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R Z491 u106 106),Z4510,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5283,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨Z3211,Z7668,Z3211,Z3211⟩⟩,⟨⟨Z653,(R Z4774 u106 106),Z653,Z653⟩,⟨Z1572,Z5437,Z1572,Z1572⟩,⟨Z2443,Z6811,Z2443,Z2443⟩,⟨Z3498,(R (R Z7852 u52 52) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),Z4934,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1849,(R Z5663 u106 106),Z1849,Z1849⟩,⟨Z2825,(R (R Z7126 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4214 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5044,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2057 102),(R Z5789 u112 112),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2953 121),(R (R (R Z7459 u52 52) u95 95) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R Z4584 u106 106),Z535,Z535⟩,⟨(R Z1337 u94 94),(R Z5320 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2255,(R (R Z6394 u52 52) u116 116),Z2255,Z2255⟩,⟨(R u126 Z3294 126),(R (R Z7737 u28 28) u95 95),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4806 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5467 u106 106),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2479 u64 64),(R Z6849 u95 95),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3882,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z941 u20 20),Z4957,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1902 102),Z5684,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2850,(R Z7193 u95 95),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),(R Z4329 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5212 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5820 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7528 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4650 u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1393 u95 95),Z5362,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2293 u112 112),Z6728,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3339,(R Z7776 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z774,Z4845,Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5488 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z6876 u52 52) u116 116),Z2560,Z2560⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4877,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z5609 u106 106),Z1782,Z1782⟩,⟨(R Z2663 u116 116),(R Z6998 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4021 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4999,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5760 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2876,Z7273,Z2876,Z2876⟩⟩,⟨⟨Z462,Z4478,Z462,Z462⟩,⟨Z1222,(R (R Z5270 u106 106) u112 112),Z1222,Z1222⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7613,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4739,Z599,Z599⟩,⟨(R u84 Z1440 84),(R Z5401 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,(R Z6783 u28 28),Z2401,Z2401⟩,⟨Z3424,Z7823,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z4903,Z882,Z882⟩,⟨Z1819,Z5628,Z1819,Z1819⟩,⟨(R Z2770 u125 125),(R (R Z7051 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4083 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5026,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5776 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2928,(R Z7413 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z499,(R (R Z4561 u106 106) u112 112),Z499,Z499⟩,⟨(R u121 Z1276 121),Z5289,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6174,Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7693 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),Z4778,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1614,(R Z5444 u106 106),Z1614,Z1614⟩,⟨(R Z2449 u112 112),(R (R Z6816 u52 52) u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),Z4940,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z5667 u106 106),Z1859,Z1859⟩,⟨Z2829,(R (R Z7150 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),Z4266,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5051,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2069 102),(R Z5799 u112 112),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2961 121),Z7470,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z544,Z4598,Z544,Z544⟩,⟨Z1341,(R Z5342 u106 106),Z1341,Z1341⟩,⟨Z2259,(R (R (R Z6594 u52 52) u95 95) u116 116),Z2259,Z2259⟩,⟨(R Z3315 u112 112),(R Z7749 u28 28),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R u7 Z723 7),Z4829,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5471 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6856,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z4962,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R Z5689 u112 112),Z1911,Z1911⟩,⟨Z2854,Z7211,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,Z5218,Z1196,Z1196⟩,⟨(R Z2131 u106 106),Z5831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3034 57),Z7542,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z575,(R Z4658 u112 112),Z575,Z575⟩,⟨Z1424,(R Z5376 u106 106),Z1424,Z1424⟩,⟨(R u46 Z2300 46),(R Z6738 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3353,(R (R (R Z7780 u52 52) u95 95) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z779,(R (R Z4861 u106 106) u112 112),Z779,Z779⟩,⟨Z1720,(R Z5492 u112 112),Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6881 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31713 ok31713)
